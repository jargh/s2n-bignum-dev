(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PIECE T20 OF s2n_handshake_read_io (S2N_RIO_T20_STMT of               *)
(* s2n_rio_stmts_spec.ml): the tail for a change_cipher_spec record (type    *)
(* 20) that the call of s2n_read_full_record has put in the stuffer `in`,    *)
(* from the label +884 of the function to its end.                           *)
(*                                                                           *)
(* The code checks that the state machine of the connection is that of TLS   *)
(* 1.3 (otherwise S2N_ERR_BAD_MESSAGE), that the fragment of the record has  *)
(* one byte (otherwise the same error), copies the byte into handshake.io,   *)
(* calls the handler of the record through the entry of the table of the     *)
(* state machine (s2n_basic_ccs_recv, which reads the first byte of          *)
(* handshake.io: it must be 1), wipes handshake.io (the incomplete tail of   *)
(* an earlier handshake record is dropped) and the record, and, when the     *)
(* entry of the table at the message number is a change_cipher_spec record   *)
(* of the peer, calls s2n_advance_message. The result is 0, or -1 at the     *)
(* site +1104 when the handler fails.                                        *)
(*                                                                           *)
(* The proof has four cases: the exit class holds after the read (the        *)
(* escape); the state machine is not that of TLS 1.3; the fragment has not   *)
(* one byte; and one byte, which is cut out as a theorem of its own (the     *)
(* mini theorem: a precondition, a postcondition and a frame that the        *)
(* statement implies by three conditions, the sides). The assumed lemmas of  *)
(* the abstract side and of the blindness of the invariant are in            *)
(* s2n_rio_t20_spec.ml.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t20_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_advance_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_basic_ccs_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rt_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* The ghost state after a change_cipher_spec record of the client with the  *)
(* byte 1: the invariant of the abstract side holds again (the record is not *)
(* an event of the server, it is in the records read and in the trace, and   *)
(* the incomplete tail of the messages is empty).                            *)
(* ------------------------------------------------------------------------- *)

let TLS_ITEMS_APPEND_CCS_T = prove
 (`!tr b d. tls_items b d (APPEND tr [EvCcs T]) = tls_items b d tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_items; APPEND_NIL; tls_flush]
    THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_items; APPEND_NIL; tls_flush]);;

let TLS_EV_CCS_OFF_APPEND_CCS_T = prove
 (`!tr n. tls_ev_ccs_off n (APPEND tr [EvCcs T]) =
          APPEND (tls_ev_ccs_off n tr)
                 [n + LENGTH (ITLIST APPEND (tls_ev_recv_msgs tr) [])]`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_ev_ccs_off; tls_ev_recv_msgs; ITLIST; LENGTH;
              ADD_CLAUSES] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[APPEND; tls_ev_ccs_off; tls_ev_recv_msgs] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND] THEN
  REWRITE_TAC[ITLIST; LENGTH_APPEND; ADD_ASSOC]);;

let TLS_IN_CCS_OFF_APPEND_CCS = prove
 (`!ri n d p.
     tls_in_ccs_off n (APPEND ri [TlsRec (word 20) d p]) =
     APPEND (tls_in_ccs_off n ri) [n + LENGTH (tls_in_hs ri)]`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_in_ccs_off; tls_in_hs; LENGTH; ADD_CLAUSES;
              TLS_W20_NE_W22] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[APPEND; tls_in_ccs_off; tls_in_hs] THEN
  ASM_CASES_TAC `a0 = word 22:byte` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `a0 = word 20:byte` THEN
  ASM_REWRITE_TAC[APPEND; LENGTH_APPEND; ADD_ASSOC]);;

let TLS_IN_HS_APPEND_CCS = prove
 (`!ri d p. tls_in_hs (APPEND ri [TlsRec (word 20) d p]) = tls_in_hs ri`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_in_hs; TLS_W20_NE_W22; APPEND_NIL] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[APPEND; tls_in_hs] THEN ASM_REWRITE_TAC[]);;

let TLS_VIEW_CCS_RECV = prove
 (`!P cfg ss tr ri ro R rest S st R1 p.
     tls_srv_view P cfg ss tr ri ro R rest S [] st F /\
     tls_srv_next_event tr RecvChangeCipherSpec /\
     tls_hb tr ri = [] /\
     tls_wire_in P (tls_ms_suite (tls_ev_msgs tr)) ss
       (tls_sh_prefix (tls_ev_msgs tr)) 0
       (APPEND ri [TlsRec (word 20) [word 1] p]) R1 /\
     tls_ri_epochs (tls_sent_sh (tls_ev_msgs tr))
       (APPEND ri [TlsRec (word 20) [word 1] p])
     ==> ?st'. tls_srv_view P cfg ss (APPEND tr [EvCcs T])
                 (APPEND ri [TlsRec (word 20) [word 1] p]) ro R1 [] S [] st'
                   F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `R0:byte list`
     (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `hb:byte list = []` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`tr:tls_ev list`; `ri:tls_rec list`; `hb:byte list`]
                 TLS_HB_OF_SPLIT) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `tls_in_hs ri =
        APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) []) (APPEND [] hb)` THEN
      REWRITE_TAC[APPEND]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EvCcs T` o
                REWRITE_RULE[tls_srv_next_event]) THEN
  REWRITE_TAC[tls_ev_event] THEN
  DISCH_THEN(X_CHOOSE_TAC `st':tls_server_state`) THEN
  EXISTS_TAC `st':tls_server_state` THEN
  MAP_EVERY EXISTS_TAC [`R1:byte list`; `[]:byte list`] THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_CCS; TLS_EV_RECV_MSGS_APPEND_CCS;
              TLS_ITEMS_APPEND_CCS_T; tls_srv_wire; TLS_IN_HS_APPEND_CCS;
              TLS_IN_CCS_OFF_APPEND_CCS; TLS_EV_CCS_OFF_APPEND_CCS_T;
              APPEND_NIL] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[APPEND_NIL] THEN CONJ_TAC THENL
   [REWRITE_TAC[TLS_SRV_TRACE_ORDER; TLS_SRV_LEGAL_APPEND_CCS] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_srv_trace" (concl th))) THEN
      REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_is_prefix" (concl th))) THEN
    REWRITE_TAC[tls_srv_wire]]);;

let TLS_INV_ABS_CCS_RECV = prove
 (`!P cfg ss tr ri ro R rest S inp R1 inp1 p.
     tls_inv_abs P cfg (TlsGhost ss tr [] ri ro R rest S inp) /\
     tls_srv_next_event tr RecvChangeCipherSpec /\
     tls_hb tr ri = [] /\
     tls_wire_in P (tls_ms_suite (tls_ev_msgs tr)) ss
       (tls_sh_prefix (tls_ev_msgs tr)) 0
       (APPEND ri [TlsRec (word 20) [word 1] p]) R1 /\
     tls_ri_epochs (tls_sent_sh (tls_ev_msgs tr))
       (APPEND ri [TlsRec (word 20) [word 1] p])
     ==> tls_inv_abs P cfg
           (TlsGhost ss (APPEND tr [EvCcs T]) []
              (APPEND ri [TlsRec (word 20) [word 1] p]) ro R1 [] S inp1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              APPEND_NIL; NOT_CONS_NIL] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `st:tls_server_state`; `R1:byte list`; `p:bool`]
               TLS_VIEW_CCS_RECV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `st':tls_server_state`) THEN
  EXISTS_TAC `st':tls_server_state` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tls_rec_incomplete; LENGTH; ARITH]);;


(* ------------------------------------------------------------------------- *)
(* Lemmas of the exit case and of the ghost state after the read (fields of  *)
(* s2n_rio_g1, the step to it with the outcome exit, the sublemma that cuts  *)
(* a path into a precondition, a postcondition and a frame of its own).      *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20_G1_FIELDS = prove
 (`!g ty d p k.
     tls_g_ss (s2n_rio_g1 g ty d p k) = tls_g_ss g /\
     tls_g_tr (s2n_rio_g1 g ty d p k) = tls_g_tr g /\
     tls_g_fl (s2n_rio_g1 g ty d p k) = [] /\
     tls_g_ri (s2n_rio_g1 g ty d p k) =
       APPEND (tls_g_ri g) [TlsRec ty d p] /\
     tls_g_ro (s2n_rio_g1 g ty d p k) = tls_g_ro g /\
     tls_g_R (s2n_rio_g1 g ty d p k) =
       APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_rest (s2n_rio_g1 g ty d p k) = [] /\
     tls_g_S (s2n_rio_g1 g ty d p k) = tls_g_S g /\
     tls_g_inp (s2n_rio_g1 g ty d p k) =
       SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)`,
  REWRITE_TAC[s2n_rio_g1; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_RT20_ESCAPE_STEP = prove
 (`!P cfg fr fw g ty d p k.
     tls_g_fl g = [] /\ k <= LENGTH (tls_g_inp g) /\
     tls_srv_exit P cfg (tls_g_R (s2n_rio_g1 g ty d p k)) (tls_g_S g)
     ==> tls_step P cfg fr fw g (s2n_rio_g1 g ty d p k) OcExit`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TLS_STEP_ADV; tls_adv; tls_oc_post] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT20_G1_FIELDS]) THEN
  REWRITE_TAC[S2N_RT20_G1_FIELDS] THEN
  ASM_REWRITE_TAC[APPEND_NIL; TLS_IS_PREFIX_REFL] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[TlsRec ty d p]` THEN
    REWRITE_TAC[]]);;

let S2N_RT20_SUBLEMMA = GEN_ALL(REWRITE_RULE[IMP_IMP] ENSURES_SUBLEMMA_THM);;

let S2N_RT20_SUBLEMMA2 = prove
 (`!P' Q' R' (t:A->A->bool) P Q R.
     ensures t P' Q' R' /\
     ((!s. P s ==> P' s) /\ R' subsumed R /\
      (!s s'. P s /\ Q' s' /\ R' s s' ==> Q s'))
     ==> ensures t P Q R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P':A->bool`; `Q':A->bool`; `R':A->A->bool`; `t:A->A->bool`;
                `P:A->bool`; `Q:A->bool`; `R:A->A->bool`] S2N_RT20_SUBLEMMA)
                  THEN
  ASM_REWRITE_TAC[]);;

let S2N_RT20_SUB_TAC (p':term) (q':term) (r':term) : tactic =
  let s = `s:armstate` in
  MATCH_MP_TAC (ISPECL [mk_abs(s,p'); mk_abs(s,q'); r'] S2N_RT20_SUBLEMMA2);;


(* ------------------------------------------------------------------------- *)
(* Lemmas of the paths with the error report (the facts of the record in     *)
(* `in`, the frame of the bytes written, the keeping of the callbacks region *)
(* and of the heap by a frame apart from the allocator regions, the facts of *)
(* the blocked outcomes).                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20_EQ2 = prove
 (`!x:int32. x = word 2 <=> val x = 2`,
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[WORD_VAL]);;

(* the facts of the TLS 1.2 table check: with the TLS 1.2 state machine the  *)
(* handshake type and the message number are 0 and the first entry of the    *)
(* tables of the first handshake is the first message, ClientHello (record   *)
(* type 22). *)

let S2N_RT20_TLS12_FACTS = prove
 (`!pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg tr ri d s.
     s2n_drv_mem_mid pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx
       cfg tr ri d s /\
     s2n_drv_t12 hs12 sm12 /\
     ~(read (memory :> bytes32 (word_add conn
         (word s2n_connection__handshake__state_machine))) s = word 2)
     ==> read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__handshake_type))) s = word 0 /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__message_number))) s = word 0 /\
         read (memory :> bytes32 (word(pc + data_handshakes))) s = word 0 /\
         read (memory :> bytes8 (word(pc + data_state_machine))) s = word 22`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_mem_mid; s2n_srv_fields_in; s2n_srv_env; s2n_drv_t12;
              s2n_rel_progress; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT20_EQ2]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_cond(concl th) then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`memory`; `word (pc + 1107472):int64`; `32768`;
                   `hs12:num`; `0`; `s:armstate`]
            (INST_TYPE [`:32`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
    ASM_REWRITE_TAC[BYTES32_WBYTES; WORD_ADD_0] THEN
    REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIV_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_var t && fst(dest_var t) = "hs12"))
          (concl th))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC WORD_REDUCE_CONV;
    MP_TAC(ISPECL [`memory`; `word (pc + 1140744):int64`; `504`;
                   `sm12:num`; `0`; `s:armstate`]
            (INST_TYPE [`:8`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
    ASM_REWRITE_TAC[BYTES8_WBYTES; WORD_ADD_0] THEN
    REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIV_1] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `sm12 MOD 256 = 22` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `sm12 MOD 2 EXP 24 = 22 + 256 * 1 + 65536 * 67` THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    MP_TAC(SPECL [`sm12:num`; `2`; `24`; `8`] MOD_MOD_EXP_MIN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;


let S2N_RT20_REGS_KEEP_BYTES = prove
 (`!(a:int64) k (s:armstate) s'.
     MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                SP] s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                   SP]`; `s:armstate`; `s':armstate`]
          MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ALL] THEN
    REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC;
    DISCH_THEN ACCEPT_TAC]);;

let S2N_RT20_FRAME_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SEQ_ASSOC]) THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                   MAYCHANGE [X18]) ,,
                  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                             X29; X30; SP]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_HSL_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                     `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                      MAYCHANGE [X18]`;
                     `MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27;
                                 X28; X29; X30; SP]`] S2N_HSL_SEQ_KEEP) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN
        DISCH_TAC THENL
         [MP_TAC(SPECL [`a:int64`; `k:num`; `s2:armstate`; `s3:armstate`]
                       S2N_HSL_REGS_KEEP_BYTES) THEN ASM_REWRITE_TAC[];
          MP_TAC(SPECL [`a:int64`; `k:num`; `s2:armstate`; `s3:armstate`]
                       S2N_RT20_REGS_KEEP_BYTES) THEN ASM_REWRITE_TAC[]];
        DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[]]);;


let S2N_RT20_KEEP = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (W:(int64#num)list) (io:int64) (iol:num) (s:armstate) s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     ALL (\y. ALL (nonoverlapping y) regions /\ nonoverlapping (io,iol) y) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> heap_repr h s' /\
         read (memory :> bytes(io,iol)) s' = read (memory :> bytes(io,iol)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (nonoverlapping (io:int64,iol)) (W:(int64#num)list)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`\y:int64#num. ALL (nonoverlapping y) regions
     /\ nonoverlapping (io:int64,iol) y`;
                         `nonoverlapping (io:int64,iol)`; `W:(int64#num)list`]
                           ALL_IMP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[allocator_model] o check (fun th ->
        can (find_term (fun t -> is_const t && fst(dest_const t) =
          "allocator_model"))
            (concl th))) THEN
    DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC S2N_RT20_FRAME_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`\y:int64#num. ALL (nonoverlapping y) regions
      /\ nonoverlapping (io:int64,iol) y`;
                         `nonoverlapping (x:int64,1)`; `W:(int64#num)list`]
                           ALL_IMP) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:int64#num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN EXISTS_TAC
      `regions:(int64#num)list` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RT20_FRAME_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_RT20_GF_FIELDS = prove
 (`!g k.
     tls_g_ss (s2n_rio_gf g k) = tls_g_ss g /\
     tls_g_tr (s2n_rio_gf g k) = tls_g_tr g /\
     tls_g_fl (s2n_rio_gf g k) = [] /\
     tls_g_ri (s2n_rio_gf g k) = tls_g_ri g /\
     tls_g_ro (s2n_rio_gf g k) = tls_g_ro g /\
     tls_g_R (s2n_rio_gf g k) =
       APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_rest (s2n_rio_gf g k) =
       APPEND (tls_g_rest g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_S (s2n_rio_gf g k) = tls_g_S g /\
     tls_g_inp (s2n_rio_gf g k) =
       SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)`,
  REWRITE_TAC[s2n_rio_gf; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_RT20_NOT_BLOCKED = prove
 (`~s2n_drv_blocked_type (word S2N_ERR_BAD_MESSAGE:int32)`,
  REWRITE_TAC[s2n_drv_blocked_type] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV));;

let S2N_RT20_QUIC_FACTS = prove
 (`!pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg tr ri d s.
     s2n_drv_mem_mid pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx
       cfg tr ri d s
     ==> ~bit 2 (read (memory :> bytes8 conn) s) /\
         ~bit 1 (read (memory :> bytes8
                 (read (memory :> bytes64 (word_add conn (word 8))) s)) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_mem_mid; s2n_cfg_ok; LET_DEF; LET_END_DEF; WORD_ADD_0]
    THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RT20_INCUR_LEN = prove
 (`!conn ri ty d p (s:armstate).
     s2n_drv_in_rec conn (APPEND ri [TlsRec ty d p]) d s
     ==> read (memory :> bytes32 (word_add conn
           (word s2n_connection__in__read_cursor))) s = word 0 /\
         val(read (memory :> bytes32 (word_add conn
           (word s2n_connection__in__write_cursor))) s) = LENGTH d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_in_rec; LET_DEF; LET_END_DEF; LAST_APPEND;
              READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LAST; NOT_CONS_NIL; s2n_rec_len] THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The exit class X8 for a change_cipher_spec record of one byte after a     *)
(* nonempty incomplete tail of handshake.io, from the generalized class of   *)
(* the abstract side.                                                        *)
(* ------------------------------------------------------------------------- *)

(* the exit class X8 for a change_cipher_spec record of one byte (any byte, *)
(* plaintext or protected) after a nonempty incomplete tail of handshake.io *)

let S2N_RT20_NPROT_EQ = prove
 (`!ri. s2n_rio_nprot ri = tls_n_prot ri`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_rio_nprot; tls_n_prot] THEN
  MP_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `pr:bool` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[s2n_rio_nprot; tls_n_prot] THEN ASM_REWRITE_TAC[]);;

let S2N_RT20_G1_R = prove
 (`!g ty d p k. tls_g_R (s2n_rio_g1 g ty d p k) =
                APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g))`,
  REWRITE_TAC[s2n_rio_g1; tls_g_R]);;

let S2N_RT20_LEN1 = prove
 (`!d:byte list. LENGTH d = 1 ==> ?u. d = [u]`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `1 = SUC 0`; LENGTH_EQ_CONS;
                           LENGTH_EQ_NIL] THEN MESON_TAC[]);;

let S2N_RT20_X8 = prove(S2N_RT20_X8_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`] S2N_RRS_HD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUB_LIST(0,k) (tls_g_inp g)` o
    MATCH_MP TLS_VIEW_MORE o check (fun th ->
      can (find_term (fun t -> t = `tls_srv_view`)) (concl th))) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
    `tls_g_ri g`; `tls_g_ro g`;
    `tls_g_R (s2n_rio_g1 g ty d p k)`;
    `APPEND (tls_g_rest g) (SUB_LIST(0,k) (tls_g_inp g))`; `[]:byte list`;
    `tls_g_S g`; `tls_g_S g`; `st:tls_server_state`] TLS_X8_OF_VIEW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[S2N_RT20_G1_R; APPEND_NIL] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(X_CHOOSE_THEN `u:byte` SUBST_ALL_TAC o
        MATCH_MP S2N_RT20_LEN1 o
        check (fun th -> concl th = `LENGTH (d:byte list) = 1`)) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o
        check (fun th -> concl th = `ty:byte = word 20`)) THEN
      UNDISCH_TAC `s2n_rio_tie P g (word 20:byte) [u:byte] p k` THEN
      REWRITE_TAC[s2n_rio_tie] THEN
      ASM_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[] THENL
       [DISCH_TAC THEN MATCH_MP_TAC TLS_CCS_REC_PROT THEN
        EXISTS_TAC `u:byte` THEN
        RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT20_NPROT_EQ]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(X_CHOOSE_THEN `v:int16` SUBST1_TAC) THEN
        MATCH_ACCEPT_TAC TLS_CCS_REC_PLAIN];
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o
        check (fun th -> concl th = `~(tls_g_hb g = []:byte list)`)) THEN
      REWRITE_TAC[tls_g_hb] THEN ASM_REWRITE_TAC[SUB_REFL; SUB_LIST_CLAUSES];
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:byte list` THEN
      REWRITE_TAC[APPEND_NIL]];
    DISCH_THEN ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* Frame tactics (those of the main proof of s2n_handshake_read_io, with the *)
(* prefix of this piece): containment of regions of the stack window,        *)
(* subsumption of frames.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* ALLOC_CONTAINED_TAC with the addresses below the stack pointer of the     *)
(* function (the frame of the function itself): a = sp + d for d of either   *)
(* sign, in the window word_sub sp (word(sk + c)).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20_CONTAINED_TAC =
  let plus = `(+):num->num->num` in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t =
          if a = b then `0` else
          match a with
            Comb(Comb(Const("word_add",_),b'),Comb(Const("word",_),j))
              when b' = b -> j
          | _ ->
            let sp,wsk = (match b with
                Comb(Comb(Const("word_sub",_),sp),wsk) -> sp,wsk
              | _ -> failwith "S2N_RT20_CONTAINED_TAC: window") in
            let sk = rand wsk in
            let rec offset a =
              if a = sp then 0 else
              match a with
                Comb(Comb(Const("word_add",_),a'),Comb(Const("word",_),j))
                  when is_numeral j -> offset a' + dest_small_numeral j
              | Comb(Comb(Const("word_sub",_),a'),Comb(Const("word",_),j))
                  when is_numeral j -> offset a' - dest_small_numeral j
              | _ -> failwith "S2N_RT20_CONTAINED_TAC: address" in
            (match a with
               _ when a = sp -> sk
             | Comb(Comb(Const("word_sub",_),
                         Comb(Comb(Const("word_add",_),sp'),
                              Comb(Const("word",_),j))),wsk')
                 when sp' = sp && wsk' = wsk -> j
             | _ ->
               let d = offset a in
               (match sk with
                  Comb(Comb(Const("+",_),skv),c) when is_numeral c ->
                    let e = dest_small_numeral c + d in
                    if e < 0 then failwith "S2N_RT20_CONTAINED_TAC: below"
                    else mk_binop plus skv (mk_small_numeral e)
                | _ ->
                    if is_numeral sk && dest_small_numeral sk + d >= 0
                    then mk_small_numeral (dest_small_numeral sk + d)
                    else failwith "S2N_RT20_CONTAINED_TAC: window size")) in
        let nty = hd(snd(dest_type(type_of a))) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(mk_const("word",[nty,`:N`]),t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [nty,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_RT20_CONTAINED_TAC");;

let S2N_RT20_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_RT20_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_RT20_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RT20_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RT20_MONOTONE_TAC idem_th =
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_RT20_ALLOC_SUBSUMED_TAC idem_th]);;

let S2N_RT20_SUBSUMED_TAC =
  CONV_TAC(LAND_CONV(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID])) THEN
  W(fun (asl,w) -> S2N_RT20_ALLOC_SUBSUMED_TAC (S2N_HSL_FRAME_IDEMPOT_RULE
    (rand w)));;

(* the frame goal C s s' from the frame assumption between s and s' *)
let S2N_RT20_FRAME_TAC =
  REWRITE_TAC[GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    S2N_RT20_MONOTONE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator w))));;


(* ------------------------------------------------------------------------- *)
(* The terms of the first two paths: the registers of the state at the label *)
(* of the piece, the registers at the return, the facts of the error report. *)
(* ------------------------------------------------------------------------- *)

(* strings and terms for the mini theorems *)
let rt20_norm t = rhs(concl(DEPTH_CONV NUM_ADD_CONV t));;
let rt20_inner_str =
  "aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\\ \
   read PC s = word(pc + s2n_handshake_read_io + 884) /\\ \
   read X30 s = word(pc + s2n_handshake_read_io + 80) /\\ \
   read SP s = word_sub stackpointer (word 112) /\\ \
   read X29 s = word_sub stackpointer (word 112) /\\ \
   read X19 s = conn /\\ read X20 s = word 0 /\\ \
   read X21 s = x21_0 /\\ read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ \
   read X24 s = x24_0 /\\ read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ \
   read X27 s = x27_0 /\\ read X28 s = x28_0 /\\ \
   read (memory :> bytes64 (word_sub stackpointer (word 112))) s = x29_0 /\\ \
   read (memory :> bytes64 (word_add (word_sub stackpointer (word 112)) (word \
     8))) s = returnaddress /\\ \
   read (memory :> bytes64 (word_add (word_sub stackpointer (word 112)) (word \
     16))) s = x19_0 /\\ \
   read (memory :> bytes64 (word_add (word_sub stackpointer (word 112)) (word \
     24))) s = x20_0";;
let rt20_regs_post =
  "read PC s = returnaddress /\\ read SP s = stackpointer /\\ \
   read X29 s = x29_0 /\\ read X30 s = returnaddress /\\ \
   read X19 s = x19_0 /\\ read X20 s = x20_0 /\\ read X21 s = x21_0 /\\ \
   read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ read X24 s = x24_0 /\\ \
   read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ read X27 s = x27_0 /\\ \
   read X28 s = x28_0";;
let rt20_frame_stk =
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; SP]
   ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 130832)),
                                 sk + 130832);
                 memory :> bytes(tlsb,libs2n_tls_size)]`;;
let rt20_errfacts_str =
  "read (memory :> bytes(ea,el)) s = ev /\\ \
   read (memory :> bytes64(word(pc + got_tls_get_addr))) s = \
     imp \"__tls_get_addr\" /\\ \
   read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s = \
     word 0";;
let rt20_p1 = rt20_norm(parse_term (rt20_inner_str ^ " /\\ " ^
  rt20_errfacts_str ^ " /\\ \
   ~(read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__state_machine))) s = word 2) /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__handshake_type))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__message_number))) s = word 0 /\\ \
   read (memory :> bytes32 (word(pc + data_handshakes))) s = word 0 /\\ \
   read (memory :> bytes8 (word(pc + data_state_machine))) s = word 22"));;
let rt20_q_err bad = rt20_norm(parse_term (rt20_regs_post ^ " /\\ read X0 s = \
  word 0xffffffff /\\ \
   read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s = word " ^
     bad ^ " /\\ \
   read (memory :> bytes(ea,el)) s = ev"));;
let rt20_q1 = rt20_q_err "S2N_ERR_BAD_MESSAGE";;


(* ------------------------------------------------------------------------- *)
(* The execution of the image, the calls of the callees of the paths, and    *)
(* the tactic that runs the code from the state at a label to the next       *)
(* branch that depends on data, or to the return.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_read_io";
  "plt_tls_get_addr"];;
let rt20_sim th = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
  S2N_RT20_EXEC, th);;
let rt20_cs = rt20_sim
  S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_subs0 = [layout "s2n_calculate_stacktrace", (fun k -> rt20_cs
  [`pc:num`; `read X30 s`] k)];;

let rt20_stops = ref ([]:int list);;
let S2N_RT20_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RT20_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ ->
      failwith ("S2N_RT20_RUN_TAC: no value of " ^ string_of_term l) in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RT20_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         if mem n !rt20_stops then ALL_TAC gl else
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RT20_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_RT20_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else if instruction_name execth n = "arm_RET" then
            ARM_STEPS_TAC execth [k]
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;


(* ------------------------------------------------------------------------- *)
(* PATH C1: the state machine of the connection is not that of TLS 1.3 (the  *)
(* table check fails): the code reports S2N_ERR_BAD_MESSAGE and returns -1.  *)
(* The path is a piece of its own (a precondition, a postcondition and a     *)
(* frame of the path, the machine proof of the error report, and the three   *)
(* conditions that make it the piece).                                       *)
(* ------------------------------------------------------------------------- *)

(* the tactics of path C1 (sm <> 2: the TLS 1.2 table check, BAD_MESSAGE) *)
let rt20_smread = `read (memory :> bytes32 (word_add conn (word
  s2n_connection__handshake__state_machine))) (s:armstate)`;;
let rt20_stack_eqs =
  map (fun k ->
    let a = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `word_sub stackpointer (word 112):int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
    let b =
      mk_comb(mk_comb(`word_sub:int64->int64->int64`,`stackpointer:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral(112 - k))) in
    prove(mk_eq(a,b),CONV_TAC WORD_RULE)) [8;16;24];;

let S2N_RT20_C1_MINI_TAC =
  GHOST_INTRO_TAC `sm1:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__handshake__state_machine)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(fun th -> if has_const_named "tls_get_addr_contract" (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ARM_STEPS_TAC S2N_RT20_EXEC (1--3) THEN
  S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_RT20_RUN_TAC (S2N_RT20_EXEC, rt20_subs0) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;;

let S2N_RT20_C1_SIDE1_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(read (memory :> bytes32 (word_add conn (word
    s2n_connection__handshake__state_machine))) s = word 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = rt20_smread
     then SUBST1_TAC th else NO_TAC) THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_rio_rdok" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rio_rdok; s2n_rio_recm] th) else NO_TAC)
    THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_drv_mem_mid" (concl th) then
    MP_TAC(MATCH_MP S2N_RT20_TLS12_FACTS (end_itlist CONJ [th; ASSUME
    `s2n_drv_t12 hs12 sm12`; ASSUME `~(read (memory :> bytes32 (word_add conn
    (word s2n_connection__handshake__state_machine))) s = word 2)`])) else
    NO_TAC) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_drv_mem_mid" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_drv_mem_mid] th) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_srv_env" (concl th) &&
    is_comb(concl th) && not(is_conj(concl th)) &&
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_env" then
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th) else NO_TAC) THEN
  REWRITE_TAC rt20_stack_eqs THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[];;

let rt20_iolhs = `read (memory :> bytes(io:int64,iol:num)) (s':armstate)`;;
let rt20_ioeq_tac = FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th)
  = rt20_iolhs then REWRITE_TAC[th] else NO_TAC);;

let S2N_RT20_KEEP_STK_TAC =
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h':H`; `[word_sub
    stackpointer (word (sk + 130832)),sk + 130832;
    (tlsb:int64),libs2n_tls_size]`; `io:int64`; `iol:num`; `s:armstate`;
    `s':armstate`] S2N_RT20_KEEP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; MAP] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC];;

(* the configuration of the connection survives the frame of the stack       *)
(* window and the TLS block (S2N_RT_CFGOK_KEEP of s2n_rio_rt_lib.ml)         *)
let S2N_RT20_CFGOK_TAC =
  MP_TAC(s2n_rt_spec S2N_RT_CFGOK_KEEP []) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = s2n_rio_hyps then ACCEPT_TAC th else NO_TAC);
      CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if has_const_named "s2n_rio_rdok" (concl th) &&
             not(is_conj (concl th)) then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the failure assembly: the frame is the stack window and the TLS block,    *)
(* errno is the error code of the argument (not of the type blocked)         *)
let S2N_RT20_FAIL_TAC nbth =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN BETA_TAC THEN
    STRIP_TAC THEN
  DISJ1_TAC THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_rio_rdok" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rio_rdok; s2n_rio_recm] th) else NO_TAC)
    THEN
  S2N_RT20_CFGOK_TAC THEN
  S2N_RT20_KEEP_STK_TAC THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `s2n_rio_gf g k` THEN REWRITE_TAC[s2n_drv_rd_post] THEN EXISTS_TAC
    `h':H` THEN
  REWRITE_TAC[S2N_RT20_GF_FIELDS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT20_G1_FIELDS]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    rt20_ioeq_tac THEN FIRST_ASSUM ACCEPT_TAC;
    rt20_ioeq_tac THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `read
         (memory :> bytes32 (word_add tlsb (word 32))) (s':armstate)` then
         REWRITE_TAC[th] else NO_TAC) THEN ACCEPT_TAC nbth;
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]];;

let S2N_RT20_C1_TAC =
  S2N_RT20_SUB_TAC rt20_p1 rt20_q1 rt20_frame_stk THEN CONJ_TAC THENL
   [S2N_RT20_C1_MINI_TAC;
    CONJ_TAC THENL
     [S2N_RT20_C1_SIDE1_TAC;
      CONJ_TAC THENL [S2N_RT20_SUBSUMED_TAC; S2N_RT20_FAIL_TAC
        S2N_RT20_NOT_BLOCKED]]];;


(* ------------------------------------------------------------------------- *)
(* PATH C2: the state machine is that of TLS 1.3 and the fragment of the     *)
(* record has not one byte: the code reports S2N_ERR_BAD_MESSAGE and returns *)
(* -1.                                                                       *)
(* ------------------------------------------------------------------------- *)

(* path C2: sm = 2 and the fragment has other than one byte: BAD_MESSAGE *)
let rt20_ghost_str =
  "read (memory :> bytes32 (word_add conn (word \
    s2n_connection__handshake__state_machine))) s = word 2 /\\ \
   read (memory :> bytes8 conn) s = cfl /\\ \
   read (memory :> bytes64 (word_add conn (word s2n_connection__config))) s = \
     cfg0 /\\ \
   read (memory :> bytes8 cfg0) s = ffl /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__in__read_cursor))) s = rc /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__in__write_cursor))) s = wc";;
let rt20_p2 = rt20_norm(parse_term (rt20_inner_str ^ " /\\ " ^
  rt20_errfacts_str ^ " /\\ " ^ rt20_ghost_str ^ " /\\ \
   ~bit 2 cfl /\\ ~bit 1 ffl /\\ ~(word_sub wc rc = word 1:int32)"));;
let rt20_qe = rt20_sim
  S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_subs1 = rt20_subs0 @
  [layout "s2n_connection_is_quic_enabled",
   (fun k -> rt20_qe [`conn:int64`; `cfl:byte`; `cfg0:int64`; `ffl:byte`;
     `pc:num`; `read X30 s`] k)];;

let S2N_RT20_C2_MINI_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(fun th -> if has_const_named "tls_get_addr_contract" (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ARM_STEPS_TAC S2N_RT20_EXEC (1--3) THEN
  S2N_RT20_RUN_TAC (S2N_RT20_EXEC, rt20_subs1) THEN
  S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_RT20_RUN_TAC (S2N_RT20_EXEC, rt20_subs1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;;
let S2N_RT20_EQ1 = prove
 (`!x:int32. x = word 1 <=> val x = 1`,
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[WORD_VAL]);;

let S2N_RT20_C2_SIDE1_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_rio_rdok" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rio_rdok; s2n_rio_recm] th) else NO_TAC)
    THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_drv_mem_mid" (concl th) then
    MP_TAC(MATCH_MP S2N_RT20_QUIC_FACTS th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_drv_mem_mid" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_drv_mem_mid] th) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_drv_in_rec" (concl th) then
    MP_TAC(MATCH_MP S2N_RT20_INCUR_LEN (REWRITE_RULE[S2N_RT20_G1_FIELDS] th))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(word_sub wc rc = word 1:int32)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_SUB_0; S2N_RT20_EQ1] THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) =
      `val(wc:int32)` then SUBST1_TAC th else NO_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_srv_env" (concl th) &&
    is_comb(concl th) && not(is_conj(concl th)) &&
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_env" then
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th) else NO_TAC) THEN
  REWRITE_TAC rt20_stack_eqs THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[];;

let S2N_RT20_C2_TAC =
  S2N_RT20_SUB_TAC rt20_p2 rt20_q1 rt20_frame_stk THEN CONJ_TAC THENL
   [S2N_RT20_C2_MINI_TAC;
    CONJ_TAC THENL
     [S2N_RT20_C2_SIDE1_TAC;
      CONJ_TAC THENL [S2N_RT20_SUBSUMED_TAC; S2N_RT20_FAIL_TAC
        S2N_RT20_NOT_BLOCKED]]];;


(* ------------------------------------------------------------------------- *)
(* PATHS C3 and C4 (one byte in the record): the copy of the byte into       *)
(* handshake.io, the handler of the record through the table of the state    *)
(* machine, the wipes of handshake.io and of the record, the lookup of the   *)
(* entry at the message number and the call of s2n_advance_message. The mini *)
(* theorem of the paths has the precondition P36 (the registers, the facts   *)
(* of the memory read, the apartness of the regions), the postcondition Q36  *)
(* (a failure of the handler at the site +1104, or the return with the       *)
(* values of the fields that the callees leave) and the precise frame of the *)
(* callees. Its sides are proved in the following sections.                  *)
(* ------------------------------------------------------------------------- *)

(* paths C3/C4: sm = 2, one byte in `in`: the copy and the handler *)
let rt20_ghost2_str =
  "read (memory :> bytes64 (word_add conn (word \
    s2n_connection__in__blob__data))) s = ind /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__in__high_water_mark))) s = ihwm /\\ \
   read (memory :> bytes64 (word_add conn (word \
     s2n_connection__handshake__io__blob__data))) s = hdata /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__io__blob__size))) s = hsize /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__io__read_cursor))) s = hrc /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__io__write_cursor))) s = hwc /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__io__high_water_mark))) s = hwc /\\ \
   read (memory :> bytes8 (word_add conn (word \
     s2n_connection__handshake__io__alloced))) s = hfl";;
let rt20_envs =
  ["word pc,libs2n_size"; "word(pc + libs2n_data),libs2n_data_size";
   "ea,el"; "tlsb,libs2n_tls_size";
   "word_sub stackpointer (word(sk + 130832)),sk + 130832"];;
let rt20_apart_str b =
  String.concat " /\\ " (map (fun y -> "nonoverlapping (" ^ b ^ ") (" ^ y ^
    ")") rt20_envs);;
(* the extra facts of the path: the mode, the table entry of the handler, the
   bytes of handshake.io and `in` *)
let rt20_facts34_str =
  "read (memory :> bytes32 (word_add conn (word s2n_connection__mode))) s = \
    word 0 /\\ \
   read (memory :> bytes64(word(pc + got_memmove))) s = imp \"memmove\" /\\ \
   read (memory :> bytes64(word(pc + got_memset))) s = imp \"memset\" /\\ \
   read (memory :> bytes64 (word(pc + data_tls13_state_machine + 264))) s = \
     e0 /\\ \
   read (memory :> bytes64 (word(pc + data_tls13_state_machine + 264 + 8))) s \
     = word(pc + s2n_basic_ccs_recv) /\\ \
   read (memory :> bytes64 (word(pc + data_tls13_state_machine + 264 + 16))) \
     s = e2 /\\ \
   read (memory :> bytes8 ind) s = u /\\ \
   read (memory :> bytes8 hdata) s = z /\\ \
   read (memory :> bytes(word(pc + data_tls13_handshakes),32768)) s = \
     num_of_wordlist tls13_handshakes_gcc13_O2 /\\ \
   read (memory :> bytes(word(pc + data_tls13_state_machine),504)) s = \
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\\ \
   val htw < 256 /\\ val mnw < 30 /\\ \
   ~bit 2 cfl /\\ ~bit 1 ffl /\\ rc = word 0 /\\ wc = word 1 /\\ hrc = word 0 \
     /\\ \
   val hwc + 1 <= val hsize /\\ \
   ~(val hsize < val hwc + 1) /\\ \
   ~(hdata = word 0) /\\ val hdata + val hsize <= 2 EXP 64 /\\ \
   ~(ind = word 0) /\\ 1 <= val ihwm /\\ val ind + val ihwm <= 2 EXP 64 /\\ \
   val conn + s2n_connection_size <= 2 EXP 64 /\\ \
   (heap_repr:H->armstate->bool) (h':H) s /\\ \
   MEM (conn,s2n_connection_size) ((live:H->(int64#num)list) (h':H)) /\\ " ^
  rt20_apart_str "conn,s2n_connection_size" ^ " /\\ " ^
  rt20_apart_str "hdata,val hsize" ^ " /\\ " ^
  rt20_apart_str "ind,val ihwm" ^ " /\\ \
   nonoverlapping (conn,s2n_connection_size) (hdata,val hsize) /\\ \
   nonoverlapping (conn,s2n_connection_size) (ind,val ihwm) /\\ \
   nonoverlapping (hdata,val hsize) (ind,val ihwm)";;
let rt20_ghost3_str =
  "read (memory :> bytes8 (word_add conn (word \
    s2n_connection__header_in__alloced))) s = hfl2 /\\ \
   read (memory :> bytes8 (word_add conn (word s2n_connection__in__alloced))) \
     s = ifl /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__buffer_in__read_cursor))) s = brc /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__buffer_in__write_cursor))) s = brc /\\ \
   read (memory :> bytes8 (word_add conn (word \
     s2n_connection__buffer_in__alloced))) s = bfl /\\ \
   read (memory :> bytes64 (word_add conn (word s2n_connection__header_in))) \
     s = word_add conn (word s2n_connection__header_in_data) /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__header_in__high_water_mark))) s = word 5 /\\ \
   ~bit 0 ifl /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__message_number))) s = mnw /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__handshake_type))) s = htw";;
let rt20_addr1 =
  "word_add (word_add (word_add (word pc) (word 1074704)) (word_shl (word_sx \
    mnw) 2)) (word_shl (word_zx htw) 7)";;
let rt20_addr2 =
  "word_add (word_add (word pc) (word 1140240)) (word_shl (word_add (word_zx \
    entw) (word_shl (word_zx entw) 1)) 3)";;
let rt20_ghost4_str =
  "read (memory :> bytes32 (" ^ rt20_addr1 ^ ")) s = entw /\\ \
   read (memory :> bytes8 (" ^ rt20_addr2 ^ ")) s = rtb /\\ \
   read (memory :> bytes8 (word_add (" ^ rt20_addr2 ^ ") (word 2))) s = wrb";;
let rt20_p34 = rt20_norm(parse_term (rt20_inner_str ^ " /\\ " ^
  rt20_errfacts_str ^ " /\\ " ^ rt20_ghost_str ^ " /\\ " ^ rt20_ghost2_str ^
  " /\\ " ^ rt20_ghost3_str ^ " /\\ " ^ rt20_facts34_str));;

let rt20_frame_w =
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; SP]
   ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 130832)),
                                 sk + 130832);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(word_add conn (word
                   s2n_connection__header_in_data),5);
                 memory :> bytes(word_add conn (word
                   s2n_connection__header_in__read_cursor),13);
                 memory :> bytes(word_add conn (word
                   s2n_connection__buffer_in__read_cursor),8);
                 memory :> bytes(word_add conn (word
                   s2n_connection__buffer_in__alloced),1);
                 memory :> bytes(word_add conn (word s2n_connection__in),40);
                 memory :> bytes(word_add conn (word
                   s2n_connection__in_status),4);
                 memory :> bytes(word_add conn (word
                   s2n_connection__handshake__io__read_cursor),13);
                 memory :> bytes(word_add conn (word
                   s2n_connection__handshake__message_number),4);
                 memory :> bytes(ind:int64,val(ihwm:int32));
                 memory :> bytes(hdata:int64,val(hsize:int32))]`;;
let rt20_qx = `read PC (s:armstate) = word (pc + 432400)`;;

let S2N_RT20_NONZERO = prove
 (`!(x:int64) k. val x + 4280 <= 2 EXP 64 /\ 0 < k /\ k < 4280
                 ==> ~(word_add x (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(x:int64) + k) MOD 2 EXP 64 = val x + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;
let S2N_RT20_VAL1 = prove
 (`val (word 1:int32) = 1 /\ val (word 1:int64) = 1 /\
   val (word 0:int32) = 0 /\ val (word 0:int64) = 0 /\
   val (word 5:int32) = 5 /\ val (word 5:int64) = 5`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* the lookup of the entries of the tables (as
   s2n_conn_get_current_message_type *)
let S2N_RT20_SX = prove
 (`!x:int32. val x < 2 EXP 31 ==> word_sx x:int64 = word(val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  MP_TAC(ISPEC `x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM WORD_IWORD]);;
let S2N_RT20_ADDR = prove
 (`!b:int64 mn:int32 t:int32.
     val mn < 32
     ==> word_add (word_add b (word_shl (word_sx mn) 2))
                  (word_shl (word_zx t) 7) =
         word_add b (word(128 * val t + 4 * val mn))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(mn:int32) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_RT20_SX]] THEN
  REWRITE_TAC[word_zx; WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;
let S2N_RT20_ROW_BOUND = prove
 (`!t k. k < 32
         ==> EL k (tls13_handshake_row_gcc13_O2 t) <= APPLICATION_DATA`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
  REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]);;
let S2N_RT20_ZX = prove
 (`!n. n < 2 EXP 32 ==> word_zx (word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;
let S2N_RT20_ADDR2 = prove
 (`!b:int64 e. e < 2 EXP 32 /\ e < 100
               ==> word_add b (word_shl (word_add (word_zx (word e:int32))
                                  (word_shl (word_zx (word e:int32)) 1)) 3) =
                   word_add b (word(24 * e)):int64`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_RT20_ZX] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* the final P', Q', R' of the mini theorem of paths C3/C4 *)
let rt20_envs_conn = rt20_envs @ ["eloc,4"];;
let rt20_apart_conn_str =
  String.concat " /\\ " (map (fun y -> "nonoverlapping \
    (conn,s2n_connection_size) (" ^ y ^ ")") rt20_envs_conn);;
let rt20_ghost5_str =
  "read (memory :> bytes32 conn) s = flw /\\ \
   read (memory :> bytes64 (word_add conn (word s2n_connection__recv))) s = \
     recvf /\\ \
   read (memory :> bytes64 (word_add conn (word s2n_connection__send))) s = \
     sendf /\\ \
   read (memory :> bytes64 (word_add conn (word \
     s2n_connection__recv_io_context))) s = rctx /\\ \
   read (memory :> bytes64 (word_add conn (word \
     s2n_connection__send_io_context))) s = sctx /\\ \
   read (memory :> bytes64 (word(pc + got_setsockopt))) s = \
     imp \"setsockopt\" /\\ \
   read (memory :> bytes(word(pc + data_handshakes),32768)) s = hs12 /\\ \
   read (memory :> bytes(word(pc + data_state_machine),504)) s = sm12 /\\ \
   ~bit 0 flw /\\ ~bit 8 flw /\\ (hwc = word 0 \\/ ~(z = word 1))";;
let rt20_facts36_str =
  let f = rt20_facts34_str in
  (* the apartness of conn also from eloc, the blocks inside the regions *)
  f ^ " /\\ nonoverlapping (conn,s2n_connection_size) (eloc,4) /\\ \
   EX (contained (conn,s2n_connection_size)) (regions:(int64#num)list) /\\ \
   EX (contained (ind:int64,val (ihwm:int32))) regions /\\ \
   EX (contained (hdata:int64,val (hsize:int32))) regions";;
let rt20_p36 = rt20_norm(parse_term (rt20_inner_str ^ " /\\ " ^
  rt20_errfacts_str ^ " /\\ " ^ rt20_ghost_str ^ " /\\ " ^ rt20_ghost2_str ^
  " /\\ " ^ rt20_ghost3_str ^ " /\\ " ^ rt20_ghost5_str ^ " /\\ " ^
  rt20_facts36_str));;

let rt20_efield =
  "(if tls13_sm_record_type_gcc13_O2 (EL (val (mnw:int32)) \
    (tls13_handshake_row_gcc13_O2 (val (htw:int32)))) = 20 /\\ \
      ~(tls13_sm_writer_gcc13_O2 (EL (val mnw) (tls13_handshake_row_gcc13_O2 \
        (val htw))) = 83) \
    then word(s2n_advance_message_next_gcc13_O2 (word 2) (word 0) (val htw) \
      (val mnw)) \
    else mnw)";;
let rt20_qs_str =
  rt20_regs_post ^ " /\\ read X0 s = word 0 /\\ (hwc:int32) = word 0 \
    /\\ (u:byte) = word 1 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__header_in__read_cursor))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__header_in__write_cursor))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__header_in__high_water_mark))) s = word 0 /\\ \
   read (memory :> bytes8 (word_add conn (word \
     s2n_connection__header_in__alloced))) s = word_and hfl2 (word 251) /\\ \
   read (memory :> bytes64 (word_add conn (word s2n_connection__in))) s = \
     word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__in__blob__size))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__in__blob__allocated))) s = word 0 /\\ \
   read (memory :> bytes8 (word_add conn (word \
     s2n_connection__in__blob__growable))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__in__read_cursor))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__in__write_cursor))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__in__high_water_mark))) s = word 0 /\\ \
   read (memory :> bytes8 (word_add conn (word s2n_connection__in__alloced))) \
     s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word s2n_connection__in_status))) \
     s = word 0 /\\ \
   read (memory :> bytes8 (word_add conn (word \
     s2n_connection__buffer_in__alloced))) s = word_and bfl (word 251) /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__buffer_in__read_cursor))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__buffer_in__write_cursor))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__io__read_cursor))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__io__write_cursor))) s = word 0 /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__io__high_water_mark))) s = word 0 /\\ \
   read (memory :> bytes8 (word_add conn (word \
     s2n_connection__handshake__io__alloced))) s = word_and hfl (word 251) \
     /\\ \
   read (memory :> bytes32 (word_add conn (word \
     s2n_connection__handshake__message_number))) s = " ^ rt20_efield;;
let rt20_qf_str =
  "read PC s = word(pc + s2n_handshake_read_io + 1104) /\\ read X0 s = word \
    0xffffffff";;
let rt20_q36 = rt20_norm(parse_term ("(" ^ rt20_qf_str ^ ") \\/ (" ^
  rt20_qs_str ^ ")"));;
let rt20_frame36 =
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; SP]
   ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 130832)),
                                 sk + 130832);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(eloc,4)] ,,
   MAYCHANGE (MAP (\r. memory :> bytes r) (regions:(int64#num)list))`;;

(* the precise frame of the tail: the stack window, the TLS block, errno and *)
(* the regions written by the callees *)
let rt20_frame37 =
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; SP]
   ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 130832)),
                                 sk + 130832);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(eloc,4);
                 memory :> bytes(word_add conn
                   (word s2n_connection__header_in_data),5);
                 memory :> bytes(word_add conn
                   (word s2n_connection__header_in__read_cursor),13);
                 memory :> bytes(word_add conn
                   (word s2n_connection__buffer_in__read_cursor),8);
                 memory :> bytes(word_add conn
                   (word s2n_connection__buffer_in__alloced),1);
                 memory :> bytes(word_add conn (word s2n_connection__in),40);
                 memory :> bytes(word_add conn
                   (word s2n_connection__in_status),4);
                 memory :> bytes(word_add conn
                   (word s2n_connection__handshake__io__read_cursor),13);
                 memory :> bytes(word_add conn
                   (word s2n_connection__handshake__message_number),4);
                 memory :> bytes(hdata:int64,val (hsize:int32));
                 memory :> bytes(ind:int64,val (ihwm:int32))] ,,
   MAYCHANGE (MAP (\r. memory :> bytes r) ([]:(int64#num)list))`;;


(* ------------------------------------------------------------------------- *)
(* The sublemma with a frame that is implied under the precondition (the     *)
(* regions of the frame are inside live blocks, so the frame is a frame of   *)
(* the statement only under the precondition).                               *)
(* ------------------------------------------------------------------------- *)

(* the sublemma with a frame implication under the precondition *)
let S2N_RT20_SUBLEMMA3 = prove
 (`!P' Q' R' (t:A->A->bool) P Q R.
     ensures t P' Q' R' /\
     ((!s. P s ==> P' s) /\
      (!s s'. P s /\ R' s s' ==> R s s') /\
      (!s s'. P s /\ Q' s' /\ R' s s' ==> Q s'))
     ==> ensures t P Q R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ensures (t:A->A->bool) P' Q' R'` THEN
  REWRITE_TAC[ensures] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `s:A` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  ASM_MESON_TAC[]);;

let S2N_RT20_SUB3_TAC (p':term) (q':term) (r':term) : tactic =
  let s = `s:armstate` in
  MATCH_MP_TAC (ISPECL [mk_abs(s,p'); mk_abs(s,q'); r'] S2N_RT20_SUBLEMMA3);;


(* ------------------------------------------------------------------------- *)
(* Tactics of the machine proof of the mini theorem: the facts of the entry  *)
(* of the table of the state machine, the resolution of the branches on      *)
(* data, the call tactics of the callees (the copy, the handler, the two     *)
(* wipes, the advance of the message) and the frame of the sequence of       *)
(* calls.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* the entries of the state machine table at the current entry *)
let S2N_RT20_ADD2 = prove
 (`!b:int64 x. word_add (word_add b (word x)) (word 2) = word_add b (word(x +
   2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;
let rt20_e_str = "EL (val (mnw:int32)) (tls13_handshake_row_gcc13_O2 (val \
  (htw:int32)))";;
let rt20_a2_str =
  "word_add (word_add (word pc) (word 1140240)) (word_shl (word_add (word_zx \
    (word (" ^ rt20_e_str ^ "):int32)) (word_shl (word_zx (word (" ^ rt20_e_str
    ^ "):int32)) 1)) 3)";;
let rt20_sm_tac sn =
  let e = rt20_e_str in
  SUBGOAL_THEN (parse_term (e ^ " < 21")) ASSUME_TAC THENL
   [MP_TAC(SPECL [`val (htw:int32)`; `val (mnw:int32)`] S2N_RT20_ROW_BOUND)
     THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (parse_term (e ^ " < 2 EXP 32 /\\ " ^ e ^ " < 100")) ASSUME_TAC
    THENL
   [FIRST_X_ASSUM(fun th -> if concl th = parse_term (e ^ " < 21") then MP_TAC
     th else NO_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (parse_term ("read (memory :> bytes8 (" ^ rt20_a2_str ^ ")) " ^
    sn ^ " = word(tls13_sm_record_type_gcc13_O2 (" ^ e ^ "))")) ASSUME_TAC
    THENL
   [ASM_SIMP_TAC[S2N_RT20_ADDR2] THEN
    MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
      mk_var(sn,`:armstate`); `word_add (word pc) (word 1140240):int64`;
      `pc:num`; parse_term e] TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if concl th = parse_term (e ^ " < 21") then
      ASSUME_TAC th else NO_TAC) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (parse_term ("read (memory :> bytes8 (word_add (" ^ rt20_a2_str
    ^ ") (word 2))) " ^ sn ^ " = word(tls13_sm_writer_gcc13_O2 (" ^ e ^ "))"))
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_RT20_ADDR2] THEN
    REWRITE_TAC[S2N_RT20_ADD2] THEN
    MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
      mk_var(sn,`:armstate`); `word_add (word pc) (word 1140240):int64`;
      `pc:num`; parse_term e] TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if concl th = parse_term (e ^ " < 21") then
      ASSUME_TAC th else NO_TAC) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN REWRITE_TAC[];
    ALL_TAC];;

let S2N_RT20_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;
let S2N_RT20_ZX_CONV =
  SIMP_CONV[S2N_RT20_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;
let S2N_RT20_VAL_ZX = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;
let S2N_RT20_BEQ = prove
 (`!rt k. rt < 256 /\ k < 256
          ==> (val(word_sub (word_zx (word rt:byte):int32) (word k)) = 0 <=>
               rt = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
    REWRITE_TAC[S2N_RT20_VAL_ZX; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    SUBGOAL_THEN `rt MOD 2 EXP 8 = rt /\ k MOD 2 EXP 32 = k` (fun th ->
      REWRITE_TAC[th]) THEN
     CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM VAL_EQ; S2N_RT20_VAL_ZX; VAL_WORD; DIMINDEX_8;
      DIMINDEX_32] THEN
    SUBGOAL_THEN `k MOD 2 EXP 8 = k /\ k MOD 2 EXP 32 = k` (fun th ->
      REWRITE_TAC[th]) THEN
     CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;
let S2N_RT20_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let facts = filter (fun th ->
      let c = concl th in
      not(can (find_term (fun t -> try fst(dest_const t) = "read" with _ ->
        false)) c) &&
      (can (find_term (fun t -> try String.sub(fst(dest_const t)) 0 8 =
        "tls13_sm" with _ -> false)) c ||
       can (find_term (fun t -> try fst(dest_const t) =
         "tls13_handshake_row_gcc13_O2" with _ -> false)) c))
      (map snd asl) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    CONV_TAC S2N_RT20_ZX_CONV THEN
    SIMP_TAC (facts @ ths) THEN DISCH_TAC);;
let rt20_beq_ths = [S2N_RT20_BEQ; ARITH_RULE `20 < 256`; ARITH_RULE `83 < 256`;
                    WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];;
let S2N_RT20_ZEQ = prove
 (`!rt k. rt < 256 /\ k < 256
          ==> ((word_zx (word rt:byte):int32) = word k <=> rt = k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`rt:num`; `k:num`] S2N_RT20_BEQ) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;
let rt20_beq_ths = [S2N_RT20_BEQ; S2N_RT20_ZEQ; ARITH_RULE `20 < 256`;
  ARITH_RULE `83 < 256`];;
(* frame subsumption at the end of a path: the frame between s0 and sn *)
let S2N_RT20_MONO_TAC sn =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  let is_fb th =
    let c = concl th in
    is_comb c &&
    (try rand c = mk_var(sn,`:armstate`) &&
         rand(rator c) = `s0:armstate` &&
         maychange_term c
     with Failure _ -> false) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check is_fb) THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC S2N_STACK_ADDR_CONV THEN
  SUBSUMED_MAYCHANGE_TAC;;

(* S2N_SUBROUTINE_SIM_TAC with more in the discharge of the callee's         *)
(* precondition (as S2N_PAF_SIM_TAC of s2n_process_alert_fragment_proof.ml). *)
let S2N_RT20_W1NE0 = prove
 (`(word 1:int32 = word 0) = F /\ (word 1:int64 = word 0) = F`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;
let S2N_RT20_NONZERO_TAC =
  MATCH_MP_TAC S2N_RT20_NONZERO THEN
  CONJ_TAC THENL
   [FIRST [FIRST_ASSUM ACCEPT_TAC;
           CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC];
    CONV_TAC NUM_REDUCE_CONV];;
let S2N_RT20_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let discharge =
    TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
    TRY(REWRITE_TAC[S2N_RT20_VAL1] THEN NO_TAC) THEN
    FIRST [NONOVERLAPPING_TAC;
           REWRITE_TAC[S2N_RT20_VAL1; WORD_ADD_0] THEN NONOVERLAPPING_TAC;
           S2N_RT20_NONZERO_TAC;
           DISCH_TAC THEN REWRITE_TAC[S2N_RT20_VAL1; WORD_ADD_0] THEN
           REPEAT CONJ_TAC THEN
           FIRST [NONOVERLAPPING_TAC; S2N_VAL_ARITH_TAC];
           DISCH_TAC THEN REPEAT CONJ_TAC THEN
           FIRST [NONOVERLAPPING_TAC; S2N_VAL_ARITH_TAC];
           REWRITE_TAC[S2N_RT20_VAL1] THEN S2N_VAL_ARITH_TAC;
           S2N_VAL_ARITH_TAC;
           DISCH_TAC THEN REWRITE_TAC[S2N_RT20_VAL1] THEN S2N_VAL_ARITH_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC] in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_RT20_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth;
                    S2N_RT20_VAL1; S2N_RT20_W1NE0; LT_REFL; ADD_CLAUSES;
                      WORD_ADD_0] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN discharge;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_RT20_SIM_TAC: could not discharge the precondition"));;

let rt20_sim2 th = S2N_RT20_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
  S2N_RT20_EXEC, th);;
let rt20_qe2 = rt20_sim2
  S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_cs2 = rt20_sim2
  S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_subs2 = [layout "s2n_calculate_stacktrace", (fun k -> rt20_cs2
  [`pc:num`; `read X30 s`] k);
  layout "s2n_connection_is_quic_enabled",
   (fun k -> rt20_qe2 [`conn:int64`; `cfl:byte`; `cfg0:int64`; `ffl:byte`;
     `pc:num`; `read X30 s`] k)];;
let rt20_copy = rt20_sim2 S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_copy_args_for hwcx =
  [`word_add conn (word s2n_connection__in):int64`;
   `word_add conn (word s2n_connection__handshake__io):int64`;
   `word 1:int32`; `ind:int64`; `rc:int32`; `wc:int32`;
   `read (memory :> bytes(word_add ind (word(val(rc:int32))),val(word
     1:int32))) s`;
   `hdata:int64`; `hsize:int32`; hwcx; hwcx; `hfl:byte`;
   `pc:num`; `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`;
   `imp "memmove":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;
let rt20_copy_hwcx = ref `hwc:int32`;;
let rt20_copycall k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,s),`word 1:int32`))
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
     READ_ZEROTOP_32; WORD_ZX_ZX_32_64; WORD_SUB_0] THEN CONV_TAC(DEPTH_CONV
     WORD_RED_CONV);
    ALL_TAC] THEN
  rt20_copy (rt20_copy_args_for !rt20_copy_hwcx) k;;
let rt20_subs3 = rt20_subs2 @ [layout "s2n_stuffer_copy", rt20_copycall];;
let S2N_RT20_B8 = prove
 (`!(s:armstate) (a:int64). read (memory :> bytes(a,1)) s = val(read (memory :>
   bytes8 a) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_1; BYTES8_ELEMENT;
    READ_ELEMENT] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[]);;
(* case A (hwc = 0): the copy call with x = val u *)
let rt20_copy_args_A =
  [`word_add conn (word s2n_connection__in):int64`;
   `word_add conn (word s2n_connection__handshake__io):int64`;
   `word 1:int32`; `ind:int64`; `word 0:int32`; `word 1:int32`; `val(u:byte)`;
   `hdata:int64`; `hsize:int32`; `word 0:int32`; `word 0:int32`; `hfl:byte`;
   `pc:num`; `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`;
   `imp "memmove":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;
let rt20_copycall_A k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,s),`word 1:int32`))
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
     READ_ZEROTOP_32; WORD_ZX_ZX_32_64; WORD_SUB_0] THEN CONV_TAC(DEPTH_CONV
     WORD_RED_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN
    (mk_eq(mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
                           `memory :> bytes(ind:int64,1)`),s),
           `val(u:byte)`)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_RT20_B8]; ALL_TAC] THEN
  rt20_copy rt20_copy_args_A k;;
let rt20_ccs = rt20_sim2 S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_ccs_args_A =
  [`conn:int64`; `hdata:int64`; `hsize:int32`;
   `read (memory :> bytes32 (word_add conn (word
     s2n_connection__handshake__io__read_cursor))) s`;
   `read (memory :> bytes32 (word_add conn (word
     s2n_connection__handshake__io__write_cursor))) s`;
   `u:byte`; `pc:num`; `read X30 s`; `read SP s`;
   `imp "__tls_get_addr":int64`; `imp "memmove":int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;
let rt20_ccscall_A k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN
    (mk_eq(mk_comb(mk_comb(`read:(armstate,byte)component->armstate->byte`,
                           `memory :> bytes8 (hdata:int64)`),s),
           `u:byte`)) ASSUME_TAC THENL
   [MP_TAC(SPECL [s; `hdata:int64`] S2N_RT20_B8) THEN ASM_REWRITE_TAC[VAL_EQ]
     THEN MESON_TAC[]; ALL_TAC] THEN
  rt20_ccs rt20_ccs_args_A k;;
let rt20_subs4 = rt20_subs2 @ [layout "s2n_stuffer_copy", rt20_copycall_A;
                                layout "s2n_basic_ccs_recv", rt20_ccscall_A];;
let rt20_wipe = rt20_sim2 S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_wipe_args =
  [`word_add conn (word s2n_connection__handshake__io):int64`; `hdata:int64`;
   `word 1:int32`; `hfl:byte`; `pc:num`; `read X30 s`; `read SP s`;
   `imp "__tls_get_addr":int64`; `imp "memset":int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;
let rt20_wipecall k =
  SUBGOAL_THEN `~(word_add conn (word s2n_connection__handshake__io) = word
    0:int64)` ASSUME_TAC THENL
   [S2N_RT20_NONZERO_TAC; ALL_TAC] THEN
  rt20_wipe rt20_wipe_args k;;
let S2N_RT20_NORM_TAC =
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT20_VAL1; ADD_CLAUSES; WORD_ADD_0;
                              ARITH_RULE `~(1 <= 0)`; COND_CLAUSES]);;
let rt20_subs5 = rt20_subs4 @ [layout "s2n_stuffer_wipe", rt20_wipecall];;
let rt20_rwipe = rt20_sim2 S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_rwipe_args =
  [`conn:int64`; `word_add conn (word s2n_connection__header_in_data):int64`;
   `word 5:int32`; `hfl2:byte`; `ind:int64`; `ihwm:int32`; `ifl:byte`;
   `brc:int32`; `brc:int32`; `bfl:byte`; `pc:num`; `read X30 s`; `read SP s`;
   `imp "__tls_get_addr":int64`; `imp "memset":int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;
let rt20_rwipecall k =
  SUBGOAL_THEN `~(word_add conn (word s2n_connection__header_in_data) = word
    0:int64)` ASSUME_TAC THENL
   [S2N_RT20_NONZERO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ihwm = word 0:int32)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(fun th -> if concl th = `1 <= val(ihwm:int32)`
     then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  rt20_rwipe rt20_rwipe_args k;;
let rt20_subs6 = rt20_subs5 @ [layout "s2n_record_wipe", rt20_rwipecall];;
(* case B (hwc <> 0): the byte at the read cursor of handshake.io is z *)
let rt20_copy_args_B =
  [`word_add conn (word s2n_connection__in):int64`;
   `word_add conn (word s2n_connection__handshake__io):int64`;
   `word 1:int32`; `ind:int64`; `word 0:int32`; `word 1:int32`; `val(u:byte)`;
   `hdata:int64`; `hsize:int32`; `hwc:int32`; `hwc:int32`; `hfl:byte`;
   `pc:num`; `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`;
   `imp "memmove":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;
let rt20_copycall_B k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,s),`word 1:int32`))
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
     READ_ZEROTOP_32; WORD_ZX_ZX_32_64; WORD_SUB_0] THEN CONV_TAC(DEPTH_CONV
     WORD_RED_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN
    (mk_eq(mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
                           `memory :> bytes(ind:int64,1)`),s),
           `val(u:byte)`)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_RT20_B8]; ALL_TAC] THEN
  rt20_copy rt20_copy_args_B k;;
let rt20_ccs_args_B =
  [`conn:int64`; `hdata:int64`; `hsize:int32`;
   `read (memory :> bytes32 (word_add conn (word
     s2n_connection__handshake__io__read_cursor))) s`;
   `read (memory :> bytes32 (word_add conn (word
     s2n_connection__handshake__io__write_cursor))) s`;
   `z:byte`; `pc:num`; `read X30 s`; `read SP s`;
   `imp "__tls_get_addr":int64`; `imp "memmove":int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;
let rt20_ccscall_B k = rt20_ccs rt20_ccs_args_B k;;
let rt20_subs7 = rt20_subs6 @ [layout "s2n_stuffer_copy", rt20_copycall_B;
                                layout "s2n_basic_ccs_recv", rt20_ccscall_B];;
let S2N_RT20_WADD1 = prove
 (`!(x:int32) (y:int32). val x + 1 <= val y ==> val (word_add x (word 1)) = val
   x + 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `1 MOD 4294967296 = 1` SUBST1_TAC THENL [CONV_TAC
    NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;
let rt20_ccscall_B k =
  SUBGOAL_THEN `val (word_add (hwc:int32) (word 1)) = val hwc + 1` ASSUME_TAC
    THENL
   [MATCH_MP_TAC S2N_RT20_WADD1 THEN EXISTS_TAC `hsize:int32` THEN FIRST_ASSUM
     ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val (word_add (hwc:int32) (word 1)) <= val hwc)` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th -> if concl th = `val (word_add (hwc:int32) (word 1)) =
     val hwc + 1` then MP_TAC th else NO_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COND_CLAUSES]) THEN
  rt20_ccs rt20_ccs_args_B k;;
let rt20_subsB = [layout "s2n_stuffer_copy", rt20_copycall_B; layout
  "s2n_basic_ccs_recv", rt20_ccscall_B] @ rt20_subs6;;
(* the advance_message call (the entry of the table is a change_cipher_spec  *)
(* record of the peer)                                                       *)
let rt20_adv = rt20_sim2
  S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rt20_adv_args =
  [`conn:int64`; `word 2:int32`; `htw:int32`; `mnw:int32`; `word 0:int32`;
   `flw:int32`; `sendf:int64`; `sctx:int64`; `rctx:int64`; `word 0:byte`;
   `hs12:num`; `sm12:num`; `pc:num`; `read X30 s`; `read SP s`;
   `imp "__tls_get_addr":int64`; `imp "setsockopt":int64`; `eloc:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;
let rt20_pick_libc_tac name =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_comb c && not(is_conj c) &&
       (try fst(dest_const(fst(strip_comb c))) = "s2n_lib_prims" with _ ->
         false)
    then
      let ths = CONJUNCTS(REWRITE_RULE[s2n_lib_prims; s2n_lib_libc] th) in
      ASSUME_TAC(find (fun t -> has_const_named name (concl t)) ths)
    else NO_TAC);;
let rt20_advcall k =
  rt20_pick_libc_tac "s2n_socket_write_cork_setsockopt_contract" THEN
  rt20_adv rt20_adv_args k;;
let rt20_subsC = [layout "s2n_advance_message", rt20_advcall] @ rt20_subsB;;

let S2N_RT20_CONTAINED_TRANS = prove
 (`!(a:int64) n b m c k. contained (a,n) (b,m) /\ contained (b,m) (c,k)
                         ==> contained (a,n) (c,k)`,
  REWRITE_TAC[contained] THEN MESON_TAC[CONTAINED_MODULO_TRANS]);;
let S2N_RT20_EXC = prove
 (`!(a:int64) n b m (regions:(int64#num)list).
     EX (contained (b,m)) regions /\ contained (a,n) (b,m)
     ==> EX (contained (a,n)) regions`,
  REPEAT GEN_TAC THEN SPEC_TAC(`regions:(int64#num)list`,`l:(int64#num)list`)
    THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(SPECL
      [`a:int64`;`n:num`;`b:int64`;`m:num`;`FST(h:int64#num)`;
       `SND(h:int64#num)`] S2N_RT20_CONTAINED_TRANS) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the leaf tactic with regions of the MAP part given as a list: the leaf is *)
(* contained in one of them *)
let S2N_RT20_EX_TAC =
  W(fun (asl,w) ->
    let p = rand(rator w) and regs = rand w in
    let (a,n) = dest_pair(rand p) in
    FIRST_ASSUM(fun th ->
      let c = concl th in
      if (try rand c = regs && fst(dest_const(rator(rator c))) = "EX" with _ ->
        false)
      then
        let (b,m) = dest_pair(rand(rand(rator c))) in
        MATCH_MP_TAC (ISPECL [a;n;b;m;regs] S2N_RT20_EXC) THEN
        CONJ_TAC THENL
         [ACCEPT_TAC th;
          REWRITE_TAC[] THEN (ALLOC_CONTAINED_TAC ORELSE
            S2N_RT20_CONTAINED_TAC)]
      else NO_TAC));;
let S2N_RT20_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_RT20_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     S2N_RT20_EX_TAC THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_RT20_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RT20_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RT20_MONOTONE_TAC idem_th =
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_RT20_ALLOC_SUBSUMED_TAC idem_th]);;

let S2N_RT20_SUBSUMED_TAC =
  CONV_TAC(LAND_CONV(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID])) THEN
  W(fun (asl,w) -> S2N_RT20_ALLOC_SUBSUMED_TAC (S2N_HSL_FRAME_IDEMPOT_RULE
    (rand w)));;

(* the frame goal C s s' from the frame assumption between s and s' *)
let S2N_RT20_FRAME_TAC =
  REWRITE_TAC[GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    S2N_RT20_MONOTONE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator w))));;


(* ------------------------------------------------------------------------- *)
(* The machine proof of the mini theorem (all its branches: handshake.io     *)
(* empty or not, the byte 1 or not, the entry at the message number a        *)
(* change_cipher_spec record of the peer or not).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20_NLT1 = prove(`!n. ~(n + 1 < 1)`, ARITH_TAC);;
(* the mini theorem of the paths C3/C4: the whole machine proof as one
   tactic *)
let rt20_state_num w =
  match w with
    Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "rt20_state_num";;
let rt20_dyn f = W(fun (asl,w) -> f (rt20_state_num w));;
let rt20_subsA = [layout "s2n_advance_message", rt20_advcall] @ rt20_subs6;;
let rt20_subsB = [layout "s2n_stuffer_copy", rt20_copycall_B; layout
  "s2n_basic_ccs_recv", rt20_ccscall_B] @ rt20_subs6;;
let rt20_run subs stops = (fun g -> rt20_stops := stops; S2N_RT20_RUN_TAC
  (S2N_RT20_EXEC, subs) g);;
let rt20_fin_tac =
  ENSURES_FINAL_STATE_TAC THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    S2N_RT20_FRAME_TAC];;
let rt20_bounds_tac =
  MAP_EVERY ASSUME_TAC (CONJUNCTS (SPEC `EL (val (mnw:int32))
    (tls13_handshake_row_gcc13_O2 (val (htw:int32)))`
    TLS13_SM_BOUNDS_GCC13_O2));;
let rt20_branch_tac =
  rt20_dyn (fun k -> ARM_STEPS_TAC S2N_RT20_EXEC [k + 1]) THEN
  S2N_RT20_PC_TAC rt20_beq_ths;;
let rt20_entry_tac sn = SUBGOAL_THEN
    (parse_term ("read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word 1074704))
                           (word_shl (word_sx (mnw:int32)) 2))
                 (word_shl (word_zx (htw:int32)) 7))) " ^ sn ^ " =
     word(EL (val mnw) (tls13_handshake_row_gcc13_O2 (val htw)))")) ASSUME_TAC
       THENL
   [ASM_SIMP_TAC[S2N_RT20_ADDR] THEN MATCH_MP_TAC
     TLS13_HANDSHAKES_READ_GCC13_O2 THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the tail after the wipes: the lookup of the entry, the call of advance *)
let rt20_tail_tac =
  SUBGOAL_THEN `val (mnw:int32) < 32` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `val (mnw:int32) < 30` then MP_TAC th
     else NO_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  rt20_dyn (fun k -> rt20_entry_tac ("s" ^ string_of_int k)) THEN
  rt20_run rt20_subsA [431296 + 1192] THEN
  rt20_dyn (fun k -> rt20_sm_tac ("s" ^ string_of_int k)) THEN
  rt20_run rt20_subsA [431296 + 1200] THEN
  ASM_CASES_TAC `tls13_sm_record_type_gcc13_O2 (EL (val (mnw:int32))
    (tls13_handshake_row_gcc13_O2 (val (htw:int32)))) = 20` THENL
   [(* the entry is a change_cipher_spec record *)
    rt20_bounds_tac THEN rt20_branch_tac THEN
    rt20_run rt20_subsA [431296 + 1296] THEN
    ASM_CASES_TAC `tls13_sm_writer_gcc13_O2 (EL (val (mnw:int32))
      (tls13_handshake_row_gcc13_O2 (val (htw:int32)))) = 83` THENL
     [rt20_branch_tac THEN rt20_run rt20_subsA [] THEN rt20_fin_tac;
      rt20_branch_tac THEN rt20_run rt20_subsA [] THEN rt20_fin_tac];
    (* not *)
    rt20_bounds_tac THEN rt20_branch_tac THEN
    rt20_run rt20_subsA [] THEN rt20_fin_tac];;

(* the failure at the handler (the state at +1104) *)
let rt20_fail_tac cvar =
  FIRST_X_ASSUM(fun cth ->
    if concl cth = mk_neg(mk_eq(cvar,`word 1:byte`)) then
      RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT20_NLT1;
        S2N_CCS_TLS_CHANGE_CIPHER_SPEC_BYTE; cth]) THEN ASSUME_TAC cth
    else NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONJ_TAC THENL [(DISJ1_TAC ORELSE ALL_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC]
    THEN
  S2N_RT20_FRAME_TAC;;

let rt20_subst_tac t =
  FIRST_X_ASSUM(fun th -> if concl th = t then SUBST_ALL_TAC th else NO_TAC);;
let rt20_normassums_tac =
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT20_VAL1; ADD_CLAUSES]);;

let S2N_RT20_C34_MINI_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(fun th -> if has_const_named "tls_get_addr_contract" (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ARM_STEPS_TAC S2N_RT20_EXEC (1--3) THEN
  rt20_run rt20_subsA [layout "s2n_stuffer_copy"] THEN
  ASM_CASES_TAC `hwc = word 0:int32` THENL
   [(* A: handshake.io is empty *)
    rt20_subst_tac `hwc = word 0:int32` THEN
    rt20_subst_tac `rc = word 0:int32` THEN
    rt20_subst_tac `wc = word 1:int32` THEN
    rt20_subst_tac `hrc = word 0:int32` THEN
    rt20_normassums_tac THEN
    rt20_run rt20_subsA [431296 + 1104] THEN
    ASM_CASES_TAC `u = word 1:byte` THENL
     [rt20_subst_tac `u = word 1:byte` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[S2N_CCS_TLS_CHANGE_CIPHER_SPEC_BYTE]) THEN
      S2N_RT20_NORM_TAC THEN
      rt20_run rt20_subsA [431296 + 1132] THEN
      rt20_tail_tac;
      rt20_fail_tac `u:byte`];
    (* B: handshake.io holds the incomplete tail hb *)
    rt20_subst_tac `rc = word 0:int32` THEN
    rt20_subst_tac `wc = word 1:int32` THEN
    rt20_subst_tac `hrc = word 0:int32` THEN
    rt20_normassums_tac THEN
    SUBGOAL_THEN `~(z = word 1:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if concl th = `hwc = word 0:int32 \/ ~(z = word
       1:byte)` then MP_TAC th else NO_TAC) THEN
      FIRST_ASSUM(fun th -> if concl th = `~(hwc = word 0:int32)` then MP_TAC
        th else NO_TAC) THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `1 <= val (hwc:int32)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = `~(hwc = word 0:int32)` then MP_TAC
       th else NO_TAC) THEN
      REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC; ALL_TAC] THEN
    rt20_run rt20_subsB [431296 + 1104] THEN
    rt20_fail_tac `z:byte`];;


(* ------------------------------------------------------------------------- *)
(* SIDE 1 (the precondition of the piece implies that of the mini theorem):  *)
(* the facts of the stuffers of the invariant inside the call, the facts of  *)
(* the environment, the heap blocks of the connection, handshake.io and      *)
(* `in`, and the tactics that assemble them.                                 *)
(* ------------------------------------------------------------------------- *)

(* the facts of the stuffers of the invariant inside the call, after a one-
   byte record *)
let rt20_st1_stmt = `!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate)
    (ri:tls_rec list) ty (d:byte list) p (hb:byte list) (ms:(byte list)list).
     s2n_drv_in_rec conn (APPEND ri [TlsRec ty d p]) d s /\
     s2n_drv_buf_in conn s /\
     s2n_srv_hs_in conn hb s /\
     s2n_int_bufs conn live h s /\
     s2n_int_shape conn s /\
     s2n_int_blobs conn live h s /\
     s2n_int_hio conn live h ms s /\
     LENGTH d = 1 /\
     ~(tls_nfin ms = 2) /\
     LENGTH hb < tls_hio_cap /\
     read (memory :> bytes32 (word_add conn (word 1736))) s = word 0
     ==> read (memory :> bytes32 (word_add conn (word 1740))) s = word 1 /\
         ~bit 0 (read (memory :> bytes8 (word_add conn (word 1748))) s) /\
         read (memory :> bytes64 (word_add conn (word 1632))) s =
         word_add conn (word 1624) /\
         read (memory :> bytes32 (word_add conn (word 1664))) s = word 5 /\
         read (memory :> bytes32 (word_add conn (word 1700))) s =
         read (memory :> bytes32 (word_add conn (word 1696))) s /\
         read (memory :> bytes32 (word_add conn (word 1896))) s = word 0 /\
         read (memory :> bytes32 (word_add conn (word 1904))) s =
         read (memory :> bytes32 (word_add conn (word 1900))) s /\
         val(read (memory :> bytes32 (word_add conn (word 1900))) s) =
         LENGTH hb /\
         val(read (memory :> bytes32 (word_add conn (word 1900))) s) + 1 <=
         val(read (memory :> bytes32 (word_add conn (word 1880))) s) /\
         ~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0) /\
         val(read (memory :> bytes64 (word_add conn (word 1872))) s) +
         val(read (memory :> bytes32 (word_add conn (word 1880))) s)
         <= 2 EXP 64 /\
         ~(read (memory :> bytes64 (word_add conn (word 1712))) s = word 0) /\
         1 <= val(read (memory :> bytes32 (word_add conn (word 1744))) s) /\
         val(read (memory :> bytes64 (word_add conn (word 1712))) s) +
         val(read (memory :> bytes32 (word_add conn (word 1744))) s)
         <= 2 EXP 64 /\
         (~(hb = [])
          ==> read (memory :> bytes8
                (read (memory :> bytes64 (word_add conn (word 1872))) s)) s =
              HD hb)`;;
let S2N_RT20_ADDW = prove
 (`!(x:int64) a b. word_add (word_add x (word a)) (word b) = word_add x (word(a
   + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;
let S2N_RT20_W32 = prove
 (`!(x:int32) n. val x = n ==> x = word n`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL]);;
let rt20_unf1 = REPEAT(FIRST_X_ASSUM(fun th -> if has_const_named
  "s2n_drv_buf_in" (concl th) || has_const_named "s2n_drv_in_rec" (concl th) ||
  has_const_named "s2n_srv_hs_in" (concl th) || has_const_named "s2n_int_hio"
  (concl th) then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_drv_buf_in; s2n_drv_in_rec;
  s2n_srv_hs_in; s2n_int_hio; LET_DEF; LET_END_DEF; LAST_APPEND; LAST;
  NOT_CONS_NIL; READ_BYTELIST_EQ_BYTES] th) else NO_TAC));;
let rt20_unf2 =
  REPEAT(FIRST_X_ASSUM(fun th -> if has_const_named "s2n_int_bufs" (concl th)
    || has_const_named "s2n_int_shape" (concl th) || has_const_named
    "s2n_int_blobs" (concl th) then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_int_bufs;
    s2n_int_stuffer; s2n_int_shape; s2n_int_blobs; ALL; LET_DEF; LET_END_DEF;
    WORD_ADD_0; S2N_RT20_ADDW] th) else NO_TAC)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;
let rt20_st1_tac =
  REPEAT GEN_TAC THEN STRIP_TAC THEN rt20_unf1 THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN rt20_unf2;;
let S2N_RT20_BYTE0 = prove
 (`!(a:int64) (hb:byte list) (s:armstate).
     ~(hb = []) /\ read (memory :> bytes(a,LENGTH hb)) s = num_of_bytelist hb
     ==> read (memory :> bytes8 a) s = HD hb`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; LENGTH; num_of_bytelist] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(a,SUC(LENGTH(t:byte list)))) s MOD (2 EXP
    (8 * 1)) =
                read (memory :> bytes(a,MIN (SUC(LENGTH t)) 1)) s`
    MP_TAC THENL [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD]; ALL_TAC]
      THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MIN (SUC(LENGTH(t:byte list))) 1 = 1` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_1] THEN
  SUBGOAL_THEN `(val(h:byte) + 256 * num_of_bytelist t) MOD (2 EXP (8 * 1)) =
    val h` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    ONCE_REWRITE_TAC[ARITH_RULE `val(h:byte) + 256 * y = val h + y * 256`] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
      ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[VAL_EQ] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT]);;
let rt20_arith : tactic =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="] in
  W(fun (asl,w) ->
    let asl' = filter (fun (_,th) ->
      let c = concl th in
      is_num_relop c || (is_neg c && is_num_relop (dest_neg c))) asl in
    MAP_EVERY (MP_TAC o snd) asl' THEN CONV_TAC ARITH_RULE);;
(* val x = 0 from x = word 0 *)
let rt20_val0 t =
  FIRST_ASSUM(fun th ->
    if concl th = mk_eq(t,`word 0:int32`) then
      ASSUME_TAC(REWRITE_RULE[VAL_WORD_0] (AP_TERM `val:int32->num` th))
    else NO_TAC);;
let rt20_conj_tac =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         DISCH_TAC THEN
         SUBGOAL_THEN `LENGTH (hb:byte list) = val (read (memory :> bytes32
           (word_add conn (word 1900))) s)` ASSUME_TAC THENL
          [rt20_arith; ALL_TAC] THEN
         MATCH_MP_TAC S2N_RT20_BYTE0 THEN CONJ_TAC THENL
          [FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM(fun th -> if concl th = `LENGTH (hb:byte list) = val
             (read (memory :> bytes32 (word_add conn (word 1900))) s)` then
             REWRITE_TAC[th] else NO_TAC) THEN
           FIRST_ASSUM(fun th ->
             let c = concl th in
             if is_eq c && rand c = `num_of_bytelist (hb:byte list)` then
               ACCEPT_TAC(REWRITE_RULE[WORD_ADD_0; SUB_0]
                 (REWRITE_RULE[ASSUME `val (read (memory :> bytes32 (word_add
                   conn (word 1896))) s) = 0`] th))
             else NO_TAC)];
         DISCH_TAC THEN
         SUBGOAL_THEN `read (memory :> bytes32 (word_add conn (word 1720))) s =
           word 0` ASSUME_TAC THENL
          [FIRST_X_ASSUM(fun th ->
             if concl th = `read (memory :> bytes64 (word_add conn (word
               1712))) s = word 0 ==> read (memory :> bytes32 (word_add conn
               (word 1720))) s = word 0`
             then MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC);
           ALL_TAC] THEN
         rt20_val0 `read (memory :> bytes32 (word_add conn (word 1720))) s`
           THEN rt20_arith;
         MATCH_MP_TAC S2N_RT20_W32 THEN rt20_arith;
         rt20_arith;
         REWRITE_TAC[GSYM VAL_EQ] THEN rt20_arith;
         FIRST_ASSUM(fun th -> if concl th = `read (memory :> bytes32 (word_add
           conn (word 1696))) s = read (memory :> bytes32 (word_add conn (word
           1700))) s` then ACCEPT_TAC(SYM th) else NO_TAC)];;
let rt20_st1_conc =
  RULE_ASSUM_TAC(REWRITE_RULE[tls_hio_cap]) THEN
  rt20_val0 `read (memory :> bytes32 (word_add conn (word 1736))) s` THEN
  SUBGOAL_THEN `val (read (memory :> bytes32 (word_add conn (word 1740))) s) =
    1` ASSUME_TAC THENL
   [rt20_arith; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `read (memory :> bytes32 (word_add conn
    (word 1640))) s = word 5` then
      ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[VAL_WORD; DIMINDEX_32] THENC
        NUM_REDUCE_CONV))
                   (AP_TERM `val:int32->num` th))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THEN rt20_conj_tac;;
let rt20_st1_ind0 =
  RULE_ASSUM_TAC(REWRITE_RULE[tls_hio_cap]) THEN
  rt20_val0 `read (memory :> bytes32 (word_add conn (word 1736))) s` THEN
  SUBGOAL_THEN `read (memory :> bytes32 (word_add conn (word 1720))) s = word
    0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `read (memory :> bytes64 (word_add conn (word 1712))) s =
        word 0 ==> read (memory :> bytes32 (word_add conn (word 1720))) s =
        word 0`
      then MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC);
    ALL_TAC] THEN
  rt20_val0 `read (memory :> bytes32 (word_add conn (word 1720))) s` THEN
  SUBGOAL_THEN `F` CONTR_TAC THEN rt20_arith;;
let rt20_nfin_tac =
  FIRST_X_ASSUM(fun th -> if concl th = `~(tls_nfin ms = 2)` then MP_TAC th
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `tls_nfin ms = 2` then REWRITE_TAC[th]
    else NO_TAC);;
let rt20_st1_full =
  REPEAT GEN_TAC THEN STRIP_TAC THEN rt20_unf1 THENL
   [rt20_unf2 THENL [rt20_st1_ind0; rt20_st1_conc]; rt20_nfin_tac];;

let S2N_RT20_STUF = prove(rt20_st1_stmt, rt20_st1_full);;

(* the facts of the environment that the path C34 reads *)
let rt20_elf_got_tac =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xffdd0; 0xffc08]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];;
let S2N_RT20_ENVF = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1048016))) s = imp "memset" /\
         read (memory :> bytes64(word(pc + 1047560))) s = imp "setsockopt" /\
         read (memory :> bytes64(word(pc + 1140512))) s =
         word(pc + 320720) /\
         read (memory :> bytes(word(pc + 1074704),32768)) s =
         num_of_wordlist tls13_handshakes_gcc13_O2 /\
         read (memory :> bytes(word(pc + 1140240),504)) s =
         num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
         read (memory :> bytes(word(pc + 1107472),32768)) s = hs12 /\
         read (memory :> bytes(word(pc + 1140744),504)) s = sm12`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [rt20_elf_got_tac;
    CONJ_TAC THENL
     [rt20_elf_got_tac;
      MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `s:armstate`;
                     `word(pc + 1140240):int64`; `pc:num`; `11`]
              TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      CONV_TAC(ONCE_DEPTH_CONV TLS13_TABLES_CONV_GCC13_O2) THEN
      REWRITE_TAC[GSYM WORD_ADD] THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]]]);;

let S2N_RT20_FLW = prove
 (`!(conn:int64) (s:armstate).
     (bit 0 (read (memory :> bytes32 conn) s) <=>
      bit 0 (read (memory :> bytes8 conn) s)) /\
     (bit 8 (read (memory :> bytes32 conn) s) <=>
      bit 0 (read (memory :> bytes8 (word_add conn (word 1))) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT; WORD_ADD_0] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[WORD_ADD_ASSOC] THEN
  BITBLAST_TAC);;

(* the view `in` of buffer_in is contained in the blob of buffer_in, a live
   block *)
let rt20_ind_stmt = `!(conn:int64) (live:H->(int64#num)list) (h:H)
  (s:armstate).
     s2n_int_bufs conn live h s /\ s2n_int_blobs conn live h s /\
     s2n_int_shape conn s /\
     ~(read (memory :> bytes64 (word_add conn (word 1712))) s = word 0)
     ==> ~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0) /\
         MEM (read (memory :> bytes64 (word_add conn (word 1672))) s,
              val(read (memory :> bytes32 (word_add conn (word 1680))) s))
             (live h) /\
         contained (read (memory :> bytes64 (word_add conn (word 1712))) s,
                    val(read (memory :> bytes32
                            (word_add conn (word 1744))) s))
                   (read (memory :> bytes64 (word_add conn (word 1672))) s,
                    val(read (memory :> bytes32
                            (word_add conn (word 1680))) s))`;;
let S2N_RT20_IND = prove(rt20_ind_stmt,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; s2n_int_shape;
    s2n_int_blobs; ALL; LET_DEF; LET_END_DEF; WORD_ADD_0; S2N_RT20_ADDW]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_conj(concl th) then STRIP_ASSUME_TAC th
    else NO_TAC)) THEN
  TRY(FIRST_ASSUM(fun th ->
      if concl th = `read (memory :> bytes64 (word_add conn (word 1712))) s =
        word 0` then
        FIRST_ASSUM(fun nt ->
          if concl nt = `~(read (memory :> bytes64 (word_add conn (word 1712)))
            s = word 0)` then CONTR_TAC (MP (NOT_ELIM nt) th) else NO_TAC)
      else NO_TAC)) THEN
  SUBGOAL_THEN `~(read (memory :> bytes64 (word_add conn (word 1672))) s = word
    0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `val (read (memory :> bytes32 (word_add conn (word 1680))) s)
      = 0` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `read (memory :> bytes64 (word_add conn (word 1672))) s =
          word 0 ==> read (memory :> bytes32 (word_add conn (word 1680))) s =
          word 0`
        then ASSUME_TAC(REWRITE_RULE[VAL_WORD_0] (AP_TERM `val:int32->num` (MP
          th (ASSUME `read (memory :> bytes64 (word_add conn (word 1672))) s =
          word 0`)))) else NO_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    rt20_arith;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `bit 0 (read (memory :> bytes8
     (word_add conn (word 1708))) s) ==> read (memory :> bytes64 (word_add conn
     (word 1672))) s = word 0 \/ MEM (read (memory :> bytes64 (word_add conn
     (word 1672))) s, val (read (memory :> bytes32 (word_add conn (word 1680)))
     s)) ((live:H->(int64#num)list) (h:H))` then
        DISJ_CASES_THEN2
          (fun e -> FIRST_ASSUM(fun nt -> if concl nt = `~(read (memory :>
            bytes64 (word_add conn (word 1672))) s = word 0)` then CONTR_TAC
            (MP (NOT_ELIM nt) e) else NO_TAC))
          ACCEPT_TAC
          (MP th (ASSUME `bit 0 (read (memory :> bytes8 (word_add conn (word
            1708))) s)`))
      else NO_TAC);
    MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    FIRST_ASSUM(fun th -> if concl th = `read (memory :> bytes64 (word_add conn
      (word 1712))) s = word_add (read (memory :> bytes64 (word_add conn (word
      1672))) s) (word 5)` then
        REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add (b:int64) (word 5)) b = word 5`;
      VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN rt20_arith]);;

let rt20_heap_stmt = `!(pc:num) (cfg:tls_cfg) (conn:int64)
    (live:H->(int64#num)list) (h:H) (ms:(byte list)list) (s:armstate)
    (regions:(int64#num)list) align (heap_repr:H->armstate->bool) alloc free.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h) /\
     s2n_int_heap pc cfg conn live h ms s /\
     s2n_int_bufs conn live h s /\
     s2n_int_hio conn live h ms s /\
     ~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0) /\
     ~(read (memory :> bytes64 (word_add conn (word 1712))) s = word 0)
     ==> EX (contained (conn,s2n_connection_size)) regions /\
         EX (contained (read (memory :> bytes64 (word_add conn (word 1872))) s,
                        val(read (memory :> bytes32
                                (word_add conn (word 1880))) s))) regions /\
         EX (contained (read (memory :> bytes64 (word_add conn (word 1712))) s,
                        val(read (memory :> bytes32
                                (word_add conn (word 1744))) s))) regions /\
         nonoverlapping (conn,s2n_connection_size)
           (read (memory :> bytes64 (word_add conn (word 1872))) s,
            val(read (memory :> bytes32 (word_add conn (word 1880))) s)) /\
         nonoverlapping (conn,s2n_connection_size)
           (read (memory :> bytes64 (word_add conn (word 1712))) s,
            val(read (memory :> bytes32 (word_add conn (word 1744))) s)) /\
         nonoverlapping
           (read (memory :> bytes64 (word_add conn (word 1872))) s,
            val(read (memory :> bytes32 (word_add conn (word 1880))) s))
           (read (memory :> bytes64 (word_add conn (word 1712))) s,
            val(read (memory :> bytes32 (word_add conn (word 1744))) s)) /\
         MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
              val(read (memory :> bytes32 (word_add conn (word 1880))) s))
             (live h) /\
         EX (contained (read (memory :> bytes64 (word_add conn (word 1712))) s,
                        val(read (memory :> bytes32
                                (word_add conn (word 1744))) s))) (live h)`;;

let rt20_heap_pre =

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_int_heap" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_int_heap] th) else NO_TAC) THEN
  (* the facts of the view in *)
  FIRST_ASSUM(fun bufs -> if has_const_named "s2n_int_bufs" (concl bufs) then
   FIRST_ASSUM(fun blobs -> if has_const_named "s2n_int_blobs" (concl blobs)
     then
    FIRST_ASSUM(fun shape -> if has_const_named "s2n_int_shape" (concl shape)
      then
     FIRST_ASSUM(fun ne -> if concl ne = `~(read (memory :> bytes64 (word_add
       conn (word 1712))) s = word 0)` then
      MP_TAC(MP (ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
        `s:armstate`] S2N_RT20_IND) (end_itlist CONJ [bufs; blobs; shape; ne]))
      else NO_TAC) else NO_TAC) else NO_TAC) else NO_TAC) THEN
  STRIP_TAC THEN
  (* the blob of handshake.io is live *)
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_int_hio" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_int_hio; LET_DEF; LET_END_DEF] th) else
      NO_TAC) THEN
  (* second disjunct: hdata = 0 *)
  TRY(FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes64 (word_add conn (word 1872))) s =
      word 0` then
      FIRST_ASSUM(fun nt -> if concl nt = `~(read (memory :> bytes64 (word_add
        conn (word 1872))) s = word 0)` then CONTR_TAC (MP (NOT_ELIM nt) th)
        else NO_TAC)
    else NO_TAC)) THEN
  ALL_TAC;;

let S2N_RT20_MEM_EX = prove
 (`!(y:int64#num) (b:int64#num) (l:(int64#num)list).
     MEM b l /\ contained y b ==> EX (contained y) l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]);;

let S2N_RT20_PW12 = prove
 (`!(e0:int64#num) e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11.
     PAIRWISE nonoverlapping [e0;e1;e2;e3;e4;e5;e6;e7;e8;e9;e10;e11]
     ==> nonoverlapping e0 e6 /\ nonoverlapping e0 e10 /\
         nonoverlapping e6 e10`,
  REWRITE_TAC[PAIRWISE; ALL] THEN MESON_TAC[]);;

let S2N_RT20_CREFL = prove
 (`!(a:int64) n. contained (a,n) (a,n)`,
  REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]);;

let rt20_heap_rest =
  SUBGOAL_THEN `bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `s2n_int_shape conn s` then
      MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[s2n_int_shape;
        ALL; LET_DEF; LET_END_DEF; WORD_ADD_0; S2N_RT20_ADDW] th)) else NO_TAC)
        THEN
    STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `PAIRWISE nonoverlapping (s2n_owned
    conn s)` then
     MP_TAC(MATCH_MP S2N_RT20_PW12 (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; S2N_RT20_ADDW;
       WORD_ADD_0] th))) else NO_TAC) THEN
  FIRST_ASSUM(fun b0 -> if concl b0 = `bit 0 (read (memory :> bytes8 (word_add
    conn (word 1708))) s)` then
   FIRST_ASSUM(fun n1 -> if concl n1 = `~(read (memory :> bytes64 (word_add
     conn (word 1672))) s = word 0)` then
    FIRST_ASSUM(fun n2 -> if concl n2 = `~(read (memory :> bytes64 (word_add
      conn (word 1872))) s = word 0)` then
      REWRITE_TAC[s2n_fp_blk; b0; n1; n2] else NO_TAC) else NO_TAC) else
        NO_TAC) THEN
  STRIP_TAC THEN
  (* the live blocks are in regions *)
  FIRST_ASSUM(fun am -> if has_const_named "allocator_model" (concl am) then
   FIRST_ASSUM(fun hr -> if has_const_named "heap_repr" (concl hr) || (is_comb
     (concl hr) && is_comb (rator (concl hr)) && fst(dest_var(rator(rator(concl
     hr)))) = "heap_repr") then
    let lr p = fun mem -> MATCH_MP (SPEC_ALL S2N_RIO_LIVE_REGION) (CONJ am
      (CONJ hr mem)) in
    ALL_TAC else NO_TAC) else NO_TAC) THEN
  ALL_TAC;;

let rt20_hp_conn = `conn:int64`;;
let rt20_hp_bd = `read (memory :> bytes64 (word_add conn (word 1672))) s`;;
let rt20_hp_bsz = `val (read (memory :> bytes32 (word_add conn (word 1680)))
  s)`;;
let rt20_hp_hd = `read (memory :> bytes64 (word_add conn (word 1872))) s`;;
let rt20_hp_hsz = `val (read (memory :> bytes32 (word_add conn (word 1880)))
  s)`;;
let rt20_hp_id = `read (memory :> bytes64 (word_add conn (word 1712))) s`;;
let rt20_hp_ihw = `val (read (memory :> bytes32 (word_add conn (word 1744)))
  s)`;;

let rt20_hp_lr p n =
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s:armstate`; p; n] S2N_RIO_LIVE_REGION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let rt20_hp_sub b1 l1 b2 l2 b1' l1' b2' l2' =
  MP_TAC(ISPECL [b1;l1;b2;l2;b1';l1';b2';l2'] NONOVERLAPPING_SUBREGIONS) THEN
  ANTS_TAC;;

let rt20_heap_fin =
  REPEAT CONJ_TAC THENL
   [rt20_hp_lr rt20_hp_conn `4280` THEN DISCH_THEN ACCEPT_TAC;
    rt20_hp_lr rt20_hp_hd rt20_hp_hsz THEN DISCH_THEN ACCEPT_TAC;
    rt20_hp_lr rt20_hp_bd rt20_hp_bsz THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [rt20_hp_id; rt20_hp_ihw; rt20_hp_bd; rt20_hp_bsz;
                         `regions:(int64#num)list`] S2N_RT20_EXC) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    rt20_hp_sub rt20_hp_conn `4280` rt20_hp_bd rt20_hp_bsz
                rt20_hp_conn `4280` rt20_hp_id rt20_hp_ihw THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[S2N_RT20_CREFL];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    rt20_hp_sub rt20_hp_bd rt20_hp_bsz rt20_hp_hd rt20_hp_hsz
                rt20_hp_id rt20_hp_ihw rt20_hp_hd rt20_hp_hsz THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[S2N_RT20_CREFL]];
      DISCH_THEN(fun th -> ACCEPT_TAC(REWRITE_RULE[NONOVERLAPPING_SYM] th))];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(ISPECL [mk_pair(rt20_hp_id,rt20_hp_ihw);
                         mk_pair(rt20_hp_bd,rt20_hp_bsz);
                         `(live:H->(int64#num)list) h`] S2N_RT20_MEM_EX) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_RT20_HEAP = prove(rt20_heap_stmt,
  rt20_heap_pre THEN rt20_heap_rest THEN rt20_heap_fin);;

let S2N_RT20_CFGBITS = prove
 (`!pc (conn:int64) (s:armstate).
     s2n_cfg_ok pc conn s
     ==> ~bit 0 (read (memory :> bytes32 conn) s) /\
         ~bit 8 (read (memory :> bytes32 conn) s) /\
         ~bit 2 (read (memory :> bytes8 conn) s) /\
         ~bit 1 (read (memory :> bytes8
                 (read (memory :> bytes64 (word_add conn (word 8))) s)) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF; WORD_ADD_0] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_RT20_FLW]);;

let S2N_RT20_FLD1 = prove
 (`!(conn:int64) tr (s:armstate).
     s2n_srv_fields_in conn tr s
     ==> read (memory :> bytes32 (word_add conn (word 92))) s = word 0 /\
         val (read (memory :> bytes32 (word_add conn (word 2028))) s) < 256 /\
         val (read (memory :> bytes32 (word_add conn (word 2032))) s) < 30`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* side 1: the derived facts in ghost form *)
let rt20_ghost_eqs (asl:(string*thm)list) =
  map snd (filter (fun (_,th) ->
    let c = concl th in
    is_eq c && is_var (rand c) &&
    (match lhand c with
       Comb(Comb(Const("read",_),_),_) -> true | _ -> false)) asl);;
(* an assumption of the form: stripped, in ghost form *)
let rt20_ghostify th =
  W(fun (asl,_) -> STRIP_ASSUME_TAC(REWRITE_RULE (rt20_ghost_eqs asl) th));;
let rt20_find (p:term->bool) =
  fun (asl,w) -> snd(find (fun (_,th) -> p (concl th)) asl);;
let rt20_has c = fun t -> has_const_named c t;;
(* the lemma of the bounds of a region of a list of regions *)
let S2N_RT20_EXBOUND = prove
 (`!(x:int64) k (regions:(int64#num)list).
     EX (contained (x,k)) regions /\
     ALL (\(a,n). val a + n < 2 EXP 64) regions
     ==> val x + k <= 2 EXP 64`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`regions:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  SUBGOAL_THEN `?a:int64 n:num. h = (a,n)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_NOWRAP THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `n:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* side 1: unfold the record state *)
let rt20_s1_unfold =
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_rio_rdok" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rio_rdok; s2n_rio_recm; s2n_drv_mem_mid;
      S2N_RT20_G1_FIELDS] th) else NO_TAC);;

(* side 1: the abstract facts and the stuffer facts *)
let rt20_asm_term t = FIRST_ASSUM(fun th -> if concl th = t then ALL_TAC else
  NO_TAC);;
let rt20_s1_abs =
  SUBGOAL_THEN `~(tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 2)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `tls_srv_reads P cfg (g:tls_ghost)`
     then
      ACCEPT_TAC (MATCH_MP TLS_SRV_READS_NFIN th) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (hb:byte list) < tls_hio_cap` ASSUME_TAC THENL
   [FIRST_ASSUM(fun hbth -> if concl hbth = `hb = tls_g_hb (g:tls_ghost)` then
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `ty:byte`;
        `d:byte list`; `p:bool`; `k:num`] S2N_RT20_ROOM) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(fun th -> ACCEPT_TAC(REWRITE_RULE[SYM hbth] th))]
      else NO_TAC);
    ALL_TAC];;
let rt20_s1_heapparts =
  FIRST_ASSUM(fun th -> if has_const_named "s2n_int_heap" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_int_heap] th) else NO_TAC);;
let rt20_s1_stuf =
  MP_TAC(ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h':H`; `s:armstate`;
    `tls_g_ri (g:tls_ghost)`; `ty:byte`; `d:byte list`; `p:bool`; `hb:byte
    list`; `tls_ev_msgs (tls_g_tr (g:tls_ghost))`] S2N_RT20_STUF) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

let rt20_s1_stuf2 =
  MP_TAC(ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h':H`; `s:armstate`;
    `tls_g_ri (g:tls_ghost)`; `ty:byte`; `d:byte list`; `p:bool`; `hb:byte
    list`; `tls_ev_msgs (tls_g_tr (g:tls_ghost))`] S2N_RT20_STUF) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> W(fun (asl,_) -> STRIP_ASSUME_TAC(REWRITE_RULE (map snd
    (filter (fun (_,th) -> let c = concl th in is_eq c && is_var (rand c) &&
    (match lhand c with Comb(Comb(Const("read",_),_),_) -> true | _ -> false))
    asl)) th)));;

(* side 1, stage 2: the derived facts in ghost form *)
let rt20_s1_env =
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_srv_env pc imp hs12 sm12 s` then
      (rt20_ghostify (MATCH_MP S2N_HSL_ENV_GOT th) THEN
       rt20_ghostify (MATCH_MP S2N_RT20_ENVF th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_cfg_ok pc conn s` then
      rt20_ghostify (MATCH_MP S2N_RT20_CFGBITS th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_srv_fields_in conn (tls_g_tr g) s` then
      rt20_ghostify (MATCH_MP S2N_RT20_FLD1 th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_srv_cb conn recvf sendf rctx sctx s` then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_cb] th)
    else NO_TAC);;

(* the heap facts *)
let rt20_s1_heap =
  MP_TAC(ISPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
    `live:H->(int64#num)list`; `h':H`; `tls_ev_msgs (tls_g_tr (g:tls_ghost))`;
    `s:armstate`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`; `free:H->int64->H`]
    S2N_RT20_HEAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           W(fun (asl,w) ->
              REWRITE_TAC (rt20_ghost_eqs asl) THEN FIRST_ASSUM ACCEPT_TAC)];
    DISCH_THEN(fun th -> rt20_ghostify th)];;

(* the exit class for a tail that starts with the byte 1 *)
let rt20_s1_x8 =
  SUBGOAL_THEN `hwc = word 0:int32 \/ ~(z = word 1:byte)` ASSUME_TAC THENL
   [ASM_CASES_TAC `hwc = word 0:int32` THENL
     [ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(hb:byte list = [])` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        FIRST_ASSUM(fun th -> if concl th = `val (hwc:int32) = LENGTH ([]:byte
          list)` then
            MP_TAC(REWRITE_RULE[LENGTH; VAL_EQ_0] th) else NO_TAC) THEN
        FIRST_ASSUM(fun nt -> if concl nt = `~(hwc = word 0:int32)` then
            DISCH_THEN(fun e -> ACCEPT_TAC(MP (NOT_ELIM nt) e)) else NO_TAC);
        ALL_TAC] THEN
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `ty:byte`;
        `d:byte list`; `p:bool`; `k:num`] S2N_RT20_X8) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM(fun hbth -> if concl hbth = `hb = tls_g_hb (g:tls_ghost)`
         then
          REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM
             ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM(fun nt -> if concl nt = `~(hb:byte list = [])` then
              ACCEPT_TAC(REWRITE_RULE[hbth] nt) else NO_TAC);
            FIRST_ASSUM(fun imp -> if concl imp = `~(hb:byte list = []) ==> z =
              HD hb` then
              FIRST_ASSUM(fun nt -> if concl nt = `~(hb:byte list = [])` then
                FIRST_ASSUM(fun zth -> if concl zth = `z = word 1:byte` then
                  ACCEPT_TAC(REWRITE_RULE[hbth] (TRANS (SYM (MP imp nt)) zth))
                  else NO_TAC) else NO_TAC) else NO_TAC);
            FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]
          else NO_TAC);
        DISCH_TAC THEN
        FIRST_ASSUM(fun nt -> if is_neg (concl nt) && has_const_named
          "tls_srv_exit" (concl nt) then
          FIRST_ASSUM(fun e -> if concl e = rand (concl nt) then ACCEPT_TAC (MP
            (NOT_ELIM nt) e) else NO_TAC)
          else NO_TAC)]];
    ALL_TAC];;

(* side 1, stage 3: the conjuncts that need a step *)
let S2N_RT20_SPW = prove
 (`!(sp:int64). word_add (word_sub sp (word 112)) (word 8) = word_sub sp (word
   104) /\
                word_add (word_sub sp (word 112)) (word 16) = word_sub sp (word
                  96) /\
                word_add (word_sub sp (word 112)) (word 24) = word_sub sp (word
                  88)`,
  GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;
let rt20_s1_apart =
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;
let rt20_s1_alts =
  [REWRITE_TAC[S2N_RT20_SPW] THEN FIRST_ASSUM ACCEPT_TAC;
   FIRST_ASSUM(fun eq -> if concl eq = `read (memory :> bytes32 (word_add conn
     (word 1904))) s = hhwm` then
     REWRITE_TAC[eq] THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC);
   FIRST_ASSUM(fun e0 -> if concl e0 = `read (memory :> bytes32 (word_add conn
     (word 1736))) s = word 0` then
     FIRST_ASSUM(fun e1 -> if concl e1 = `read (memory :> bytes32 (word_add
       conn (word 1736))) s = rc` then
       ACCEPT_TAC(TRANS (SYM e1) e0) else NO_TAC) else NO_TAC);
   FIRST_ASSUM(fun th -> if concl th = `val (hwc:int32) + 1 <= val
     (hsize:int32)` then
     MP_TAC th THEN ARITH_TAC else NO_TAC);
   MP_TAC(SPECL [`conn:int64`; `4280`; `regions:(int64#num)list`]
     S2N_RT20_EXBOUND) THEN
   ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
     ACCEPT_TAC];
   rt20_s1_apart];;

(* side 1 (the precondition implies that of the mini theorem): the tactic *)
let S2N_RT20_SIDE1_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  rt20_s1_unfold THEN rt20_s1_abs THEN rt20_s1_heapparts THEN
  rt20_s1_stuf2 THEN rt20_s1_env THEN rt20_s1_heap THEN rt20_s1_x8 THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN FIRST rt20_s1_alts;;


(* ------------------------------------------------------------------------- *)
(* SIDE 2 (the frame of the mini theorem is inside the frame of the          *)
(* statement under the precondition) and the lemmas of side 3 about the      *)
(* regions: the list of regions as the frame of the callees, the             *)
(* preservation of the allocator state by a frame inside the live blocks,    *)
(* the regions inside the connection block.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20_FRAME37_MAP = prove
 (`!conn:int64 sp sk tlsb eloc hdata hsize ind ihwm.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word(sk + 130832)),
                                 sk + 130832);
                 memory :> bytes(tlsb,36);
                 memory :> bytes(eloc,4);
                 memory :> bytes(word_add conn (word 1624),5);
                 memory :> bytes(word_add conn (word 1656),13);
                 memory :> bytes(word_add conn (word 1696),8);
                 memory :> bytes(word_add conn (word 1708),1);
                 memory :> bytes(word_add conn (word 1712),40);
                 memory :> bytes(word_add conn (word 1792),4);
                 memory :> bytes(word_add conn (word 1896),13);
                 memory :> bytes(word_add conn (word 2032),4);
                 memory :> bytes(hdata:int64,val (hsize:int32));
                 memory :> bytes(ind:int64,val (ihwm:int32))] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) ([]:(int64#num)list))) =
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r)
                 (s2n_rt20_wl conn sp sk tlsb eloc hdata hsize ind ihwm)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rt20_wl; MAP; MAYCHANGE; SEQ_ID]);;

let S2N_RT20_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_SYM]);;

let S2N_RT20_KEEP2 = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (Wo:(int64#num)list) (Wl:(int64#num)list) (s:armstate) s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     ALL (\y. ALL (nonoverlapping y) regions) Wo /\
     ALL (\y. EX (contained y) (live h)) Wl /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND Wo Wl))) s s'
     ==> heap_repr h s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[allocator_model] o check (fun th ->
        can (find_term (fun t -> is_const t && fst(dest_const t) =
          "allocator_model"))
            (concl th))) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`; `s':armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `za:int64` THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_RT20_FRAME_BYTES THEN
  EXISTS_TAC `APPEND (Wo:(int64#num)list) Wl` THEN
  ASM_REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`\y:int64#num. ALL (nonoverlapping y) regions`;
                         `nonoverlapping (za:int64,1)`; `Wo:(int64#num)list`]
                           ALL_IMP) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:int64#num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`\y:int64#num. EX (contained y)
      ((live:H->(int64#num)list) h)`;
                         `nonoverlapping (za:int64,1)`; `Wl:(int64#num)list`]
                           ALL_IMP) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:int64#num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[S2N_RT20_NOV_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[]]);;

let S2N_RT20_CONN_SUB = prove
 (`!(conn:int64) c n. val conn + 4280 <= 2 EXP 64 /\ c + n <= 4280
     ==> contained (word_add conn (word c),n) (conn,4280)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (b:int64) (word c)) b = word c`;
              VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `c MOD 2 EXP 64 = c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_RT20_NOV_CONN = prove
 (`!(x:int64#num) (conn:int64) c n.
     nonoverlapping x (conn,4280) /\ val conn + 4280 <= 2 EXP 64 /\
     c + n <= 4280
     ==> nonoverlapping x (word_add conn (word c),n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`p1:int64`; `p2:num`; `conn:int64`; `4280`] THEN
  ASM_REWRITE_TAC[S2N_RT20_CREFL] THEN
  MATCH_MP_TAC S2N_RT20_CONN_SUB THEN ASM_REWRITE_TAC[]);;

(* the frame goal when the left frame ends with the empty MAP *)
let S2N_RT20_FRAME2_TAC =
  REWRITE_TAC[GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     let idem = S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator w)) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL
      [ACCEPT_TAC tr;
       CONV_TAC(LAND_CONV(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID])) THEN
       S2N_RT20_ALLOC_SUBSUMED_TAC idem]);;

(* side 2: the frame of the mini theorem is inside that of the statement *)
let S2N_RT20_SIDE2_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN BETA_TAC THEN
    STRIP_TAC THEN
  rt20_s1_unfold THEN rt20_s1_abs THEN rt20_s1_heapparts THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN rt20_s1_stuf2 THEN rt20_s1_heap
    THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `regions:(int64#num)list`]
    S2N_RT20_EXBOUND) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  S2N_RT20_FRAME2_TAC;;

(* side 3: the common prefix and the facts about the callbacks' region *)
let rt20_s3_prefix =
  rt20_s1_unfold THEN rt20_s1_abs THEN rt20_s1_heapparts THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN rt20_s1_stuf2 THEN
  rt20_s1_heap THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `regions:(int64#num)list`]
    S2N_RT20_EXBOUND) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* the frame in the form with the list of regions *)
let rt20_frame_map_thm =
  W(fun (asl,_) ->
    let fr = snd(find (fun (_,th) -> is_frame_between `s:armstate`
      `s':armstate` th) asl) in
    ASSUME_TAC(REWRITE_RULE[S2N_RT20_FRAME37_MAP] fr));;

(* (io,iol) is apart from the regions of the frame *)
let rt20_s3_io_apart =
  MAP_EVERY (fun x -> SUBGOAL_THEN
    (mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                     `(io:int64,iol:num)`), x)) ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN rt20_s1_apart; ALL_TAC])
    [`(conn:int64,4280)`; `(hdata:int64,val (hsize:int32))`; `(ind:int64,val
      (ihwm:int32))`];;

let rt20_s3_io_all =
  REWRITE_TAC[s2n_rt20_wl; ALL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_RT20_NOV_CONN THEN REPEAT CONJ_TAC THENL
          [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]];;

(* the bytes of the callbacks' region are those of s *)
let rt20_s3_io =
  rt20_s3_io_apart THEN rt20_frame_map_thm THEN
  MP_TAC(SPECL [`s2n_rt20_wl conn stackpointer sk tlsb eloc hdata hsize ind
    ihwm`; `io:int64`; `iol:num`; `s:armstate`; `s':armstate`]
    S2N_RT20_FRAME_BYTES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [rt20_s3_io_all; FIRST_ASSUM(fun th -> if is_frame_between
     `s:armstate` `s':armstate` th && has_const_named "s2n_rt20_wl" (concl th)
     then ACCEPT_TAC th else NO_TAC)];
    DISCH_TAC];;

(* the failure of the handler: the site +1104 *)
let rt20_s3_qf =
  DISJ2_TAC THEN DISJ2_TAC THEN REWRITE_TAC[s2n_drv_ufail] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `s2n_handshake_read_io + 1104` THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_drv_ufail_sites; MEM] THEN CONV_TAC NUM_REDUCE_CONV;
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN FIRST_ASSUM ACCEPT_TAC];
    DISJ1_TAC THEN
    FIRST_ASSUM(fun th -> if concl th = `read X0 s' = word 0xffffffff:int64`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[BIT_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    EXISTS_TAC `s2n_rio_gf g k` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun io -> if concl io = `read (memory :> bytes (io,iol)) s' =
        read (memory :> bytes (io,iol)) s` then
        REWRITE_TAC[S2N_RT20_GF_FIELDS; io] THEN FIRST_ASSUM ACCEPT_TAC else
          NO_TAC);
      FIRST_ASSUM(fun io -> if concl io = `read (memory :> bytes (io,iol)) s' =
        read (memory :> bytes (io,iol)) s` then
        REWRITE_TAC[S2N_RT20_GF_FIELDS; io] THEN FIRST_ASSUM ACCEPT_TAC else
          NO_TAC)]];;


(* ------------------------------------------------------------------------- *)
(* SIDE 3 (the postcondition of the mini theorem and the precondition give   *)
(* the postcondition of the piece): the bytes kept outside the regions of    *)
(* the frame, the offsets of the fields of the connection, the splitting of  *)
(* the invariant K, the ghost state of the tail, the abstract facts about    *)
(* it, the fragment of one byte, the table lemmas that give the message      *)
(* number after the tail, the tactics of the failure path and of the success *)
(* path.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* the bytes outside the regions of the frame are those of s *)
let S2N_RT20_KEEP3 = prove
 (`(!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,8)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                  SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s) /\
   (!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,4)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                  SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s) /\
   (!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,1)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                  SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_RT20_FRAME_BYTES) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES64; S2N_HSL_READ_BYTES32;
              S2N_HSL_READ_BYTES8] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_RT20_NOV_OFFS = prove
 (`!(conn:int64) a n b m.
     (a + n <= b \/ b + m <= a) /\ a + n <= 4280 /\ b + m <= 4280
     ==> nonoverlapping (word_add conn (word a),n) (word_add conn (word b),m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (c:int64) (word a)) (word_add c
    (word b)) =
               word_sub (word a) (word b)`] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `a MOD 2 EXP 64 = a /\ b MOD 2 EXP 64 = b` STRIP_ASSUME_TAC
    THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* the abstract part of the success path of the tail *)
let S2N_RT20_WIRE_CCS = prove
 (`!P tr ss ro. tls_srv_wire P (APPEND tr [EvCcs T]) ss ro =
                tls_srv_wire P tr ss ro`,
  REWRITE_TAC[tls_srv_wire; TLS_EV_MSGS_APPEND_CCS]);;

let S2N_RT20_IMP_AND = TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;;

let S2N_RT20_FIELDS_SPLIT = prove
 (`!(conn:int64) tr (s:armstate).
     s2n_srv_fields_in conn tr s <=>
     s2n_rt20_fnm conn tr s /\ s2n_rt20_mnp conn tr s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; s2n_rt20_fnm; s2n_rt20_mnp; LET_DEF;
              LET_END_DEF; S2N_RT20_IMP_AND] THEN
  EQ_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let S2N_RT20_K_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     s2n_rt20_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_rt20_mnp conn (tls_g_tr g) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_mp_K; s2n_rt20_K; S2N_RT20_FIELDS_SPLIT] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* K at the state with the record read, from the two parts of the invariant *)
let S2N_RT20_K_OF_REC = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g hb d s.
     s2n_rio_recm pc imp hs12 sm12 pkv ka kl cfg conn recvf sendf rctx sctx
       io iol inpf outpf live h g hb d s /\
     s2n_rio_recc pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g s
     ==> s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
           conn recvf sendf rctx sctx io iol inpf outpf live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_recm; s2n_rio_recc; s2n_drv_mem_mid; s2n_mp_K;
              s2n_drv_int_core; S2N_MP_INT_HEAP_SPLIT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the ghost state of the tail: the trace has the event of the record *)
let s2n_rt20_gq = new_definition
 `s2n_rt20_gq (g:tls_ghost) (p:bool) (k:num) : tls_ghost =
    TlsGhost (tls_g_ss g) (APPEND (tls_g_tr g) [EvCcs T]) []
             (APPEND (tls_g_ri g) [TlsRec (word 20) [word 1] p])
             (tls_g_ro g)
             (APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g))) []
             (tls_g_S g)
             (SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g))`;;

let S2N_RT20_GQ_FIELDS = prove
 (`!g p k.
     tls_g_ss (s2n_rt20_gq g p k) = tls_g_ss g /\
     tls_g_tr (s2n_rt20_gq g p k) = APPEND (tls_g_tr g) [EvCcs T] /\
     tls_g_fl (s2n_rt20_gq g p k) = [] /\
     tls_g_ri (s2n_rt20_gq g p k) =
       APPEND (tls_g_ri g) [TlsRec (word 20) [word 1] p] /\
     tls_g_ro (s2n_rt20_gq g p k) = tls_g_ro g /\
     tls_g_R (s2n_rt20_gq g p k) =
       APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_rest (s2n_rt20_gq g p k) = [] /\
     tls_g_S (s2n_rt20_gq g p k) = tls_g_S g /\
     tls_g_inp (s2n_rt20_gq g p k) =
       SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)`,
  REWRITE_TAC[s2n_rt20_gq; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

(* the new last conjunct of s2n_int_misc (D1b-xv, a249) reads only the     *)
(* messages of the trace and the records read: the event of the record of  *)
(* the client appended to the trace changes neither                        *)
let S2N_RT20_NOPROT_CCS = prove
 (`!(ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
    (R:byte list) (rest:byte list) (S:byte list) (inp:byte list).
     s2n_int_noprot (TlsGhost ss (APPEND tr [EvCcs T]) [] ri ro R rest S inp)
     <=> s2n_int_noprot (TlsGhost ss tr [] ri ro R rest S inp)`,
  REWRITE_TAC[s2n_int_noprot; tls_g_tr; tls_g_ri; TLS_EV_MSGS_APPEND_CCS]);;

(* K without the message number is the same for a trace with the event of  *)
(* the record of the client appended: it reads only the messages and the   *)
(* bytes sent (the events that are no messages do not count)               *)
let S2N_RT20_K_GHOST = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) ss tr ri ro R S inp (s:armstate).
     s2n_rt20_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h
       (TlsGhost ss tr [] ri ro R [] S inp) s
     ==> s2n_rt20_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
           cfg conn recvf sendf rctx sctx io iol inpf outpf live h
           (TlsGhost ss (APPEND tr [EvCcs T]) [] ri ro R [] S inp) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rt20_K; s2n_rt20_fnm; s2n_rel_rec; s2n_int_misc;
              s2n_int_out; tls_g_out; tls_g_wire; tls_g_ss; tls_g_tr;
              tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              tls_g_inp; APPEND_NIL; S2N_RT20_WIRE_CCS; TLS_EV_MSGS_APPEND_CCS;
              S2N_RT20_NOPROT_CCS; LET_DEF; LET_END_DEF] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RT20_HB_GQ = prove
 (`!g p k. tls_g_hb (s2n_rt20_gq g p k) = tls_g_hb g`,
  REWRITE_TAC[tls_g_hb; S2N_RT20_GQ_FIELDS; TLS_EV_RECV_MSGS_APPEND_CCS;
              TLS_IN_HS_APPEND_CCS]);;

let rt20_proj = [tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R;
                 tls_g_rest; tls_g_S; tls_g_inp];;

let rt20_abs_qs_stmt =
 `!P cfg (g:tls_ghost) (p:bool) (k:num).
     tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
     tls_g_S g = tls_g_wire P g /\ tls_g_hb g = [] /\
     0 < k /\ k <= LENGTH (tls_g_inp g) /\
     s2n_rio_wire P (s2n_rio_g1 g (word 20) [word 1] p k) /\
     tls_srv_next_event (tls_g_tr g) RecvChangeCipherSpec
     ==> tls_inv_abs P cfg (s2n_rt20_gq g p k) /\
         tls_head_ok P cfg (s2n_rt20_gq g p k) /\
         tls_cont P cfg g (s2n_rt20_gq g p k) /\
         tls_rd_shape g (s2n_rt20_gq g p k) /\
         tls_g_S (s2n_rt20_gq g p k) = tls_g_wire P (s2n_rt20_gq g p k)`;;

let rt20_abs_qs_tac =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT_TCL STRIP_THM_THEN SUBST_ALL_TAC
    (ISPEC `g:tls_ghost` (cases "tls_ghost")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE([tls_srv_reads; tls_g_hb; tls_g_wire] @
                              rt20_proj @ [S2N_RT20_G1_FIELDS; s2n_rio_wire]))
                                THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj (concl th) && has_const_named "tls_in_wait" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `a2 = []:tls_ev list` then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj (concl th) && has_const_named "tls_wire_in" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  SUBGOAL_THEN `tls_inv_abs P cfg
    (TlsGhost a0 (APPEND a1 [EvCcs T]) []
       (APPEND a3 [TlsRec (word 20) [word 1] p]) a4
       (APPEND a5 (SUB_LIST(0,k) a8)) [] a7
       (SUB_LIST(k,LENGTH a8 - k) a8))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `a0:byte list`;
                  `a1:tls_ev list`; `a3:tls_rec list`; `a4:tls_rec list`;
                  `a5:byte list`; `a6:byte list`; `a7:byte list`;
                  `a8:byte list`; `APPEND (a5:byte list) (SUB_LIST(0,k)
                    (a8:byte list))`;
                  `SUB_LIST(k,LENGTH (a8:byte list) - k) a8`; `p:bool`]
                 TLS_INV_ABS_CCS_RECV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[tls_hb] THEN FIRST_ASSUM
        ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_srv_reads P cfg
    (TlsGhost a0 a1 [] a3 a4 a5 a6 a7 a8)` ASSUME_TAC THENL
   [REWRITE_TAC[tls_srv_reads; tls_g_fl; tls_g_tr] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_rt20_gq; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`;
      `TlsGhost a0 a1 [] a3 a4 a5 a6 a7 a8`;
      `TlsGhost a0 (APPEND a1 [EvCcs T]) []
         (APPEND a3 [TlsRec (word 20) [word 1] p]) a4
         (APPEND (a5:byte list) (SUB_LIST(0,k) (a8:byte list))) [] a7
         (SUB_LIST(k,LENGTH a8 - k) a8)`;
      `[word 1:byte]`; `p:bool`] TLS_RD_SHAPE_HEAD_OK_CCS) THEN
    REWRITE_TAC[tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R;
                tls_g_rest; tls_g_S; tls_g_inp] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    (* tls_cont *)
    REWRITE_TAC([tls_cont; tls_adv] @ rt20_proj) THEN
    CONJ_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[tls_is_prefix; APPEND_NIL] THEN
        EXISTS_TAC `[EvCcs T]` THEN REWRITE_TAC[];
        REWRITE_TAC[tls_is_prefix] THEN
        EXISTS_TAC `[TlsRec (word 20) [word 1:byte] p]` THEN REWRITE_TAC[];
        MATCH_ACCEPT_TAC TLS_IS_PREFIX_REFL;
        MATCH_ACCEPT_TAC TLS_IS_PREFIX_REFL];
      FIRST_ASSUM ACCEPT_TAC];
    (* tls_rd_shape *)
    REWRITE_TAC([tls_rd_shape] @ rt20_proj) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LENGTH_SUB_LIST] THEN REWRITE_TAC[MIN] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      EXISTS_TAC `TlsRec (word 20) [word 1:byte] p` THEN
      REWRITE_TAC[tls_rec_evs; TLS_W20_NE_W22]];
    (* the bytes sent *)
    REWRITE_TAC([tls_g_wire] @ rt20_proj @ [APPEND_NIL; S2N_RT20_WIRE_CCS])
      THEN
    RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_RT20_ABS_QS = prove(rt20_abs_qs_stmt, rt20_abs_qs_tac);;

(* the fragment of a record of one byte is the byte at the start of `in` *)
let S2N_RT20_D1 = prove
 (`!(conn:int64) ri ty (d:byte list) p (s:armstate).
     s2n_drv_in_rec conn (APPEND ri [TlsRec ty d p]) d s /\ LENGTH d = 1 /\
     read (memory :> bytes32 (word_add conn (word 1736))) s = word 0
     ==> d = [read (memory :> bytes8
                (read (memory :> bytes64 (word_add conn (word 1712))) s)) s]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_drv_in_rec" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_drv_in_rec; LET_DEF; LET_END_DEF;
      LAST_APPEND; LAST; NOT_CONS_NIL; s2n_rec_len; READ_BYTELIST_EQ_BYTES;
      WORD_ADD_0] th) else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; SUB_0]) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `read (memory :> bytes32 (word_add conn
    (word 1736))) s = word 0` then
    RULE_ASSUM_TAC(REWRITE_RULE[th; VAL_WORD_0; WORD_ADD_0; SUB_0]) else
      NO_TAC) THEN
  REPEAT_TCL STRIP_THM_THEN SUBST_ALL_TAC (ISPEC `d:byte list` list_CASES)
    THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `LENGTH ([]:byte list) = 1` then
      MP_TAC th else NO_TAC) THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    SUBGOAL_THEN `t:byte list = []` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
      FIRST_X_ASSUM(fun th -> if concl th = `LENGTH (CONS (h:byte) t) = 1` then
        MP_TAC th else NO_TAC) THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val (read (memory :> bytes32 (word_add conn (word 1740))) s)
      = 1` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if concl th = `val (read (memory :> bytes32
       (word_add conn (word 1740))) s) = LENGTH [h:byte]` then MP_TAC th else
       NO_TAC) THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT20_B8; num_of_bytelist; MULT_CLAUSES;
      ADD_CLAUSES]) THEN
    FIRST_X_ASSUM(fun th -> if concl th = `val (read (memory :> bytes32
      (word_add conn (word 1740))) s) = 1` then
      RULE_ASSUM_TAC(REWRITE_RULE[th; S2N_RT20_B8]) else NO_TAC) THEN
    REWRITE_TAC[CONS_11; GSYM VAL_EQ] THEN
    FIRST_ASSUM(fun th -> if is_eq (concl th) && rand (concl th) = `val
      (h:byte)` then ACCEPT_TAC (SYM th) else NO_TAC)]);;

(* the entries of the two rows of the TLS 1.3 handshakes (types 35, 51) *)
(* at the position of a change_cipher_spec record of the client        *)

let S2N_RT20_TBL35 = prove
 (`!mn. mn < LENGTH (tls13_handshake_gcc13_O2 35)
        ==> (tls13_sm_record_type_gcc13_O2
               (EL mn (tls13_handshake_row_gcc13_O2 35)) = 20 /\
             ~(tls13_sm_writer_gcc13_O2
                 (EL mn (tls13_handshake_row_gcc13_O2 35)) = 83)
             ==> tls13_sm_writer_gcc13_O2
                   (EL mn (tls13_handshake_row_gcc13_O2 35)) = 67 /\
                 mn + 1 < LENGTH (tls13_handshake_gcc13_O2 35) /\
                 ~(tls13_sm_record_type_gcc13_O2
                     (EL (mn + 1) (tls13_handshake_row_gcc13_O2 35)) = 20))`,
  REWRITE_TAC[TLS13_TABLES_CONV_GCC13_O2
                `LENGTH (tls13_handshake_gcc13_O2 35)`] THEN
  CONV_TAC(EXPAND_CASES_CONV THENC TLS13_TABLES_CONV_GCC13_O2));;

let S2N_RT20_TBL51 = prove
 (`!mn. mn < LENGTH (tls13_handshake_gcc13_O2 51)
        ==> (tls13_sm_record_type_gcc13_O2
               (EL mn (tls13_handshake_row_gcc13_O2 51)) = 20 /\
             ~(tls13_sm_writer_gcc13_O2
                 (EL mn (tls13_handshake_row_gcc13_O2 51)) = 83)
             ==> tls13_sm_writer_gcc13_O2
                   (EL mn (tls13_handshake_row_gcc13_O2 51)) = 67 /\
                 mn + 1 < LENGTH (tls13_handshake_gcc13_O2 51) /\
                 ~(tls13_sm_record_type_gcc13_O2
                     (EL (mn + 1) (tls13_handshake_row_gcc13_O2 51)) = 20))`,
  REWRITE_TAC[TLS13_TABLES_CONV_GCC13_O2
                `LENGTH (tls13_handshake_gcc13_O2 51)`] THEN
  CONV_TAC(EXPAND_CASES_CONV THENC TLS13_TABLES_CONV_GCC13_O2));;

let S2N_RT20_TBL = prove
 (`!t mn. (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t)
          ==> (tls13_sm_record_type_gcc13_O2
                 (EL mn (tls13_handshake_row_gcc13_O2 t)) = 20 /\
               ~(tls13_sm_writer_gcc13_O2
                   (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83)
               ==> tls13_sm_writer_gcc13_O2
                     (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
                   mn + 1 < LENGTH (tls13_handshake_gcc13_O2 t) /\
                   ~(tls13_sm_record_type_gcc13_O2
                       (EL (mn + 1) (tls13_handshake_row_gcc13_O2 t)) = 20))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th -> if is_disj (concl th) then
    DISJ_CASES_THEN SUBST_ALL_TAC th else NO_TAC) THENL
   [MATCH_MP_TAC S2N_RT20_TBL35 THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_RT20_TBL51 THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_RT20_LEN_LT30 = prove
 (`!t. (t = 35 \/ t = 51) ==> LENGTH (tls13_handshake_gcc13_O2 t) < 30`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC(LAND_CONV TLS13_TABLES_CONV_GCC13_O2) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the next message number and the relation to the trace *)
let S2N_RT20_NMN = new_definition
 `S2N_RT20_NMN (t:num) (mn:num) : num =
    if tls13_sm_record_type_gcc13_O2
         (EL mn (tls13_handshake_row_gcc13_O2 t)) = 20 /\
       ~(tls13_sm_writer_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83)
    then s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn
    else mn`;;

let S2N_RT20_MN_STEP = prove
 (`!t mn tr.
     (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
     s2n_rel_progress 2 t mn tr /\
     tls13_sm_writer_gcc13_O2
       (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67
     ==> mn <= S2N_RT20_NMN t mn /\
         S2N_RT20_NMN t mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
         s2n_rel_progress 2 t (S2N_RT20_NMN t mn) (APPEND tr [EvCcs T])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`t:num`; `mn:num`; `tr:tls_ev list`] S2N_ENT_CCS_APPEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_RT20_NMN] THEN
  ASM_CASES_TAC `tls13_sm_record_type_gcc13_O2
    (EL mn (tls13_handshake_row_gcc13_O2 t)) = 20` THENL
   [ALL_TAC; ASM_REWRITE_TAC[LE_REFL]] THEN
  SUBGOAL_THEN `~(tls13_sm_writer_gcc13_O2
    (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t:num`; `mn:num`] S2N_RT20_TBL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn =
                mn + 1` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[s2n_advance_message_next_gcc13_O2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `mn <= mn + 1`] THEN
  MP_TAC(SPECL [`t:num`; `mn:num`; `APPEND tr [EvCcs T]`] S2N_ENT_SKIP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(fun a ->
    if concl a = `s2n_rel_progress 2 t mn (APPEND tr [EvCcs T])`
    then ACCEPT_TAC (EQ_MP (SYM th) a) else NO_TAC)));;

(* the value of the message number field at the end of the tail *)
let S2N_RT20_EFV = prove
 (`!(mnw:int32) (htw:int32).
     S2N_RT20_NMN (val htw) (val mnw) < 30
     ==> val (if tls13_sm_record_type_gcc13_O2
                   (EL (val mnw) (tls13_handshake_row_gcc13_O2 (val htw))) = 20
                     /\
                 ~(tls13_sm_writer_gcc13_O2
                   (EL (val mnw) (tls13_handshake_row_gcc13_O2 (val htw))) =
                     83)
              then word (s2n_advance_message_next_gcc13_O2 (word 2) (word 0)
                          (val htw) (val mnw))
              else mnw) = S2N_RT20_NMN (val htw) (val mnw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_RT20_NMN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* a list of zero bytes is empty *)
let S2N_RT20_BL0 = prove
 (`!(x:int64) (s:armstate). read (memory :> bytelist (x,0)) s = []`,
  REWRITE_TAC[bytelist_clauses; READ_COMPONENT_COMPOSE]);;

(* clearing the bit 2 of a flags byte keeps its bits 0 and 1 *)
let S2N_RT20_BIT251 = prove
 (`!x:byte. (bit 0 (word_and x (word 251)) <=> bit 0 x) /\
            (bit 1 (word_and x (word 251)) <=> bit 1 x) /\
            ~bit 2 (word_and x (word 251))`,
  GEN_TAC THEN BITBLAST_TAC);;

(* side 3, the success path: the heap, the callbacks' region *)

let rt20_wo = `[word_sub stackpointer (word(sk + 130832)),sk + 130832;
                 tlsb:int64,36; eloc:int64,4]`;;
let rt20_wl =
  `[word_add (conn:int64) (word 1624),5; word_add conn (word 1656),13;
    word_add conn (word 1696),8; word_add conn (word 1708),1;
    word_add conn (word 1712),40; word_add conn (word 1792),4;
    word_add conn (word 1896),13; word_add conn (word 2032),4;
    hdata:int64,val (hsize:int32); ind:int64,val (ihwm:int32)]`;;

(* the bounds of the pieces in live blocks *)
let rt20_s3_wl_live =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THENL
   (replicate
     (MATCH_MP_TAC S2N_RT20_MEM_EX THEN
      EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_RT20_CONN_SUB THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]]) 8 @
    [MATCH_MP_TAC S2N_RT20_MEM_EX THEN
     EXISTS_TAC `(hdata:int64,val (hsize:int32))` THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[S2N_RT20_CREFL]];
     FIRST_ASSUM ACCEPT_TAC]);;

(* side 3, the success path *)
let rt20_s3_unfold =
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_rio_rdok" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rio_rdok; S2N_RT20_G1_FIELDS] th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_rio_recm" (concl th) &&
       not(is_conj(concl th)) && not(is_imp(concl th)) then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rio_recm; s2n_drv_mem_mid;
                                    S2N_RT20_G1_FIELDS] th)
    else NO_TAC);;

let rt20_s3_prefix2 =
  rt20_s3_unfold THEN rt20_s1_abs THEN rt20_s1_heapparts THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN rt20_s1_stuf2 THEN
  rt20_s1_heap THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `regions:(int64#num)list`]
    S2N_RT20_EXBOUND) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* hb = [] and the fragment is the byte 1 *)
let rt20_q1_hb =
  SUBGOAL_THEN `hb:byte list = []` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `val (hwc:int32) = LENGTH (hb:byte
     list)` then
      FIRST_ASSUM(fun e -> if concl e = `hwc = word 0:int32` then
        ACCEPT_TAC(REWRITE_RULE[LENGTH_EQ_NIL]
                     (SYM (REWRITE_RULE[e; VAL_WORD_0] th)))
        else NO_TAC) else NO_TAC);
    ALL_TAC];;

(* the fragment is the byte 1 *)
let rt20_q1_d =
  SUBGOAL_THEN `d:byte list = [word 1:byte]` ASSUME_TAC THENL
   [FIRST_ASSUM(fun inrec ->
      if concl inrec = `s2n_drv_in_rec conn (APPEND (tls_g_ri g) [TlsRec ty d
        p]) d s` then
      FIRST_ASSUM(fun len ->
        if concl len = `LENGTH (d:byte list) = 1` then
        FIRST_ASSUM(fun rc0 ->
          if concl rc0 = `read (memory :> bytes32 (word_add conn (word 1736)))
            s = word 0` then
            (let th = MATCH_MP S2N_RT20_D1 (CONJ inrec (CONJ len rc0)) in
             W(fun (asl,_) ->
               let th' = REWRITE_RULE (rt20_ghost_eqs asl) th in
               FIRST_ASSUM(fun u1 ->
                 if concl u1 = `u = word 1:byte` then
                   ACCEPT_TAC(REWRITE_RULE[u1] th')
                 else NO_TAC)))
          else NO_TAC) else NO_TAC) else NO_TAC);
    ALL_TAC];;

(* the record is the change_cipher_spec record [1]: the wire accepts it *)
let rt20_q2_subst =
  FIRST_X_ASSUM(fun th -> if concl th = `ty = word 20:byte` then SUBST_ALL_TAC
    th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `d = [word 1:byte]` then SUBST_ALL_TAC
    th else NO_TAC);;

let rt20_q2_acc =
  SUBGOAL_THEN `s2n_rio_acc g (word 20:byte) [word 1:byte]` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_rio_acc]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp (concl th) && has_const_named "s2n_rio_acc" (concl th) then
      FIRST_ASSUM(fun a ->
        if concl a = `s2n_rio_acc g (word 20:byte) [word 1:byte]` then
          STRIP_ASSUME_TAC(MP th a)
        else NO_TAC)
    else NO_TAC);;

(* the position at s: the fields of the invariant in ghost form *)
let S2N_RT20_VAL2 = prove(`val (word 2:int32) = 2`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let rt20_ghost_eqs2 (asl:(string*thm)list) =
  rt20_ghost_eqs asl @
  [snd(find (fun (_,th) -> concl th = `read (memory :> bytes32 (word_add conn
    (word 2060))) s = word 2:int32`) asl)] @
  [S2N_RT20_VAL2];;

let rt20_q3_fields =
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_srv_fields_in conn (tls_g_tr g) s` then
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[S2N_RT20_FIELDS_SPLIT] th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_rt20_mnp conn (tls_g_tr g) s` then
      W(fun (asl,_) ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE
          (rt20_ghost_eqs2 asl @ [s2n_rt20_mnp; LET_DEF; LET_END_DEF]) th)))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_rt20_fnm conn (tls_g_tr g) s` then
      W(fun (asl,_) ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE
          (rt20_ghost_eqs2 asl @ [s2n_rt20_fnm; LET_DEF; LET_END_DEF]) th)))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_srv_pos_ok conn s` then
      W(fun (asl,_) ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE
          (rt20_ghost_eqs2 asl @ [s2n_srv_pos_ok; LET_DEF; LET_END_DEF]) th)))
    else NO_TAC);;

(* the entry at the position is the client's: the record may come next *)
let rt20_q4_next =
  FIRST_ASSUM(fun th ->
    if concl th = `tls_srv_reads P cfg (g:tls_ghost)` then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[tls_srv_reads] th))
    else NO_TAC) THEN
  SUBGOAL_THEN `tls13_sm_writer_gcc13_O2
    (EL (val (mnw:int32)) (tls13_handshake_row_gcc13_O2 (val (htw:int32)))) =
      67`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `val (htw:int32)`; `val (mnw:int32)`] S2N_RT20_WRITER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_srv_next_event (tls_g_tr (g:tls_ghost))
    RecvChangeCipherSpec`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `val (htw:int32)`; `val (mnw:int32)`] S2N_ENT_CCS_RECV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the abstract facts about the ghost state after the record *)
let rt20_q5_abs =
  SUBGOAL_THEN `tls_g_hb (g:tls_ghost) = []` ASSUME_TAC THENL
   [FIRST_ASSUM(fun a ->
      if concl a = `hb = tls_g_hb (g:tls_ghost)` then
        FIRST_ASSUM(fun b ->
          if concl b = `hb:byte list = []` then ACCEPT_TAC(TRANS (SYM a) b)
          else NO_TAC)
      else NO_TAC);
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `p:bool`;
                `k:num`] S2N_RT20_ABS_QS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* side 3, the success path: K at the state after the tail *)

let rt20_inst_by_name (th:thm) (overrides:(string*term) list) : thm =
  let vs = fst(strip_forall(concl th)) in
  SPECL (map (fun v -> try assoc (fst(dest_var v)) overrides with _ -> v) vs)
    th;;

let rt20_g1 = `s2n_rio_g1 (g:tls_ghost) (word 20:byte) [word 1:byte] p k`;;

(* K at the state with the record read *)
let rt20_q6_k1 =
  FIRST_ASSUM(fun recm ->
    if has_const_named "s2n_rio_recm" (concl recm) &&
       not(is_conj(concl recm)) && not(is_imp(concl recm)) then
      FIRST_ASSUM(fun recc ->
        if has_const_named "s2n_rio_recc" (concl recc) &&
           not(is_conj(concl recc)) && not(is_imp(concl recc)) then
          ASSUME_TAC(MATCH_MP S2N_RT20_K_OF_REC (CONJ recm recc))
        else NO_TAC)
    else NO_TAC);;

(* the facts about s' that are values: the postcondition of the mini theorem *)
let rt20_sprime_eqs (asl:(string*thm)list) =
  map snd (filter (fun (_,th) ->
    let c = concl th in
    is_eq c &&
    (match lhand c with
       Comb(Comb(Const("read",_),_),Var("s'",_)) -> true | _ -> false)) asl);;


(* the bits of the flags bytes at s' are those at s *)
let rt20_q7_bits =
  SUBGOAL_THEN `s2n_rt20_bits conn s s'` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_rt20_bits; s2n_mp_bits] THEN
    W(fun (asl,_) ->
      REWRITE_TAC(rt20_sprime_eqs asl @ rt20_ghost_eqs asl @
                  [S2N_RT20_BIT251])) THEN
    REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the blindness lemma at the record state (its antecedent has the buffers, *)
(* shape and blobs facts of the invariant: the parts of the record part)    *)
let rt20_recm_part (sel:thm->thm) : tactic =
  FIRST_ASSUM(fun recm ->
    if has_const_named "s2n_rio_recm" (concl recm) &&
       not(is_conj(concl recm)) && not(is_imp(concl recm)) then
      ACCEPT_TAC (sel (MATCH_MP S2N_RIO_RECM_PARTS recm))
    else NO_TAC);;

let rt20_q8_blind =
  MP_TAC(rt20_inst_by_name S2N_RT20_KBLIND [("h", `h':H`); ("gk", rt20_g1)])
    THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_conj (concl th) && has_const_named "s2n_srv_env_hyp" (concl th)
        then ACCEPT_TAC (CONJUNCT1 th) else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC;
      W(fun (asl,_) -> REWRITE_TAC(rt20_ghost_eqs asl) THEN FIRST_ASSUM
        ACCEPT_TAC);
      rt20_recm_part CONJUNCT1;
      rt20_recm_part (CONJUNCT1 o CONJUNCT2);
      rt20_recm_part (CONJUNCT1 o CONJUNCT2 o CONJUNCT2);
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(fun th -> W(fun (asl,_) ->
      ASSUME_TAC(REWRITE_RULE (s2n_hsl_blind :: rt20_ghost_eqs asl) th)))];;

(* K without the message number at the state s' *)
let rt20_wl_term =
  `s2n_rt20_wl conn stackpointer sk tlsb eloc hdata hsize ind ihwm`;;
let rt20_q9_k2 =
  FIRST_ASSUM(fun bl ->
    if is_forall (concl bl) && has_const_named "s2n_rt20_K" (concl bl) then
      MP_TAC(SPEC `s':armstate` bl)
    else NO_TAC) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [rt20_wl_term; `a:int64`; `s:armstate`; `s':armstate`]
             (CONJUNCT2(CONJUNCT2 S2N_RT20_KEEP3))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th ->
          if is_frame_between `s:armstate` `s':armstate` th &&
             has_const_named "s2n_rt20_wl" (concl th)
          then ACCEPT_TAC th else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    DISCH_THEN(fun th ->
      FIRST_ASSUM(fun b ->
        if concl b = `s2n_rt20_bits conn s s'` then ASSUME_TAC(MP th b)
        else NO_TAC))];;

(* K without the message number for the ghost state of the tail *)
let rt20_q10_k3 =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if has_const_named "s2n_rt20_K" c && not(is_forall c) && not(is_imp c) &&
       has_const_named "s2n_rio_g1" c then
      ASSUME_TAC(REWRITE_RULE[GSYM s2n_rt20_gq]
        (MATCH_MP S2N_RT20_K_GHOST (REWRITE_RULE[s2n_rio_g1] th)))
    else NO_TAC);;

(* side 3, the success path: the fields of the connection that are kept *)

(* the pieces outside the connection are apart from the connection block *)
let rt20_q11_nov =
  MAP_EVERY (fun x ->
    SUBGOAL_THEN (parse_term ("nonoverlapping (" ^ x ^ ") (conn:int64,4280)"))
      ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; rt20_s1_apart];
      ALL_TAC])
    ["word_sub stackpointer (word (sk + 130832)),sk + 130832";
     "tlsb:int64,36"; "eloc:int64,4";
     "hdata:int64,val (hsize:int32)"; "ind:int64,val (ihwm:int32)"];;

(* the field of width n bytes at conn + k is not written *)
let rt20_agree_tac (k:int) (n:int) : tactic =
  let wd = match n with 8 -> "bytes64" | 4 -> "bytes32" | _ -> "bytes8" in
  let kth = match n with
      8 -> CONJUNCT1 S2N_RT20_KEEP3
    | 4 -> CONJUNCT1(CONJUNCT2 S2N_RT20_KEEP3)
    | _ -> CONJUNCT2(CONJUNCT2 S2N_RT20_KEEP3) in
  let a = parse_term (Printf.sprintf "word_add conn (word %d):int64" k) in
  let goal = parse_term (Printf.sprintf
    "read (memory :> %s (word_add conn (word %d))) s' = read (memory :> %s \
      (word_add conn (word %d))) s" wd k wd k) in
  SUBGOAL_THEN goal ASSUME_TAC THENL
   [MP_TAC(SPECL [rt20_wl_term; a; `s:armstate`; `s':armstate`] kth) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[s2n_rt20_wl; ALL] THEN REPEAT CONJ_TAC THEN
        FIRST [(ONCE_REWRITE_TAC[S2N_RT20_NOV_SYM] THEN
                MATCH_MP_TAC S2N_RT20_NOV_CONN THEN
                REPEAT CONJ_TAC THENL
                 [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
                  CONV_TAC NUM_REDUCE_CONV]);
               (MATCH_MP_TAC S2N_RT20_NOV_OFFS THEN CONV_TAC NUM_REDUCE_CONV)];
        FIRST_ASSUM(fun th ->
          if is_frame_between `s:armstate` `s':armstate` th &&
             has_const_named "s2n_rt20_wl" (concl th)
          then ACCEPT_TAC th else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the position at s': message number advanced over the record *)
let rt20_q12_mnp =
  rt20_agree_tac 2060 4 THEN rt20_agree_tac 2028 4 THEN
  MP_TAC(SPECL [`val (htw:int32)`; `val (mnw:int32)`;
                `tls_g_tr (g:tls_ghost)`] S2N_RT20_MN_STEP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  SUBGOAL_THEN `S2N_RT20_NMN (val (htw:int32)) (val (mnw:int32)) < 30`
    ASSUME_TAC THENL
   [MP_TAC(SPEC `val (htw:int32)` S2N_RT20_LEN_LT30) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_rt20_mnp conn (tls_g_tr (s2n_rt20_gq g p k)) s'` ASSUME_TAC
    THENL
   [REWRITE_TAC[s2n_rt20_mnp; LET_DEF; LET_END_DEF; S2N_RT20_GQ_FIELDS] THEN
    MP_TAC(SPECL [`mnw:int32`; `htw:int32`] S2N_RT20_EFV) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun efv -> W(fun (asl,_) ->
      REWRITE_TAC(efv :: rt20_sprime_eqs asl @ rt20_ghost_eqs2 asl))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* K at the state after the tail, for the ghost state of the tail *)
let rt20_q13_k =
  FIRST_ASSUM(fun k3 ->
    let c = concl k3 in
    if has_const_named "s2n_rt20_K" c && not(is_forall c) && not(is_imp c) &&
       has_const_named "s2n_rt20_gq" c then
      FIRST_ASSUM(fun mn ->
        if has_const_named "s2n_rt20_mnp" (concl mn) &&
           has_const_named "s2n_rt20_gq" (concl mn) then
          ASSUME_TAC(MATCH_MP (snd(EQ_IMP_RULE(SPEC_ALL S2N_RT20_K_SPLIT)))
                              (CONJ k3 mn))
        else NO_TAC)
    else NO_TAC);;

(* the shape of the postcondition *)
let rt20_q14_shape =
  DISJ1_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `s2n_rt20_gq g p k` THEN REWRITE_TAC[s2n_drv_rd_post] THEN
  EXISTS_TAC `h':H` THEN REPEAT CONJ_TAC;;

(* side 3, the success path: the heap and the callbacks' region *)
let rt20_q15_heap =
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h':H`;
                 rt20_wo; rt20_wl; `s:armstate`; `s':armstate`]
          S2N_RT20_KEEP2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      rt20_s3_wl_live;
      REWRITE_TAC[APPEND] THEN
      FIRST_ASSUM(fun th ->
        if is_frame_between `s:armstate` `s':armstate` th &&
           has_const_named "s2n_rt20_wl" (concl th)
        then ACCEPT_TAC (REWRITE_RULE[s2n_rt20_wl] th) else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

(* the callbacks' region: the bytes of the region are those of s *)
let rt20_q16_io =
  rt20_s3_io THEN
  FIRST_ASSUM(fun io ->
    if concl io = `read (memory :> bytes (io,iol)) s' = read (memory :> bytes
      (io,iol)) s` then
      REWRITE_TAC[S2N_RT20_GQ_FIELDS; io] THEN FIRST_ASSUM ACCEPT_TAC
    else NO_TAC);;

let rt20_q17_abs_goals =
  FIRST_ASSUM(fun th -> ACCEPT_TAC (REWRITE_RULE[S2N_RT20_GQ_FIELDS] th))
    ORELSE
  FIRST_ASSUM ACCEPT_TAC;;

(* the head invariant in its parts *)
let rt20_q19_split =
  REWRITE_TAC[S2N_MP_HEAD_SPLIT; S2N_RT20_GQ_FIELDS] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_g_S (s2n_rt20_gq g p k) = tls_g_wire P (s2n_rt20_gq g
        p k)`
      then ACCEPT_TAC (REWRITE_RULE[S2N_RT20_GQ_FIELDS] th) else NO_TAC);
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC];;

(* side 3, the success path: the unchanged fields of the stuffers *)
let rt20_unchanged_fields =
  [1632,8; 1640,4; 1644,4;
   1672,8; 1680,4; 1684,4; 1688,1; 1704,4;
   1752,8; 1760,4; 1764,4; 1768,1; 1776,4; 1780,4; 1784,4; 1788,1;
   1816,8; 1824,4; 1828,4; 1832,1; 1840,4; 1844,4; 1848,4; 1852,1;
   1872,8; 1880,4; 1884,4; 1888,1;
   2060,4; 2028,4];;
let rt20_q18_agree =
  MAP_EVERY (fun (k,n) -> rt20_agree_tac k n) rt20_unchanged_fields;;

(* side 3, the success path: the stuffers at the state after the tail *)

let rt20_defs_unf = [LET_DEF; LET_END_DEF; WORD_ADD_0; S2N_RT20_ADDW];;

(* the unfolded form of a fact at s, in ghost form, as assumptions *)
let rt20_asm_unfold (c:term) (defs:thm list) : tactic =
  FIRST_ASSUM(fun th ->
    if concl th = c then
      W(fun (asl,_) ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE (rt20_ghost_eqs asl)
          (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
            (REWRITE_RULE (defs @ rt20_defs_unf) th)))))
    else NO_TAC);;

(* the goal at s' unfolded, with the values of the fields *)
let rt20_goal_unfold (defs:thm list) : tactic =
  REWRITE_TAC (defs @ rt20_defs_unf) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  W(fun (asl,_) ->
    REWRITE_TAC(rt20_sprime_eqs asl @ rt20_ghost_eqs asl @
                [S2N_RT20_BIT251; VAL_WORD_0; LE_REFL; LE_0]));;

let rt20_q21_bufs =
  rt20_asm_unfold `s2n_int_bufs conn (live:H->(int64#num)list) (h':H) s`
    [s2n_int_bufs; s2n_int_stuffer; ALL] THEN
  rt20_goal_unfold [s2n_int_bufs; s2n_int_stuffer; ALL] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let rt20_q22_shape =
  rt20_asm_unfold `s2n_int_shape conn s` [s2n_int_shape; ALL] THEN
  rt20_goal_unfold [s2n_int_shape; ALL] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let rt20_q23_blobs =
  rt20_asm_unfold `s2n_int_blobs conn (live:H->(int64#num)list) (h':H) s`
    [s2n_int_blobs; ALL] THEN
  rt20_goal_unfold [s2n_int_blobs; ALL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];;

(* side 3: the remaining parts of the head invariant at the state after the *)
(* tail                                                                     *)

let rt20_q20_pending =
  REWRITE_TAC[s2n_srv_pending_in; LET_DEF; LET_END_DEF; WORD_ADD_0;
              S2N_RT20_ADDW] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  W(fun (asl,_) -> REWRITE_TAC(rt20_sprime_eqs asl)) THEN
  REWRITE_TAC[VAL_WORD_0; SUB_REFL; S2N_RT20_BL0; APPEND; COND_ID];;

let rt20_q20_inrel =
  REWRITE_TAC[s2n_srv_in_rel; LET_DEF; LET_END_DEF; WORD_ADD_0;
              S2N_RT20_ADDW] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  W(fun (asl,_) -> REWRITE_TAC(rt20_sprime_eqs asl)) THEN
  REWRITE_TAC[VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV;;

let rt20_q20_posok =
  REWRITE_TAC[s2n_srv_pos_ok; LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`mnw:int32`; `htw:int32`] S2N_RT20_EFV) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun efv -> W(fun (asl,_) ->
    REWRITE_TAC(efv :: rt20_sprime_eqs asl @ rt20_ghost_eqs2 asl))) THEN
  MP_TAC(ASSUME `val (mnw:int32) <= S2N_RT20_NMN (val (htw:int32)) (val mnw)`)
    THEN
  MP_TAC(ASSUME `1 <= val (mnw:int32)`) THEN ARITH_TAC;;

let rt20_q20_instatus =
  REWRITE_TAC[s2n_srv_in_status] THEN FIRST_ASSUM ACCEPT_TAC;;

let rt20_q20_io =
  REWRITE_TAC[s2n_srv_io_state; s2n_srv_hs_in; S2N_RT20_HB_GQ;
              S2N_RT20_GQ_FIELDS] THEN
  REWRITE_TAC(rt20_defs_unf) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  FIRST_ASSUM(fun th -> if concl th = `tls_g_hb (g:tls_ghost) = []` then
    REWRITE_TAC[th] else NO_TAC) THEN
  W(fun (asl,_) -> REWRITE_TAC(rt20_sprime_eqs asl @ rt20_ghost_eqs asl)) THEN
  REWRITE_TAC[VAL_WORD_0; SUB_REFL; S2N_RT20_BL0] THEN
  X_GEN_TAC `m:byte list` THEN DISCH_THEN(fun th -> MP_TAC (SYM th)) THEN
  REWRITE_TAC[NOT_CONS_NIL];;

(* the success path *)
let S2N_RT20_QS_TAC =
  rt20_s3_prefix2 THEN rt20_q1_hb THEN rt20_q1_d THEN rt20_q2_subst THEN
  rt20_q2_acc THEN rt20_q3_fields THEN rt20_q4_next THEN rt20_q5_abs THEN
  rt20_q6_k1 THEN rt20_frame_map_thm THEN rt20_q7_bits THEN
  rt20_q8_blind THEN rt20_q9_k2 THEN rt20_q10_k3 THEN rt20_q11_nov THEN
  rt20_q12_mnp THEN rt20_q13_k THEN rt20_q14_shape THENL
   [rt20_q15_heap;
    FIRST_ASSUM ACCEPT_TAC;
    rt20_q16_io;
    rt20_q16_io;
    DISJ1_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    rt20_q18_agree THEN rt20_q19_split THENL
     [rt20_q20_pending; rt20_q20_inrel; rt20_q20_posok; rt20_q20_instatus;
      rt20_q21_bufs; rt20_q22_shape; rt20_q23_blobs; rt20_q20_io]];;

(* the failure path *)
let S2N_RT20_QF_TAC = rt20_s3_prefix THEN rt20_s3_io THEN rt20_s3_qf;;

let S2N_RT20_SIDE3_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN BETA_TAC THEN
  STRIP_TAC THENL [S2N_RT20_QF_TAC; S2N_RT20_QS_TAC];;


(* ------------------------------------------------------------------------- *)
(* The proof of the piece: the cases (the exit class holds after the read:   *)
(* the escape; the state machine is not TLS 1.3; the fragment has not one    *)
(* byte; one byte) and the mini theorem with its three sides.                *)
(* ------------------------------------------------------------------------- *)

(* THE MAIN TACTIC of S2N_RIO_T20 *)

let S2N_RT20_ENV1_TAC =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_srv_env_hyp" (concl th) &&
       not(is_conj (concl th)) then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

(* the exit class holds after the read: the escape *)
let S2N_RT20_E_TAC =
  MATCH_MP_TAC ENSURES_ALREADY THEN CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[s2n_drv_escape] THEN
    EXISTS_TAC `s2n_rio_g1 g ty d p k` THEN
    FIRST_X_ASSUM(fun th -> if has_const_named "s2n_rio_rdok" (concl th) then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rio_rdok; s2n_rio_recm] th) else
      NO_TAC) THEN
    FIRST_X_ASSUM(fun th -> if has_const_named "tls_srv_reads" (concl th) then
      STRIP_ASSUME_TAC(REWRITE_RULE[tls_srv_reads] th) else NO_TAC) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RT20_ESCAPE_STEP THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[S2N_RT20_G1_FIELDS]];
    CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN ALLOC_SUBSUMED_ID_TAC];;

(* the ghosts of the case sm = 2 *)
let S2N_RT20_G7_TAC =
  FIRST_X_ASSUM(fun th -> if concl th = `~ ~(smw = word 2:int32)` then
    SUBST_ALL_TAC(REWRITE_RULE[] th) else NO_TAC) THEN
  GHOST_INTRO_TAC `cfl:byte` `read (memory :> bytes8 conn)` THEN
  GHOST_INTRO_TAC `cfg0:int64` `read (memory :> bytes64 (word_add conn (word
    s2n_connection__config)))` THEN
  GHOST_INTRO_TAC `ffl:byte` `read (memory :> bytes8 cfg0)` THEN
  GHOST_INTRO_TAC `rc:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__in__read_cursor)))` THEN
  GHOST_INTRO_TAC `wc:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__in__write_cursor)))`;;

(* the ghosts of the case LENGTH d = 1 *)
let S2N_RT20_G30_TAC =
  FIRST_X_ASSUM(fun th -> if concl th = `~ ~(LENGTH (d:byte list) = 1)` then
    ASSUME_TAC(REWRITE_RULE[] th) else NO_TAC) THEN
  GHOST_INTRO_TAC `ind:int64` `read (memory :> bytes64 (word_add conn (word
    s2n_connection__in__blob__data)))` THEN
  GHOST_INTRO_TAC `ihwm:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__in__high_water_mark)))` THEN
  GHOST_INTRO_TAC `hdata:int64` `read (memory :> bytes64 (word_add conn (word
    s2n_connection__handshake__io__blob__data)))` THEN
  GHOST_INTRO_TAC `hsize:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__handshake__io__blob__size)))` THEN
  GHOST_INTRO_TAC `hrc:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__handshake__io__read_cursor)))` THEN
  GHOST_INTRO_TAC `hwc:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__handshake__io__write_cursor)))` THEN
  GHOST_INTRO_TAC `hhwm:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__handshake__io__high_water_mark)))` THEN
  GHOST_INTRO_TAC `hfl:byte` `read (memory :> bytes8 (word_add conn (word
    s2n_connection__handshake__io__alloced)))` THEN
  GHOST_INTRO_TAC `z:byte` `read (memory :> bytes8 (hdata:int64))` THEN
  GHOST_INTRO_TAC `u:byte` `read (memory :> bytes8 (ind:int64))` THEN
  GHOST_INTRO_TAC `e0:int64` `read (memory :> bytes64 (word(pc + 1140504)))`
    THEN
  GHOST_INTRO_TAC `e2:int64` `read (memory :> bytes64 (word(pc + 1140520)))`
    THEN
  GHOST_INTRO_TAC `hfl2:byte` `read (memory :> bytes8 (word_add conn (word
    s2n_connection__header_in__alloced)))` THEN
  GHOST_INTRO_TAC `ifl:byte` `read (memory :> bytes8 (word_add conn (word
    s2n_connection__in__alloced)))` THEN
  GHOST_INTRO_TAC `brc:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__buffer_in__read_cursor)))` THEN
  GHOST_INTRO_TAC `bfl:byte` `read (memory :> bytes8 (word_add conn (word
    s2n_connection__buffer_in__alloced)))` THEN
  GHOST_INTRO_TAC `mnw:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__handshake__message_number)))` THEN
  GHOST_INTRO_TAC `htw:int32` `read (memory :> bytes32 (word_add conn (word
    s2n_connection__handshake__handshake_type)))` THEN
  GHOST_INTRO_TAC `flw:int32` `read (memory :> bytes32 conn)`;;

let S2N_RT20_MAIN_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MAP_EVERY ASSUME_TAC (CONJUNCTS th))
    THEN
  S2N_RT20_ENV1_TAC THEN
  ASM_CASES_TAC `tls_srv_exit (P:tls_prims) cfg (tls_g_R (s2n_rio_g1 g ty d p
    k)) (tls_g_S g)` THENL
   [S2N_RT20_E_TAC;
    GHOST_INTRO_TAC `smw:int32` `read (memory :> bytes32 (word_add conn (word
      s2n_connection__handshake__state_machine)))` THEN
    ASM_CASES_TAC `~(smw = word 2:int32)` THENL
     [S2N_RT20_C1_TAC;
      S2N_RT20_G7_TAC THEN
      ASM_CASES_TAC `~(LENGTH (d:byte list) = 1)` THENL
       [S2N_RT20_C2_TAC;
        S2N_RT20_G30_TAC THEN
        S2N_RT20_SUB3_TAC rt20_p36 rt20_q36 rt20_frame37 THEN CONJ_TAC THENL
         [S2N_RT20_C34_MINI_TAC;
          CONJ_TAC THENL
           [S2N_RT20_SIDE1_TAC;
            CONJ_TAC THENL [S2N_RT20_SIDE2_TAC; S2N_RT20_SIDE3_TAC]]]]]];;

let S2N_RIO_T20 = prove(S2N_RIO_T20_STMT, S2N_RT20_MAIN_TAC);;
