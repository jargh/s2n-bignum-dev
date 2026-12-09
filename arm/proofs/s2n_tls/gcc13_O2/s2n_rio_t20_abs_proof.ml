(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* PROOFS OF THE TWO LEMMAS OF THE ABSTRACT SIDE OF THE PIECE T20 of         *)
(* s2n_handshake_read_io (s2n_rio_t20_spec.ml assumes them): no hypothesis.  *)
(* Both are facts of the abstract machine of RFC 8446                        *)
(* (common/tls13_server*.ml) and of the tables of the state machine of the   *)
(* image; no code is run.                                                    *)
(* ========================================================================= *)

needs "common/tls13_server_machine.ml";;
needs "common/tls13_server_iter.ml";;
needs "common/tls13_server_sanity.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_abs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t20_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib2.ml";;

(* ------------------------------------------------------------------------- *)
(* The records read, the offsets of the change_cipher_spec records and the   *)
(* events of a trace: the lemmas that cut a view of the bytes read after the *)
(* last handshake record.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20A_IN_HS_APPEND = prove
 (`!a b. tls_in_hs (APPEND a b) = APPEND (tls_in_hs a) (tls_in_hs b)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_in_hs] THEN
  X_GEN_TAC `b:tls_rec list` THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_in_hs] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[APPEND_ASSOC]);;

let S2N_RT20A_NON22_IN_HS = prove
 (`!ri. ALL (\r. ~(?d p. r = TlsRec (word 22) d p)) ri
        ==> tls_in_hs ri = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; tls_in_hs] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_in_hs] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o MATCH_MP (ASSUME
    `ALL (\r. ~(?d p. r = TlsRec (word 22) d p)) t
     ==> tls_in_hs t = []`))) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(?d p. TlsRec a0 a1 a2 = TlsRec (word 22) d p)` THEN
  ASM_REWRITE_TAC[injectivity "tls_rec"] THEN MESON_TAC[]);;

let S2N_RT20A_DEC = prove
 (`!ri. EX (\r. ?d p. r = TlsRec (word 22) d p) ri
        ==> ?ri' d p ri2.
              ri = APPEND (APPEND ri' [TlsRec (word 22) d p]) ri2 /\
              ALL (\r. ~(?d p. r = TlsRec (word 22) d p)) ri2`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[EX]; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `EX (\r. ?d p. r = TlsRec (word 22) d p) t` THENL
   [FIRST_X_ASSUM(fun ih -> MP_TAC(MP ih (ASSUME
      `EX (\r. ?d p. r = TlsRec (word 22) d p) t`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN
      `d:byte list` (X_CHOOSE_THEN `p:bool` (X_CHOOSE_THEN
      `ri2:tls_rec list` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h:tls_rec) ri'`; `d:byte list`; `p:bool`;
                          `ri2:tls_rec list`] THEN
    ASM_REWRITE_TAC[APPEND];
    UNDISCH_TAC `EX (\r. ?d p. r = TlsRec (word 22) d p) (CONS h t)` THEN
    REWRITE_TAC[EX] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:byte list` (X_CHOOSE_THEN `p:bool`
      SUBST_ALL_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`[]:tls_rec list`; `d:byte list`; `p:bool`;
                          `t:tls_rec list`] THEN
    REWRITE_TAC[APPEND] THEN
    UNDISCH_TAC `~EX (\r. ?d p. r = TlsRec (word 22) d p) t` THEN
    REWRITE_TAC[NOT_EX]]);;

let S2N_RT20A_EX22 = prove
 (`!ri. ~(tls_in_hs ri = [])
        ==> EX (\r. ?d p. r = TlsRec (word 22) d p) ri`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `EX (\r. ?d p. r = TlsRec (word 22) d p) ri` THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EX]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_RT20A_NON22_IN_HS) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_RT20A_WIRE_SPLIT = prove
 (`!a b P c ss ms sn R0.
     tls_wire_in P c ss ms sn (APPEND a b) R0
     ==> ?Ra Rb. R0 = APPEND Ra Rb /\ tls_wire_in P c ss ms sn a Ra`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`[]:byte list`; `R0:byte list`] THEN
    REWRITE_TAC[APPEND; tls_wire_in];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[APPEND; tls_wire_in] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `R':byte list`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "CD"))))) THEN
  ASM_CASES_TAC `a2:bool` THENL
   [USE_THEN "CD" (fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `a2:bool`; COND_CLAUSES] th)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:tls_rec list`; `P:tls_prims`;
      `c:int16`; `ss:byte list`; `ms:(byte list)list`; `sn + 1`;
      `R':byte list`] o check (fun th -> is_forall(concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Ra:byte list` (X_CHOOSE_THEN `Rb:byte list`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`APPEND (r:byte list) Ra`; `Rb:byte list`] THEN
    ASM_REWRITE_TAC[APPEND_ASSOC] THEN
    MAP_EVERY EXISTS_TAC [`r:byte list`; `Ra:byte list`] THEN
    ASM_REWRITE_TAC[COND_CLAUSES];
    USE_THEN "CD" (fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `~a2`; COND_CLAUSES] th)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:tls_rec list`; `P:tls_prims`;
      `c:int16`; `ss:byte list`; `ms:(byte list)list`; `sn:num`;
      `R':byte list`] o check (fun th -> is_forall(concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Ra:byte list` (X_CHOOSE_THEN `Rb:byte list`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`APPEND (r:byte list) Ra`; `Rb:byte list`] THEN
    ASM_REWRITE_TAC[APPEND_ASSOC] THEN
    MAP_EVERY EXISTS_TAC [`r:byte list`; `Ra:byte list`] THEN
    ASM_REWRITE_TAC[COND_CLAUSES] THEN
    EXISTS_TAC `v:int16` THEN REFL_TAC]);;

let S2N_RT20A_EPOCHS_PREFIX = prove
 (`!a b sh. tls_ri_epochs sh (APPEND a b) ==> tls_ri_epochs sh a`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ri_epochs] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_ri_epochs] THEN ASM_MESON_TAC[]);;

let S2N_RT20A_CCS_OFF_APPEND = prove
 (`!a b n. tls_in_ccs_off n (APPEND a b) =
           APPEND (tls_in_ccs_off n a)
                  (tls_in_ccs_off (n + LENGTH (tls_in_hs a)) b)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_in_ccs_off; tls_in_hs; LENGTH; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_in_ccs_off; tls_in_hs] THEN
  ASM_CASES_TAC `a0 = word 22:byte` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; ADD_ASSOC];
    ASM_CASES_TAC `a0 = word 20:byte` THEN ASM_REWRITE_TAC[APPEND]]);;

let S2N_RT20A_CCS_OFF_NON22 = prove
 (`!b m. ALL (\r. ~(?d p. r = TlsRec (word 22) d p)) b
         ==> !x. MEM x (tls_in_ccs_off m b) ==> x = m`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; tls_in_ccs_off; MEM] THEN
  X_GEN_TAC `m:num` THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_in_ccs_off] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `~(a0 = word 22:byte)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(?d p. TlsRec (word 22) a1 a2 = TlsRec (word 22) d p)` THEN
    REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o
                check (fun th -> is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]);;

let S2N_RT20A_EV_CCS_BOUND = prove
 (`!tr n x. MEM x (tls_ev_ccs_off n tr)
            ==> x <= n + LENGTH (ITLIST APPEND (tls_ev_recv_msgs tr) [])`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[tls_ev_ccs_off; tls_ev_recv_msgs; MEM; ITLIST; LENGTH;
              ADD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:num`] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_ev_ccs_off; tls_ev_recv_msgs] THENL
   [COND_CASES_TAC THENL
     [REWRITE_TAC[ITLIST; LENGTH_APPEND] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n + LENGTH (a1:byte list)`; `x:num`]) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:num`]) THEN
      ASM_REWRITE_TAC[]];
    COND_CASES_TAC THENL
     [REWRITE_TAC[MEM] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:num`]) THEN
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:num`]) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The class X10 from the tail of a view: if the incomplete tail of the      *)
(* handshake bytes of a view has a first message longer than the capacity of *)
(* handshake.io the bytes read are in the exit.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20A_HB_CAP = prove
 (`!P cfg ss tr ri ro R rest S st.
     tls_srv_view P cfg ss tr ri ro R rest S [] st F /\
     tls_srv_waits st /\ S = tls_srv_wire P tr ss ro /\
     ~tls_srv_exit P cfg R S
     ==> LENGTH (tls_hb tr ri) < tls_hio_cap`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let [vw; wt; seq; nex] = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [wt; seq; nex] THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[tls_srv_view] vw)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; APPEND_NIL]) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `ri:tls_rec list`; `hb:byte list`]
               TLS_HB_OF_SPLIT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `4 <= LENGTH (hb:byte list)` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_hio_cap <= LENGTH (hb:byte list)` THEN
    REWRITE_TAC[tls_hio_cap] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tls_hio_cap < 4 + tls_num [EL 1 (hb:byte list); EL 2 hb;
                                             EL 3 hb]` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_hs_incomplete (hb:byte list)` THEN
    REWRITE_TAC[tls_hs_incomplete] THEN
    UNDISCH_TAC `tls_hio_cap <= LENGTH (hb:byte list)` THEN
    UNDISCH_TAC `4 <= LENGTH (hb:byte list)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(tls_in_hs (ri:tls_rec list) = [])` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[APPEND_EQ_NIL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `4 <= LENGTH ([]:byte list)` THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `ri:tls_rec list` S2N_RT20A_EX22) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_RT20A_DEC) THEN
  DISCH_THEN(X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `p:bool` (X_CHOOSE_THEN `ri2:tls_rec list`
      STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(fun th -> if lhs(concl th) = `ri:tls_rec list`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "tls_wire_in" (concl th) then
      MP_TAC(MATCH_MP S2N_RT20A_WIRE_SPLIT th) else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `R01:byte list` (X_CHOOSE_THEN `R02:byte list`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th -> if has_const_named "tls_ri_epochs" (concl th) then
      MP_TAC(MATCH_MP S2N_RT20A_EPOCHS_PREFIX th) else NO_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`APPEND ri' [TlsRec (word 22) d p]`; `ri2:tls_rec list`]
    S2N_RT20A_IN_HS_APPEND) THEN
  MP_TAC(MATCH_MP S2N_RT20A_NON22_IN_HS
    (ASSUME `ALL (\r. ~(?d p. r = TlsRec (word 22) d p)) ri2`)) THEN
  DISCH_THEN(fun n -> REWRITE_TAC[n; APPEND_NIL]) THEN DISCH_TAC THEN
  SUBGOAL_THEN `tls_in_hs (APPEND ri' [TlsRec (word 22) d p]) =
                APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) []) hb`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        has_const_named "tls_in_hs" (lhs(concl th)) &&
        rand(concl th) = `APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) []) hb`
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`APPEND ri' [TlsRec (word 22) d p]`; `ri2:tls_rec list`; `0`]
    S2N_RT20A_CCS_OFF_APPEND) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_in_ccs_off (0 + LENGTH (tls_in_hs
                  (APPEND ri' [TlsRec (word 22) d p]))) ri2 = ([]:num list)`
    ASSUME_TAC THENL
   [MP_TAC(ISPEC `tls_in_ccs_off (0 + LENGTH (tls_in_hs
        (APPEND ri' [TlsRec (word 22) d p]))) ri2` list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (X_CHOOSE_THEN `x:num`
      (X_CHOOSE_THEN `l:num list` ASSUME_TAC))) THEN
    SUBGOAL_THEN `x = 0 + LENGTH (tls_in_hs
                   (APPEND ri' [TlsRec (word 22) d p]))` ASSUME_TAC THENL
     [MP_TAC(SPECL [`ri2:tls_rec list`; `0 + LENGTH (tls_in_hs
         (APPEND ri' [TlsRec (word 22) d p]))`] S2N_RT20A_CCS_OFF_NON22) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `x:num`) THEN
      ASM_REWRITE_TAC[MEM];
      ALL_TAC] THEN
    SUBGOAL_THEN `MEM x (tls_ev_ccs_off 0 tr)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) =
          `tls_ev_ccs_off 0 tr` then SUBST1_TAC(SYM th) else NO_TAC) THEN
      ASM_REWRITE_TAC[MEM_APPEND; MEM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`tr:tls_ev list`; `0`; `x:num`] S2N_RT20A_EV_CCS_BOUND) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN
    UNDISCH_TAC `4 <= LENGTH (hb:byte list)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_in_ccs_off 0 (APPEND ri' [TlsRec (word 22) d p]) =
                tls_ev_ccs_off 0 tr` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) =
        `tls_ev_ccs_off 0 tr` then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[APPEND_NIL];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_srv_exit P cfg R S` (fun th -> ASM_MESON_TAC[th]) THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[tls_x10] THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri':tls_rec list`; `d:byte list`; `p:bool`; `ro:tls_rec list`;
    `APPEND (R02:byte list) rest`; `st:tls_server_state`; `hb:byte list`;
    `S:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_view_mid] THEN EXISTS_TAC `R01:byte list` THEN
    ASM_REWRITE_TAC[APPEND_ASSOC; TLS_IS_PREFIX_REFL];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[TLS_IS_PREFIX_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* S2N_RT20_ROOM_PROVED (statement S2N_RT20_ROOM_FIXED_STMT).                *)
(* ------------------------------------------------------------------------- *)

(* S2N_RT20_ROOM_PROVED. The incomplete tail of the handshake bytes read     *)
(* (tls_g_hb g) is shorter than the capacity of handshake.io (tls_hio_cap):  *)
(* if the header of its first message is complete (four bytes) it declares a *)
(* size that fits (otherwise the bytes read are in the exit class X10, which *)
(* is decided at the record that completes the header: a view of the records *)
(* up to the last handshake record, the records after it being alerts that   *)
(* the bytes read still hold), and the tail is shorter than that size.       *)
(* DEFECT OF THE STATEMENT OF THE SPEC: it has no hypothesis tls_g_S g =     *)
(* tls_g_wire P g. Every exit class asks that the bytes sent include all the *)
(* bytes of the wire of the trace; where the bytes sent are a proper prefix  *)
(* of the wire (a state of the invariant in which the server waits, with the *)
(* flight written and not sent) no class holds, ~tls_srv_exit is true of     *)
(* every record read, and a first incomplete message that is longer than the *)
(* capacity (a plaintext record of 17535 bytes that starts a message of      *)
(* 65535) leaves a tail longer than the capacity: the assumed statement is   *)
(* false there. The proved statement (S2N_RT20_ROOM_FIXED_STMT) has the      *)
(* hypothesis, which every use has: the tails of s2n_handshake_read_io have  *)
(* tls_g_S g = tls_g_wire P g (s2n_rio_tail_pre). The new hypothesis is      *)
(* needed once, in the exit: the exit holds of the old bytes read (those     *)
(* before the record), and the bytes read after the record are an extension  *)
(* of them (TLS_SRV_EXIT_MONO_PREFIX).                                       *)

let S2N_RT20_ROOM_FIXED_STMT =
 `!P cfg (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num).
    tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
    tls_g_S g = tls_g_wire P g /\
    ~tls_srv_exit P cfg (tls_g_R (s2n_rio_g1 g ty d p k)) (tls_g_S g)
    ==> LENGTH (tls_g_hb g) < tls_hio_cap`;;

let S2N_RT20_ROOM_PROVED = prove(S2N_RT20_ROOM_FIXED_STMT,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_reads; tls_in_wait;
              tls_g_wire; tls_g_hb; s2n_rio_g1; tls_g_R; tls_g_S; tls_g_ss;
              tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_rest;
              tls_g_inp] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if concl th = `fl = ([]:tls_ev list)` then
      SUBST_ALL_TAC th else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL; EQ_REFL; NOT_CLAUSES]) THEN
  REWRITE_TAC[GSYM tls_hb] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
    `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`; `R:byte list`;
    `rest:byte list`; `S:byte list`; `st:tls_server_state`]
    S2N_RT20A_HB_CAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
        `tr:tls_ev list`; `st:tls_server_state`; `st':tls_server_state`]
        S2N_ENT_TRACE_DET) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC TLS_VIEW_TRACE THEN
          MAP_EVERY EXISTS_TAC [`ri:tls_rec list`; `ro:tls_rec list`;
            `R:byte list`; `rest:byte list`; `S:byte list`; `[]:byte list`;
            `F`] THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST_ALL_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        has_const_named "tls_srv_exit" (concl th))) THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `R:byte list`; `S:byte list`;
        `APPEND (R:byte list) (SUB_LIST (0,k) (inp:byte list))`;
        `S:byte list`] TLS_SRV_EXIT_MONO_PREFIX) THEN
      ASM_REWRITE_TAC[TLS_IS_PREFIX_REFL] THEN
      REWRITE_TAC[tls_is_prefix] THEN MESON_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* S2N_RT20_WRITER_PROVED.                                                   *)
(* ------------------------------------------------------------------------- *)

(* S2N_RT20_WRITER_PROVED. At a state of the invariant in which the server   *)
(* reads (tls_srv_reads), the entry of the table at the message number is    *)
(* written by the peer (writer 67): a finite check over the 22 positions of  *)
(* the rows 35 and 51 as in s2n_entry_reads_proof.ml (the other direction):  *)
(* at a position whose entry is not the peer's (the entries of the server,   *)
(* and the last entry of each row, APPLICATION_DATA, written by both) the    *)
(* machine of A.2 is not in S_START or S_WAIT_FINISHED after the events of   *)
(* the first mn entries (the run of the machine on the explicit events,      *)
(* S2N_ENT_RUN_OF_TRACE), except at the position 2 of the row 51 (the events *)
(* of the ClientHello and the HelloRetryRequest: the machine is back in      *)
(* S_START but the change_cipher_spec record of the server is owed,          *)
(* S2N_ENT_OWED, which tls_srv_reads excludes).                              *)

let s2n_rt20_wr_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `tls_srv_reads P cfg (g:tls_ghost)` then
      STRIP_ASSUME_TAC(REWRITE_RULE[tls_srv_reads; tls_in_wait] th)
    else NO_TAC) THEN
  (fun (asl,w) ->
    let trth = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(rator(rator(rator(concl th))))))) =
          "tls_srv_trace"
      with Failure _ -> false) asl) in
    let eqth = snd(find (fun (_,th) -> is_eq(concl th) &&
      s2n_ent_has_const "tls_no_rccs" (lhs(concl th))) asl) in
    let st = rand(concl trth) in
    let st_th = PURE_REWRITE_RULE s2n_ent_eval_rules
      (MATCH_MP S2N_ENT_RUN_OF_TRACE (CONJ trth eqth)) in
    let wth = snd(find (fun (_,th) -> concl th = mk_comb(`tls_srv_waits`,st))
                       asl) in
    let wth' = REWRITE_RULE[tls_srv_waits; st_th; TLS_SERVER_STATE_DISTINCT;
                            TLS_SERVER_STATE_INJECTIVE] wth in
    if concl wth' = `F` then ACCEPT_TAC wth' (asl,w)
    else
      let ow = MATCH_MP S2N_ENT_OWED (CONJ trth eqth) in
      (MP_TAC ow THEN ASM_REWRITE_TAC[]) (asl,w));;

let S2N_RT20_WRITER_PROVED = prove(S2N_RT20_WRITER_STMT,
  S2N_ENT_TYPES_TAC s2n_rt20_wr_case);;

let () =
  List.iter (fun (n,th,stmt) ->
    Printf.printf "%s: hyps %d, aconv %b\n%!" n (length(hyp th))
      (aconv (concl th) stmt))
   ["S2N_RT20_ROOM_PROVED",S2N_RT20_ROOM_PROVED,S2N_RT20_ROOM_FIXED_STMT;
    "S2N_RT20_WRITER_PROVED",S2N_RT20_WRITER_PROVED,S2N_RT20_WRITER_STMT];;
