(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Regression of the definitions of tls13_server_policy.ml and               *)
(* tls13_server_trace.ml on the examples: the theorems that a server that    *)
(* has read nothing sends nothing, that the garbage is refuted, the mutation *)
(* batteries (a definition changed in one place must change the verdict on   *)
(* the example), the records written, the authentication, the                *)
(* change_cipher_spec windows, the exit classes, the PSK offers, the lenient *)
(* decoder and the key-bound CertificateVerify.                              *)
(* ========================================================================= *)

needs "common/tls13_server_policy_kats.ml";;
needs "common/tls13_server_sanity.ml";;

(* ---- the exchange of a server that has read nothing is empty ---------- *)

let TLS_DECODE_HS_NIL = prove
 (`tls_decode tls_get_handshake [] = NONE`,
  REWRITE_TAC[tls_decode; tls_get_handshake; tls_bind; tls_get_u8;
              tls_complete]);;

let TLS_EVENT_OF_NIL = prove
 (`!b. tls_server_event_of b [] = NONE`,
  REWRITE_TAC[tls_server_event_of; TLS_DECODE_HS_NIL;
              tls_server_handshake_event]);;

let TLS_WIRE_IN_NIL = prove
 (`!P c ss ms sn ri. tls_wire_in P c ss ms sn ri [] ==> ri = []`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ri:tls_rec list` list_CASES) THEN
  REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_wire_in; NOT_CONS_NIL] THEN
  REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `r:byte list = []` ASSUME_TAC THENL
   [UNDISCH_TAC `([]:byte list) = APPEND r R'` THEN MESON_TAC[APPEND_EQ_NIL];
    ALL_TAC]) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `([]:byte list) = APPEND r R'`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[tls_unprotect; tls_decode;
    tls_get_ciphertext; tls_get_record; tls_bind; tls_get_u8; tls_complete;
    tls_record; NOT_CONS_NIL; option_DISTINCT]);;

let TLS_SH_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_hello_event x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_hello_event; option_DISTINCT] THEN
  MATCH_MP_TAC tls_server_hello_INDUCT THEN
  REWRITE_TAC[tls_server_hello_event] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let TLS_EE_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_ee_event x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_ee_event; option_DISTINCT;
              option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let TLS_EVENT_OF_SENT_NOT_CH = prove
 (`!m. ~(tls_server_event_of F m = SOME RecvClientHello)`,
  GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`xo:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_server_handshake_event;
              option_DISTINCT] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; TLS_SERVER_EVENT_DISTINCT;
              TLS_SH_EVENT_NOT_CH; TLS_EE_EVENT_NOT_CH]);;

(* The events whose record event is the receipt of a ClientHello.           *)

let TLS_EVENT_OF_RECV_CH_B = prove
 (`!b m. tls_server_event_of b m = SOME RecvClientHello ==> b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[TLS_EVENT_OF_SENT_NOT_CH]);;

let TLS_EVENT_OF_RECV_CH_NE = prove
 (`!b m. tls_server_event_of b m = SOME RecvClientHello ==> ~(m = [])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `m:byte list = []` THEN
  ASM_REWRITE_TAC[TLS_EVENT_OF_NIL; option_DISTINCT]);;

let TLS_OPT_MAP_RECV_CH = prove
 (`!x. tls_opt_map HandshakeEvent x = SOME (HandshakeEvent RecvClientHello)
       ==> x = SOME RecvClientHello`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_opt_map; option_DISTINCT; option_INJ;
              TLS_SERVER_RECORD_EVENT_INJECTIVE]);;

let TLS_EV_EVENT_RECV_CH = prove
 (`!e. tls_ev_event e = SOME (HandshakeEvent RecvClientHello)
       ==> ?m. e = EvMsg T m /\ ~(m = [])`,
  MATCH_MP_TAC tls_ev_INDUCT THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:bool`; `m:byte list`] THEN
    REWRITE_TAC[tls_ev_event] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TLS_OPT_MAP_RECV_CH) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      ASSUME_TAC(MATCH_MP TLS_EVENT_OF_RECV_CH_B th) THEN
      ASSUME_TAC(MATCH_MP TLS_EVENT_OF_RECV_CH_NE th)) THEN
    EXISTS_TAC `m:byte list` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:bool` THEN BOOL_CASES_TAC `b:bool` THEN
    REWRITE_TAC[tls_ev_event; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

(* The first event of a legal trace is the receipt of a (non-empty)         *)
(* ClientHello.                                                              *)

let TLS_TRACE_FIRST = prove
 (`!P cfg ss e tr st.
     tls_srv_trace P cfg ss (CONS e tr) st
     ==> ?m. e = EvMsg T m /\ ~(m = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `r:tls_server_record_event`
      (X_CHOOSE_THEN `rs1:tls_server_record_event list` SUBST_ALL_TAC))
    (ISPEC `rs:tls_server_record_event list` list_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MAP; NOT_CONS_NIL]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_ev_event e = SOME r` ASSUME_TAC THENL
   [UNDISCH_TAC `MAP tls_ev_event (CONS e tr) =
                 MAP SOME (CONS (r:tls_server_record_event) rs1)` THEN
    REWRITE_TAC[MAP; CONS_11] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `r = HandshakeEvent RecvClientHello` ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:tls_server_record_event`
                 (cases "tls_server_record_event")) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THEN
    REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `tls_server_run S_START (tls_server_handshake_events
                    (CONS (HandshakeEvent a) rs1)) st` THEN
      REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST;
                  tls_server_record_handshake; APPEND;
                  TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `tls_srv_ccs_ok F F F
                    (CONS SendChangeCipherSpec rs1)` THEN
      REWRITE_TAC[tls_srv_ccs_ok];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `tls_srv_ccs_ok F F F
                    (CONS RecvChangeCipherSpec rs1)` THEN
      REWRITE_TAC[tls_srv_ccs_ok; TLS_SERVER_RECORD_EVENT_DISTINCT]];
    ALL_TAC] THEN
  MATCH_MP_TAC TLS_EV_EVENT_RECV_CH THEN ASM_REWRITE_TAC[]);;

(* A server that has read nothing has done and sent nothing (the ClientHello *)
(* is the first event of every legal trace): TLS_SRV_GARBAGE of the review,  *)
(* a plaintext application_data record sent by such a server, is refuted.    *)

let TLS_VIEW_NO_INPUT = prove
 (`!P cfg ss tr ri ro rest S pend st part.
     tls_srv_view P cfg ss tr ri ro [] rest S pend st part
     ==> tr = [] /\ ro = [] /\ S = [] /\ pend = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list`
    (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `R0:byte list = []` ASSUME_TAC THENL
   [UNDISCH_TAC `([]:byte list) = APPEND R0 rest` THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `ri:tls_rec list = []` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP TLS_WIRE_IN_NIL) THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `tr:tls_ev list = []` ASSUME_TAC THENL
   [DISJ_CASES_THEN2 ACCEPT_TAC
      (X_CHOOSE_THEN `e:tls_ev` (X_CHOOSE_THEN `tr1:tls_ev list`
        SUBST_ALL_TAC)) (ISPEC `tr:tls_ev list` list_CASES) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TLS_TRACE_FIRST) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `tls_in_hs [] =
                 APPEND (ITLIST APPEND (tls_ev_recv_msgs
                           (CONS (EvMsg T m) tr1)) [])
                        (APPEND pend hb)` THEN
    REWRITE_TAC[tls_in_hs; tls_ev_recv_msgs; ITLIST] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `pend:byte list = []` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_in_hs [] =
                 APPEND (ITLIST APPEND (tls_ev_recv_msgs []) [])
                        (APPEND pend hb)` THEN
    REWRITE_TAC[tls_in_hs; tls_ev_recv_msgs; ITLIST; APPEND] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ro:tls_rec list = []` ASSUME_TAC THENL
   [DISJ_CASES_THEN2 ACCEPT_TAC
      (X_CHOOSE_THEN `r:tls_rec` (X_CHOOSE_THEN `rs:tls_rec list`
        SUBST_ALL_TAC)) (ISPEC `ro:tls_rec list` list_CASES) THEN
    UNDISCH_TAC `tls_ro_ok part (tls_items T [] []) (CONS r rs)` THEN
    REWRITE_TAC[tls_items; tls_flush; tls_ro_ok];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `tls_is_prefix S (tls_srv_wire P [] ss [])` THEN
  REWRITE_TAC[tls_srv_wire; tls_wire_out; tls_is_prefix; APPEND_EQ_NIL] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let TLS_SRV_GARBAGE_REFUTED = prove
 (`!P cfg. ~tls_srv_conforms P cfg [] [] (tls_plain (word 23) [word 65])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_conforms] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `st:tls_server_state` (X_CHOOSE_THEN `part:bool`
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))))))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TLS_VIEW_NO_INPUT) THEN
  REWRITE_TAC[tls_plain; tls_record; tls_u16; NOT_CONS_NIL]);;

let TLS_SRV_SILENT_BEFORE_CH = prove
 (`!P cfg rest S. tls_srv_conforms P cfg [] rest S ==> S = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_conforms] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `st:tls_server_state` (X_CHOOSE_THEN `part:bool`
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))))))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TLS_VIEW_NO_INPUT) THEN SIMP_TAC[]);;

let TLS_VIEW_NO_INPUT_REST = prove
 (`!P cfg ss tr ri ro rest S pend st part.
     tls_srv_view P cfg ss tr ri ro [] rest S pend st part ==> rest = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list`
    (X_CHOOSE_THEN `hb:byte list` (MP_TAC o CONJUNCT1 o CONJUNCT2))) THEN
  DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
  SIMP_TAC[]);;

let TLS_VIEW_NO_INPUT_RI = prove
 (`!P cfg ss tr ri ro rest S pend st part.
     tls_srv_view P cfg ss tr ri ro [] rest S pend st part ==> ri = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list`
    (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `R0:byte list = []` ASSUME_TAC THENL
   [UNDISCH_TAC `([]:byte list) = APPEND R0 rest` THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_WIRE_IN_NIL) THEN SIMP_TAC[]);;

let TLS_RECORD_NE_NIL = prove
 (`!t v f. ~(tls_record (t,v,f) = [])`,
  REWRITE_TAC[tls_record; NOT_CONS_NIL]);;

let TLS_N_PROT_NIL = prove(`tls_n_prot [] = 0`, REWRITE_TAC[tls_n_prot]);;

let TLS_TWO64_NOT_LE_0 = prove(`~(2 EXP 64 <= 0)`,
  CONV_TAC NUM_REDUCE_CONV);;

let TLS_SRV_EXIT_NOT_WILD = prove
 (`!P cfg S. ~tls_srv_exit P cfg [] S`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_srv_exit; tls_x0; tls_x7; tls_x8; tls_x9; tls_x10;
              tls_x11; tls_x13; tls_x14] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[TLS_VIEW_NO_INPUT_REST];
    ASM_MESON_TAC[TLS_VIEW_NO_INPUT_RI; APPEND_EQ_NIL; NOT_CONS_NIL];
    ASM_MESON_TAC[TLS_VIEW_NO_INPUT_REST; APPEND_EQ_NIL; TLS_RECORD_NE_NIL;
                  TLS_CCS_REC_SHAPE];
    ASM_MESON_TAC[TLS_VIEW_OF_MID_ANY; TLS_VIEW_NO_INPUT_RI; APPEND_EQ_NIL;
                  NOT_CONS_NIL];
    ASM_MESON_TAC[TLS_VIEW_OF_MID_ANY; TLS_VIEW_NO_INPUT_RI; APPEND_EQ_NIL;
                  NOT_CONS_NIL];
    ASM_MESON_TAC[TLS_VIEW_NO_INPUT_REST; LENGTH; ARITH_RULE `~(5 <= 0)`];
    (* X13: the record of the close_notify is a record, so not empty *)
    ASM_MESON_TAC[TLS_VIEW_NO_INPUT_REST; APPEND_EQ_NIL; TLS_RECORD_NE_NIL;
                  TLS_CLOSE_NOTIFY_REC_SHAPE];
    (* X14: the view of no bytes has no records *)
    ASM_MESON_TAC[TLS_VIEW_NO_INPUT_RI; TLS_N_PROT_NIL; TLS_TWO64_NOT_LE_0];
    ASM_MESON_TAC[TLS_VIEW_NO_INPUT]]);;

(* a124: regression and tests of the revised definitions. Load order, in a
   session restored from ckpt/a124_q10 (parts 1-6, 9, 10 loaded):
     ev1.ml  the mutation batteries of a123 (68 tests) with new expectations
     ev2.ml  new tests for each fixed item, and the proved theorems
   Each battery prints "expect X got Y"; a MISMATCH is a finding.        *)

(* the old evidence uses these *)
Compute.add_thms [tls_hs_incomplete; tls_ev_recv_msgs; tls_ev_recv_ccs;
                  tls_in_ccs_off; tls_ev_ccs_off;
                  tls_sh_prefix; tls_has_hrr; tls_hello_retry_request_random;
                  tls_srv_ccs_first; tls_srv_ccs_ok; tls_srv_auth_ok] ex_cs;;

(* ---- E5. mutation batteries on the legality predicates ---------------- *)
let reg_hs enc mt dect x_tm =
  let body = rand(concl(ex_ev (mk_comb(enc,x_tm)))) in
  let msg = rand(concl(ex_ev (mk_comb(`tls_handshake`,mk_pair(mt,body))))) in
  let ty = type_of x_tm in
  let hs_c = `tls_decode:(byte list->((byte#byte list)#byte list)option)->byte
    list->(byte#byte list)option` in
  let dec_c = inst [ty,mk_vartype "A"] `tls_decode:(byte list->(A#byte
    list)option)->byte list->A option` in
  let some_c = mk_const("SOME",[(ty,mk_vartype "A")]) in
  let stmt = mk_conj
    (mk_eq(mk_comb(mk_comb(hs_c,`tls_get_handshake`),msg),
           mk_comb(`SOME:(byte#byte list)->(byte#byte
             list)option`,mk_pair(mt,body))),
     mk_eq(mk_comb(mk_comb(dec_c,dect),body), mk_comb(some_c,x_tm))) in
  let th = prove(stmt, TLS_KAT_TAC []) in
  Compute.add_thms [th; REWRITE_RULE[TLS_DECODE_EQ_SOME] (CONJUNCT2 th)] ex_cs;
  if dect = `tls_get_client_hello` then
    Compute.add_thms
      [MATCH_MP TLS_GET_CLIENT_HELLO_LENIENT
        (REWRITE_RULE[TLS_DECODE_EQ_SOME] (CONJUNCT2 th))] ex_cs;
  msg;;
let reg_dec dec data_tm x_tm =
  let ty = type_of x_tm in
  let dec_c = inst [ty,mk_vartype "A"] `tls_decode:(byte list->(A#byte
    list)option)->byte list->A option` in
  let some_c = mk_const("SOME",[(ty,mk_vartype "A")]) in
  let th = prove(mk_eq(mk_comb(mk_comb(dec_c,dec),data_tm),
    mk_comb(some_c,x_tm)),
                 TLS_KAT_TAC []) in
  Compute.add_thms [th] ex_cs; th;;
let w16 n = mk_comb(`word:num->int16`, mk_small_numeral n);;
let w8 n = mk_comb(`word:num->byte`, mk_small_numeral n);;
let bl l = mk_list(map w8 l,`:byte`);;
let ext n bytes = mk_pair(w16 n, bl bytes);;
let mk_exts l = let lst = mk_list(l,`:int16#byte list`) in
  mk_comb(mk_const("SOME",[(type_of lst,mk_vartype "A")]), lst);;
let find_ext l n = find (fun e -> fst(dest_pair e) = w16 n) l;;
let simp_conv = REWRITE_CONV[EXISTS_SIMP; FORALL_SIMP; AND_CLAUSES; OR_CLAUSES;
                 NOT_CLAUSES; IMP_CLAUSES; EQ_CLAUSES; COND_CLAUSES];;
let ev2 tm = let th = ex_ev tm in TRANS th (simp_conv (rand(concl th)));;
let flexP = `TlsPrims (H:tls_hashf) (SEAL:tls_sealf) (OPEN:tls_openf) (\g k.
  ex_kx) (\g (b:byte list). b) (\g k (p:byte list). ex_ss) (\g (b:byte list).
  T) (\key sc (c:byte list) (sg:byte list). key = 5 /\ sg = ex_cvsig)`;;
let tt3 cfg ss p recv ms m =
  let tm = subst [p,`P:tls_prims`; mk_list(ms,`:byte list`),`ms:(byte
    list)list`; m,`m:byte list`;
                  cfg,`cfg:tls_cfg`; ss,`ss:byte list`;
                  (if recv then `T` else `F`),`rv:bool`]
     `tls_srv_ok P cfg ss ms rv m` in
  let r = rand(concl(ev2 tm)) in
  if is_const r then string_of_term r else "RESIDUAL";;
let rep name exp got = Printf.printf "%-56s expect %-5s got %-5s %s\n%!" name
  exp got
  (if exp = got then "" else "  <== MISMATCH");;
let tst cfg name exp m ms recv = rep name exp (tt3 cfg `ex_ss` flexP recv ms
  m);;
let c1 = `ex_cfg`;;
(* the 1-RTT messages as explicit lists, with their decodings registered *)
let ch_tm0 = ex_kat_val RFC8448_1RTT_CLIENT_HELLO and sh_tm0 = ex_kat_val
  RFC8448_1RTT_SERVER_HELLO
and ee_tm0 = ex_kat_val RFC8448_1RTT_ENCRYPTED_EXTENSIONS and ce_tm0 =
  ex_kat_val RFC8448_1RTT_SERVER_CERTIFICATE
and cv_tm0 = ex_kat_val RFC8448_1RTT_SERVER_CERTIFICATE_VERIFY;;
let ch_x = reg_hs `tls_client_hello` `tls_msg_client_hello`
  `tls_get_client_hello` ch_tm0;;
let sh_x = reg_hs `tls_server_hello` `tls_msg_server_hello`
  `tls_get_server_hello` sh_tm0;;
let ee_x = reg_hs `tls_encrypted_extensions` `tls_msg_encrypted_extensions`
  `tls_get_encrypted_extensions` ee_tm0;;
let ce_x = reg_hs `tls_certificate` `tls_msg_certificate`
  `tls_get_certificate` ce_tm0;;
let cv_x = reg_hs `tls_certificate_verify` `tls_msg_certificate_verify`
  `tls_get_certificate_verify` cv_tm0;;
print_string "--- baseline (all expected true)\n";;
tst c1 "CH accepted" "true" ch_x [] true;;
tst c1 "SH legal" "true" sh_x [ch_x] false;;
tst c1 "EE legal" "true" ee_x [ch_x;sh_x] false;;
tst c1 "Certificate legal" "true" ce_x [ch_x;sh_x;ee_x] false;;
tst c1 "CertificateVerify legal" "true" cv_x [ch_x;sh_x;ee_x;ce_x] false;;
(* ServerHello *)
print_string "--- ServerHello\n";;
let sh_args0 = snd(strip_comb sh_tm0);;
let sh_with ?(v=el 0 sh_args0) ?(r=el 1 sh_args0) ?(s=el 2 sh_args0) ?(c=el 3
  sh_args0) ?(m=el 4 sh_args0) ?(e=el 5 sh_args0) () =
  list_mk_comb(`ServerHello`,[v;r;s;c;m;e]);;
let sh_msg sh = reg_hs `tls_server_hello` `tls_msg_server_hello`
  `tls_get_server_hello` sh;;
let sh_exts = dest_list(rand(el 5 sh_args0));;
let ks_ext = find_ext sh_exts 0x33 and sv_ext = find_ext sh_exts 0x2b;;
let _ = reg_dec `tls_get_key_share_server` (bl [0;23;0;4;1;2;3;4])
  (mk_pair(`word 0x17:int16`, bl [1;2;3;4]));;
let _ = reg_dec `tls_get_supported_versions_server` (bl [3;3]) `word
  0x0303:int16`;;
tst c1 "SH suite 0x1302 (offered and configured)" "true" (sh_msg (sh_with
  ~c:`word 0x1302:int16` ())) [ch_x] false;;
tst c1 "SH suite 0x1304 (not offered)" "false" (sh_msg (sh_with ~c:`word
  0x1304:int16` ())) [ch_x] false;;
tst c1 "SH wrong session id echo" "false" (sh_msg (sh_with ~s:`[word 1:byte]`
  ())) [ch_x] false;;
tst c1 "SH legacy_version 0x0304" "false" (sh_msg (sh_with ~v:`word
  0x0304:int16` ())) [ch_x] false;;
tst c1 "SH compression 1" "false" (sh_msg (sh_with ~m:`word 1:byte` ()))
  [ch_x] false;;
tst c1 "SH only key_share" "false" (sh_msg (sh_with ~e:(mk_exts [ks_ext]) ()))
  [ch_x] false;;
tst c1 "SH only supported_versions" "false" (sh_msg (sh_with ~e:(mk_exts
  [sv_ext]) ())) [ch_x] false;;
tst c1 "SH + cookie" "false" (sh_msg (sh_with ~e:(mk_exts [ks_ext; sv_ext; ext
  0x2c [0;1;5]]) ())) [ch_x] false;;
tst c1 "SH supported_versions 0x0303" "false" (sh_msg (sh_with ~e:(mk_exts
  [ks_ext; ext 0x2b [3;3]]) ())) [ch_x] false;;
tst c1 "SH extensions in the other order" "true" (sh_msg (sh_with ~e:(mk_exts
  [sv_ext; ks_ext]) ())) [ch_x] false;;
tst c1 "SH group secp256r1 (client sent a share for x25519 only)" "false"
  (sh_msg (sh_with ~e:(mk_exts [ext 0x33 [0;0x17;0;4;1;2;3;4]; sv_ext]) ()))
  [ch_x] false;;
(* EncryptedExtensions *)
print_string "--- EncryptedExtensions\n";;
let ee_l = dest_list ee_tm0;;
let ee_msg l = reg_hs `tls_encrypted_extensions`
  `tls_msg_encrypted_extensions` `tls_get_encrypted_extensions`
  (mk_list(l,`:int16#byte list`));;
let ee_ms = [ch_x; sh_x];;
tst c1 "EE + key_share" "false" (ee_msg (ee_l @ [ext 0x33 [0;0x1d;0;1;7]]))
  ee_ms false;;
tst c1 "EE + ALPN (not offered)" "false" (ee_msg (ee_l @ [ext 0x10
  [0;3;2;0x68;0x32]])) ee_ms false;;
tst c1 "EE repeated record_size_limit" "false" (ee_msg (ee_l @ [ext 0x1c
  [0x40;1]])) ee_ms false;;
tst c1 "EE + supported_versions" "false" (ee_msg (ee_l @ [ext 0x2b [3;4]]))
  ee_ms false;;
tst c1 "EE + psk_key_exchange_modes" "false" (ee_msg (ee_l @ [ext 0x2d
  [1;1]])) ee_ms false;;
tst c1 "EE + signature_algorithms" "false" (ee_msg (ee_l @ [ext 0x0d
  [0;2;8;4]])) ee_ms false;;
tst c1 "EE + early_data (not offered)" "false" (ee_msg (ee_l @ [ext 0x2a []]))
  ee_ms false;;
tst c1 "EE + session_ticket (TLS 1.2 extension, offered)" "false" (ee_msg
  (ee_l @ [ext 0x23 []])) ee_ms false;;
tst c1 "EE + renegotiation_info (TLS 1.2 extension, offered)" "false" (ee_msg
  (ee_l @ [ext 0xff01 [0]])) ee_ms false;;
(* Certificate *)
print_string "--- Certificate\n";;
let (ce_ctx, ce_list) = dest_pair ce_tm0;;
let ce_entries = dest_list ce_list;;
let ce_msg ctx l = reg_hs `tls_certificate` `tls_msg_certificate`
  `tls_get_certificate` (mk_pair(ctx, mk_list(l,type_of(hd ce_entries))));;
let ce_ms = [ch_x; sh_x; ee_x];;
let (d0,x0) = dest_pair (hd ce_entries);;
let ents1 e = mk_list([e],`:int16#byte list`);;
tst c1 "Cert non-empty certificate_request_context" "false" (ce_msg (bl [1])
  ce_entries) ce_ms false;;
tst c1 "Cert entry + status_request (not offered)" "false" (ce_msg ce_ctx
  ((mk_pair(d0, ents1 (ext 5 [1;0;0;0;0])))::tl ce_entries)) ce_ms false;;
tst c1 "Cert entry + SCT (not offered)" "false" (ce_msg ce_ctx ((mk_pair(d0,
  ents1 (ext 0x12 [0;0])))::tl ce_entries)) ce_ms false;;
tst c1 "Cert entry + ALPN (not allowed in Certificate)" "false" (ce_msg ce_ctx
  ((mk_pair(d0, ents1 (ext 0x10 [0;0])))::tl ce_entries)) ce_ms false;;
tst c1 "Cert first certificate modified" "false" (ce_msg ce_ctx
  ((mk_pair(mk_list((w8 0x31)::tl (dest_list d0),`:byte`), x0))::tl
  ce_entries)) ce_ms false;;
tst c1 "Cert empty certificate_list" "false" (ce_msg ce_ctx []) ce_ms false;;
(* CertificateVerify *)
print_string "--- CertificateVerify\n";;
let (cv_a, cv_s) = dest_pair cv_tm0;;
let cv_msg a s = reg_hs `tls_certificate_verify` `tls_msg_certificate_verify`
  `tls_get_certificate_verify` (mk_pair(a,s));;
let cv_ms = [ch_x; sh_x; ee_x; ce_x];;
tst c1 "CV scheme ed25519 (not a scheme of the key)" "false" (cv_msg `word
  0x0807:int16` cv_s) cv_ms false;;
tst c1 "CV other signature bytes" "false" (cv_msg cv_a (bl [1;2;3])) cv_ms
  false;;
let cfg2 = `TlsCfg (tls_cfg_suites ex_cfg) (tls_cfg_groups ex_cfg)
  [(tls_cert_chain (HD (tls_cfg_certs ex_cfg)), ([word 0x0804:int16; word
  0x0401; word 0x0201; word 0x0203], 5))]`;;
tst cfg2 "CV rsa_pkcs1_sha256 (RFC 4.4.3: MUST be PSS), key lists it" "false"
  (cv_msg `word 0x0401:int16` cv_s) cv_ms false;;
tst cfg2 "CV rsa_pkcs1_sha1 (RFC 4.4.3: SHA-1 MUST NOT), key lists it" "false"
  (cv_msg `word 0x0201:int16` cv_s) cv_ms false;;
tst cfg2 "CV ecdsa_sha1 (RFC 4.4.3: SHA-1 MUST NOT), key lists it" "false"
  (cv_msg `word 0x0203:int16` cv_s) cv_ms false;;
let cfg3 = `TlsCfg (tls_cfg_suites ex_cfg) (tls_cfg_groups ex_cfg)
  [(tls_cert_chain (HD (tls_cfg_certs ex_cfg)), ([word 0x0201:int16], 5))]`;;
tst cfg3 "CV sha1 scheme through the fallback (client lists none usable)"
  "false" (cv_msg `word 0x0201:int16` cv_s) cv_ms false;;
(* HelloRetryRequest *)
print_string
  "--- HelloRetryRequest and second ClientHello (RFC 8448 section 5)\n";;
let hP = `ex_hrr_P (H:tls_hashf) (SEAL:tls_sealf) (OPEN:tls_openf)`;;
let htst cfg name exp m ms recv = rep name exp (tt3 cfg `ex_hrr_ss` hP recv ms
  m);;
let hc = `ex_hrr_cfg`;;
let ch1_tm0 = ex_kat_val RFC8448_HRR_CLIENT_HELLO_1 and hrr_tm0 = ex_kat_val
  RFC8448_HRR_HELLO_RETRY_REQUEST
and ch2_tm0 = ex_kat_val RFC8448_HRR_CLIENT_HELLO_2;;
let ch1_x = reg_hs `tls_client_hello` `tls_msg_client_hello`
  `tls_get_client_hello` ch1_tm0;;
let hrr_x = reg_hs `tls_server_hello` `tls_msg_server_hello`
  `tls_get_server_hello` hrr_tm0;;
let ch2_x = reg_hs `tls_client_hello` `tls_msg_client_hello`
  `tls_get_client_hello` ch2_tm0;;
let hrr_args = snd(strip_comb hrr_tm0);;
let hrr_exts = dest_list(rand(el 5 hrr_args));;
let hrr_ks = find_ext hrr_exts 0x33 and hrr_ck = find_ext hrr_exts 0x2c and
  hrr_sv = find_ext hrr_exts 0x2b;;
let hrr_with ?(c=el 3 hrr_args) ?(s=el 2 hrr_args) ?(e=hrr_exts) () =
  list_mk_comb(`ServerHello`,[el 0 hrr_args; el 1 hrr_args; s; c; el 4
    hrr_args; mk_exts e]);;
let hrr_msg x = reg_hs `tls_server_hello` `tls_msg_server_hello`
  `tls_get_server_hello` x;;
let _ = reg_dec `tls_get_key_share_hello_retry_request` (bl [0;0x1d]) `word
  0x1d:int16`;;
let _ = reg_dec `tls_get_key_share_hello_retry_request` (bl [0;0x18]) `word
  0x18:int16`;;
let hcfg2 = `TlsCfg (tls_cfg_suites ex_hrr_cfg) [word 0x001d:int16; word
  0x0017; word 0x0018] (tls_cfg_certs ex_hrr_cfg)`;;
htst hc "HRR trace: CH1 accepted" "true" ch1_x [] true;;
htst hc "HRR trace: HRR legal" "true" hrr_x [ch1_x] false;;
htst hc "HRR trace: CH2 accepted" "true" ch2_x [ch1_x;hrr_x] true;;
htst hc "HRR without cookie" "true" (hrr_msg (hrr_with ~e:[hrr_ks;hrr_sv] ()))
  [ch1_x] false;;
htst hcfg2 "HRR for x25519 (client sent a share for it)" "false" (hrr_msg
  (hrr_with ~e:[ext 0x33 [0;0x1d]; hrr_sv; hrr_ck] ())) [ch1_x] false;;
htst hc "HRR for secp384r1 (not configured)" "false" (hrr_msg (hrr_with
  ~e:[ext 0x33 [0;0x18]; hrr_sv; hrr_ck] ())) [ch1_x] false;;
htst hcfg2 "HRR for secp384r1 (configured, offered, no share)" "true" (hrr_msg
  (hrr_with ~e:[ext 0x33 [0;0x18]; hrr_sv; hrr_ck] ())) [ch1_x] false;;
htst hc "HRR + server_name" "false" (hrr_msg (hrr_with
  ~e:[hrr_ks;hrr_sv;hrr_ck;ext 0 []] ())) [ch1_x] false;;
htst hc "HRR suite 0x1304" "false" (hrr_msg (hrr_with ~c:`word 0x1304:int16`
  ())) [ch1_x] false;;
htst hc "HRR wrong session id" "false" (hrr_msg (hrr_with ~s:`[word 9:byte]`
  ())) [ch1_x] false;;
htst hc "second HRR (after CH2)" "false" (hrr_msg (hrr_with ()))
  [ch1_x;hrr_x;ch2_x] false;;
let ch1_args = snd(strip_comb ch1_tm0);;
let ch1_exts = dest_list(rand(el 5 ch1_args));;
let ch1_nok = list_mk_comb(`ClientHello`,[el 0 ch1_args; el 1 ch1_args; el 2
  ch1_args; el 3 ch1_args; el 4 ch1_args;
  mk_exts (filter (fun e -> not (fst(dest_pair e) = w16 0x33)) ch1_exts)]);;
let ch1n_x = reg_hs `tls_client_hello` `tls_msg_client_hello`
  `tls_get_client_hello` ch1_nok;;
htst hc "CH1 without key_share accepted (REL_NOKS)" "true" ch1n_x [] true;;
htst hc "HRR with a key_share extension for a CH without one (RFC 4.1.4)"
  "false" hrr_x [ch1n_x] false;;
let ch2_args = snd(strip_comb ch2_tm0);;
let ch2_exts = dest_list(rand(el 5 ch2_args));;
let ch2_with ?(r=el 1 ch2_args) ?(c=el 3 ch2_args) ?(e=ch2_exts) () =
  list_mk_comb(`ClientHello`,[el 0 ch2_args; r; el 2 ch2_args; c; el 4
    ch2_args; mk_exts e]);;
let ch_msg x = reg_hs `tls_client_hello` `tls_msg_client_hello`
  `tls_get_client_hello` x;;
let ks1 = find_ext ch1_exts 0x33;;
htst hc "CH2 with the CH1 share (not the HRR group)" "false" (ch_msg (ch2_with
  ~e:(map (fun e -> if fst(dest_pair e) = w16 0x33 then ks1 else e) ch2_exts)
  ())) [ch1_x;hrr_x] true;;
htst hc "CH2 without the cookie" "false" (ch_msg (ch2_with ~e:(filter (fun e
  -> not(fst(dest_pair e) = w16 0x2c)) ch2_exts) ())) [ch1_x;hrr_x] true;;
htst hc "CH2 with another random (the image accepts it: T6)" "true" (ch_msg
  (ch2_with ~r:(bl (1--32)) ())) [ch1_x;hrr_x] true;;
htst hc "CH2 with another cipher list (the image accepts it: T6)" "true"
  (ch_msg (ch2_with ~c:`[word 0x1301:int16]` ())) [ch1_x;hrr_x] true;;

(* a124 ev2b: evaluation tests of the revised definitions, one or more for
   each fixed item (the number is the item of the review). Each prints
   "expect X got Y"; a MISMATCH is a finding.                              *)

let rep name exp got =
  Printf.printf "%-66s expect %-5s got %-5s %s\n%!" name exp got
    (if exp = got then "" else "  <== MISMATCH");;
let evb tm = let r = rand(concl(ex_ev tm)) in
  if is_const r then string_of_term r else "RESIDUAL";;

(* ---- 1.2 the records written: types, order, fragmentation -------------- *)
print_string "--- 1.2 records written\n";;
Compute.add_thms [tls_strip; tls_opt_all; tls_ro_ok; tls_items; tls_flush;
                  tls_msg_prot; injectivity "tls_client_hello";
                  injectivity "tls_ev"; injectivity "tls_rec";
                  injectivity "tls_item"] ex_cs;;
let ro_ok part evs ro =
  evb (subst [evs,`evs:tls_ev list`; ro,`ro:tls_rec list`]
   (if part then `tls_ro_ok T (tls_items T [] evs) ro`
    else `tls_ro_ok F (tls_items T [] evs) ro`));;
let m_sh = `[word 2:byte; word 0; word 0; word 1; word 9]`;;
let m_ee = `[word 8:byte; word 0; word 0; word 1; word 9]`;;
let m_fin = `[word 20:byte; word 0; word 0; word 1; word 9]`;;
let evs1 = subst [m_sh,`msh:byte list`; m_ee,`mee:byte list`; m_fin,`mfin:byte
  list`]
  `[EvMsg T [word 1:byte; word 0; word 0; word 0];
    EvMsg F msh; EvCcs F; EvMsg F mee; EvMsg F mfin]`;;
let rc t d p = subst [t,`t:byte`; d,`d:byte list`; p,`p:bool`]
  `TlsRec t d p`;;
let ccs_rec = rc `word 20:byte` `[word 1:byte]` `F`;;
let sh_rec = rc `word 22:byte` m_sh `F`;;
let ee_rec = rc `word 22:byte` m_ee `T`;;
let fin_rec = rc `word 22:byte` m_fin `T`;;
let ro l = mk_list(l,`:tls_rec`);;
rep "ro: SH, CCS, EE, Finished (one record each)" "true"
  (ro_ok false evs1 (ro [sh_rec; ccs_rec; ee_rec; fin_rec]));;
rep "ro: the protected run in one record" "true"
  (ro_ok false evs1 (ro [sh_rec; ccs_rec;
     rc `word 22:byte` (subst [m_ee,`a:byte list`; m_fin,`b:byte list`]
       `APPEND (a:byte list) (b:byte list)`) `T`]));;
rep "ro: protected record before the plaintext ServerHello (RO_ORDER)" "false"
  (ro_ok false evs1 (ro [ee_rec; sh_rec; ccs_rec; fin_rec]));;
rep "ro: CCS after the Finished" "false"
  (ro_ok false evs1 (ro [sh_rec; ccs_rec; ee_rec; fin_rec; ccs_rec]));;
rep "ro: ServerHello split by a CCS record (5.1)" "false"
  (ro_ok false evs1 (ro [rc `word 22:byte` `[word 2:byte; word 0]` `F`;
    ccs_rec;
     rc `word 22:byte` `[word 0:byte; word 1; word 9]` `F`; ee_rec;
       fin_rec]));;
rep "ro: plaintext application data (TLS_SRV_GARBAGE)" "false"
  (ro_ok false evs1 (ro [rc `word 23:byte` `[word 65:byte]` `F`; sh_rec;
                         ccs_rec; ee_rec; fin_rec]));;
rep "ro: an alert record" "false"
  (ro_ok false evs1 (ro [sh_rec; ccs_rec; rc `word 21:byte` `[word 2:byte;
    word 80]` `F`;
                         ee_rec; fin_rec]));;
rep "ro: an empty handshake record" "false"
  (ro_ok false evs1 (ro [sh_rec; rc `word 22:byte` `[]:byte list` `F`; ccs_rec;
                         ee_rec; fin_rec]));;
rep "ro: the ServerHello record protected" "false"
  (ro_ok false evs1 (ro [rc `word 22:byte` m_sh `T`; ccs_rec; ee_rec;
    fin_rec]));;
rep "ro: Finished record missing, part = F" "false"
  (ro_ok false evs1 (ro [sh_rec; ccs_rec; ee_rec]));;
let evs2 = subst [m_sh,`msh:byte list`; m_ee,`mee:byte list`]
  `[EvMsg T [word 1:byte; word 0; word 0; word 0]; EvMsg F msh; EvMsg F mee]`;;
rep "ro: EE in flight, not yet in a record (part = T)" "true"
  (ro_ok true evs2 (ro [sh_rec]));;
rep "ro: EE in flight, not yet in a record, part = F" "false"
  (ro_ok false evs2 (ro [sh_rec]));;
rep "ro: SH missing while EE is in flight (part = T)" "false"
  (ro_ok true evs2 (ro []));;

(* ---- 1.4 a Finished needs a Certificate and a CertificateVerify -------- *)
print_string "--- 1.4 authentication events\n";;
let auth_res rs = evb (subst [rs,`rs:tls_server_record_event list`]
  `tls_srv_auth_ok F F rs`);;
rep "auth: the 1-RTT order" "true"
  (auth_res `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
     HandshakeEvent (SendEncryptedExtensions F); HandshakeEvent
       SendCertificate;
     HandshakeEvent SendCertificateVerify; HandshakeEvent SendFinished;
     HandshakeEvent RecvFinished]`);;
rep "auth: no Certificate (the PSK arc, NOCERT_RUN)" "false"
  (auth_res `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
     HandshakeEvent (SendEncryptedExtensions F); HandshakeEvent SendFinished;
     HandshakeEvent RecvFinished]`);;
rep "auth: prefix without Finished (EE sent)" "true"
  (auth_res `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
     HandshakeEvent (SendEncryptedExtensions F)]`);;

(* ---- 2.4 the change_cipher_spec windows -------------------------------- *)
print_string "--- 2.4 change_cipher_spec windows (tls_srv_ccs_ok F F F rs)\n";;
let ccs_res rs = evb (subst [rs,`rs:tls_server_record_event list`]
  `tls_srv_ccs_ok F F F rs`);;
rep "server CCS after the server Finished (E7)" "false"
  (ccs_res `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
    SendChangeCipherSpec; HandshakeEvent (SendEncryptedExtensions F);
    HandshakeEvent SendCertificate; HandshakeEvent SendCertificateVerify;
    HandshakeEvent SendFinished; SendChangeCipherSpec; RecvChangeCipherSpec;
    HandshakeEvent RecvFinished]`);;
rep "server CCS before the ClientHello" "false"
  (ccs_res `[SendChangeCipherSpec; HandshakeEvent RecvClientHello;
    HandshakeEvent SendServerHello]`);;
rep "server CCS right after the ServerHello" "true"
  (ccs_res `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
    SendChangeCipherSpec]`);;
rep "client CCS after the client Finished" "false"
  (ccs_res `[HandshakeEvent RecvClientHello; HandshakeEvent RecvFinished;
    RecvChangeCipherSpec]`);;
rep "client CCS after the server Finished, before the client's" "true"
  (ccs_res `[HandshakeEvent RecvClientHello; HandshakeEvent SendFinished;
    RecvChangeCipherSpec; HandshakeEvent RecvFinished]`);;
rep "client CCS before the ClientHello" "false"
  (ccs_res `[RecvChangeCipherSpec; HandshakeEvent RecvClientHello]`);;

(* ---- 3.3 the compat test looks at the first ClientHello ---------------- *)
print_string "--- 3.3 compat mode: first ClientHello\n";;
let TLS_MS_CH1_FIRST = prove
 (`!m ms ch. tls_msg_ch m = SOME ch ==> tls_ms_ch1 (CONS m ms) = SOME ch`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_ms_ch1; tls_first_dec; tls_orelse]);;
let TLS_MS_CH_LAST = prove
 (`!m ms ch. tls_msg_ch m = SOME ch ==> tls_ms_ch (APPEND ms [m]) = SOME ch`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[tls_ms_ch; APPEND; tls_last_dec; tls_orelse] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM tls_ms_ch] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ch:tls_client_hello`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[tls_orelse]);;
Printf.printf "3.3 lemmas proved: first %d last %d hyps\n%!"
  (length(hyp TLS_MS_CH1_FIRST)) (length(hyp TLS_MS_CH_LAST));;

(* ---- 3.2 scope: neither early data nor a PSK offer is in scope --------- *)
print_string "--- 3.2 scope\n";;
Compute.add_thms [tls_exit_ch; tls_exit_msg; tls_x4; tls_x5; tls_x12;
                  tls_has_valid_share; tls_ch_in_scope] ex_cs;;

(* a124 ev2c: tests of the exit classes, the key-bound signature, scope and
   the lenient ClientHello decoder.                                        *)

let rep name exp got =
  Printf.printf "%-66s expect %-5s got %-5s %s\n%!" name exp got
    (if exp = got then "" else "  <== MISMATCH");;
let evb tm = let r = rand(concl(ex_ev tm)) in
  if is_const r then string_of_term r else "RESIDUAL";;
let w16 n = mk_comb(`word:num->int16`, mk_small_numeral n);;
let w8 n = mk_comb(`word:num->byte`, mk_small_numeral n);;
let bl l = mk_list(map w8 l,`:byte`);;
let ext n bytes = mk_pair(w16 n, bl bytes);;
let mk_exts l = let lst = mk_list(l,`:int16#byte list`) in
  mk_comb(mk_const("SOME",[(type_of lst,mk_vartype "A")]), lst);;

Compute.add_thms [tls_exit_ch; tls_exit_msg; tls_x4; tls_x5; tls_x12;
                  tls_has_valid_share; tls_ch_in_scope;
                  tls_opt_ex; tls_p_ptv; tls_one_other_share;
                  tls_opt_nonempty] ex_cs;;

(* the key share extension data, registered with the strict and the lenient
   decoders *)
let reg_ks data_tm x_tm =
  let ty = type_of x_tm in
  let dec_c = inst [ty,mk_vartype "A"]
    `tls_decode:(byte list->(A#byte list)option)->byte list->A option` in
  let some_c = mk_const("SOME",[(ty,mk_vartype "A")]) in
  let th = prove(mk_eq(mk_comb(mk_comb(dec_c,`tls_get_key_share_client`),
                               data_tm), mk_comb(some_c,x_tm)),
                 TLS_KAT_TAC []) in
  Compute.add_thms [th; ex_lenient_ks th] ex_cs; th;;

(* the RFC 8448 ClientHello of the 1-RTT handshake, as a term *)
let ch0 = ex_kat_val RFC8448_1RTT_CLIENT_HELLO;;
let ch0_args = snd(strip_comb ch0);;
let ch0_exts = dest_list(rand(el 5 ch0_args));;
let ch_with exts = list_mk_comb(`ClientHello`,
  [el 0 ch0_args; el 1 ch0_args; el 2 ch0_args; el 3 ch0_args;
   el 4 ch0_args; mk_exts exts]);;
let ext_of l n = find (fun e -> fst(dest_pair e) = w16 n) l;;
let drop_ext l n = filter (fun e -> not(fst(dest_pair e) = w16 n)) l;;

(* the primitives: ptv accepts an x25519 encoding of 32 bytes and a P-256
   encoding of 65 bytes starting with 4 *)
let ptvP = `TlsPrims (H:tls_hashf) (SEAL:tls_sealf) (OPEN:tls_openf)
   (\g k. []) (\g (b:byte list). b) (\g k (p:byte list). [])
   (\g (b:byte list). (g = 948 /\ LENGTH b = 32) \/
                      (g = 415 /\ LENGTH b = 65 /\ HD b = word 4))
   (\key sc (c:byte list) (sg:byte list). F)`;;
let exitq ms ch =
  evb (subst [ptvP,`P:tls_prims`; ms,`ms:(byte list)list`;
    ch,`ch:tls_client_hello`]
    `tls_exit_ch P ex_cfg ms ch`);;

print_string "--- 1.5 and 3.2 exit classes (tls_exit_ch P ex_cfg ms ch)\n";;
rep "X-: the RFC 8448 ClientHello is not an exit" "false" (exitq `[]:(byte
  list)list` ch0);;
rep "X1: + early_data" "true"
  (exitq `[]:(byte list)list` (ch_with (ch0_exts @ [ext 0x2a []])));;
rep "X1: + psk_key_exchange_modes + pre_shared_key (a PSK offer)" "true"
  (exitq `[]:(byte list)list`
     (ch_with (ch0_exts @ [ext 0x2d [1;1]; ext 0x29 [0;1;0;0;0;0;0;0;0;0]])));;
rep "X1: + pre_shared_key alone" "true"
  (exitq `[]:(byte list)list`
     (ch_with (ch0_exts @ [ext 0x29 [0;1;0;0;0;0;0;0;0;0]])));;
rep "X-: + psk_key_exchange_modes alone is not an exit" "false"
  (exitq `[]:(byte list)list` (ch_with (ch0_exts @ [ext 0x2d [1;1]])));;
let sv_th = prove(`tls_decode tls_get_supported_versions_client
   [word 2:byte; word 3; word 3] = SOME [word 0x0303:int16]`, TLS_KAT_TAC []);;
Compute.add_thms [sv_th] ex_cs;;
rep "X1: supported_versions without 0x0304" "true"
  (exitq `[]:(byte list)list`
     (ch_with (map (fun e -> if fst(dest_pair e) = w16 0x2b
                             then ext 0x2b [2;3;3] else e) ch0_exts)));;
rep "X2: no signature_algorithms" "true"
  (exitq `[]:(byte list)list` (ch_with (drop_ext ch0_exts 0x0d)));;
rep "X3: no supported_groups" "true"
  (exitq `[]:(byte list)list` (ch_with (drop_ext ch0_exts 0x0a)));;
rep "X6: no key_share extension (first ClientHello)" "true"
  (exitq `[]:(byte list)list` (ch_with (drop_ext ch0_exts 0x33)));;
(* the key share variants: x25519 entries of 31 bytes (invalid) and 32 *)
let ks_data entries =
  (* KeyShareClientHello: 2-byte length, entries (group, 2-byte length, key) *)
  let enc (g,kb) = [g lsr 8; g land 255; (List.length kb) lsr 8;
                    (List.length kb) land 255] @ kb in
  let body = List.concat (map enc entries) in
  [(List.length body) lsr 8; (List.length body) land 255] @ body;;
let k n = map (fun i -> i land 255) (1--n);;
let ks_ext entries =
  let d = ks_data entries in
  let tm = bl d in
  let es = mk_list(map (fun (g,kb) -> mk_pair(w16 g, bl kb)) entries,
                   `:int16#byte list`) in
  ignore(reg_ks tm es); ext 0x33 d;;
let x25519_bad = (0x1d, k 31) and x25519_ok = (0x1d, k 32)
and p256_bad = (0x17, 3 :: k 64) and p256_ok = (0x17, 4 :: k 64);;
let ch_ks entries = ch_with (map (fun e -> if fst(dest_pair e) = w16 0x33
                                  then ks_ext entries else e) ch0_exts);;
rep "X4: only an invalid x25519 entry" "true"
  (exitq `[]:(byte list)list` (ch_ks [x25519_bad]));;
rep "X4: only an invalid P-256 entry" "true"
  (exitq `[]:(byte list)list` (ch_ks [p256_bad]));;
rep "X4-: a valid x25519 entry" "false"
  (exitq `[]:(byte list)list` (ch_ks [x25519_ok]));;
rep "X4-: invalid P-256 and valid x25519 entries (the library keeps x25519)"
  "false"
  (exitq `[]:(byte list)list` (ch_ks [p256_bad; x25519_ok]));;
rep "X4-: an empty list of shares is not X4" "false"
  (exitq `[]:(byte list)list` (ch_ks []));;
(* the second ClientHello after the HelloRetryRequest of RFC 8448 (group     *)
(* P-256)                                                                    *)
let hms = `[rfc8448_hrr_client_hello_1; rfc8448_hrr_hello_retry_request]`;;
let ch2 = ex_kat_val RFC8448_HRR_CLIENT_HELLO_2;;
let ch2_args = snd(strip_comb ch2);;
let ch2_exts = dest_list(rand(el 5 ch2_args));;
let ch2_with exts = list_mk_comb(`ClientHello`,
  [el 0 ch2_args; el 1 ch2_args; el 2 ch2_args; el 3 ch2_args;
   el 4 ch2_args; mk_exts exts]);;
let hrrP = `TlsPrims (H:tls_hashf) (SEAL:tls_sealf) (OPEN:tls_openf)
   (\g k. []) (\g (b:byte list). b) (\g k (p:byte list). [])
   (\g (b:byte list). T) (\key sc (c:byte list) (sg:byte list). F)`;;
let exit2 ch = evb (subst [hrrP,`P:tls_prims`; hms,`ms:(byte list)list`;
   ch,`ch:tls_client_hello`] `tls_exit_ch P ex_hrr_cfg ms ch`);;
rep "X5-: the RFC 8448 second ClientHello (one P-256 entry)" "false" (exit2
  ch2);;
rep "X5: second ClientHello without key_share" "true"
  (exit2 (ch2_with (drop_ext ch2_exts 0x33)));;
let ch2_ks entries = ch2_with (map (fun e -> if fst(dest_pair e) = w16 0x33
                                    then ks_ext entries else e) ch2_exts);;
rep "X5: second ClientHello with one x25519 entry (HRR group is P-256)" "true"
  (exit2 (ch2_ks [x25519_ok]));;
rep "X5-: second ClientHello with one P-256 entry (rebuilt)" "false"
  (exit2 (ch2_ks [p256_ok]));;
rep "X5-: second ClientHello with two entries (the library rejects it)" "false"
  (exit2 (ch2_ks [p256_ok; x25519_ok]));;

(* X12: the second ClientHello has no entry for the group of the            *)
(* HelloRetryRequest (P-256) that AWS-LC decodes (ptvP: 65 bytes that start  *)
(* with 4). The tests of X5 above had a verdict ptv that accepts everything. *)
let x12q ms ch = evb (subst [ptvP,`P:tls_prims`; ms,`ms:(byte list)list`;
   ch,`ch:tls_client_hello`] `tls_x12 P ex_hrr_cfg ms ch`);;
let exit2p ch = evb (subst [ptvP,`P:tls_prims`; hms,`ms:(byte list)list`;
   ch,`ch:tls_client_hello`] `tls_exit_ch P ex_hrr_cfg ms ch`);;
let p256_short = (0x17, 4 :: k 63) and p256_bad2 = (0x17, 5 :: k 64);;
rep "X12-: the RFC 8448 second ClientHello (one P-256 entry that decodes)"
  "false" (exit2p ch2);;
rep "X12: one P-256 entry that AWS-LC rejects (first byte 3)" "true"
  (exit2p (ch2_ks [p256_bad]));;
rep "X12: ... one P-256 entry of 64 bytes" "true"
  (exit2p (ch2_ks [p256_short]));;
rep "X12: ... two P-256 entries, both rejected" "true"
  (exit2p (ch2_ks [p256_bad; p256_bad2]));;
rep "X12: ... an x25519 entry that decodes and a P-256 one that does not"
  "true" (exit2p (ch2_ks [x25519_ok; p256_bad]));;
rep "X12-: ... two P-256 entries, one of them decodes" "false"
  (exit2p (ch2_ks [p256_bad; p256_ok]));;
rep "X12-: ... an x25519 entry and a P-256 one that decode" "false"
  (exit2p (ch2_ks [x25519_ok; p256_ok]));;
rep "X12: an empty list of entries" "true" (exit2p (ch2_ks []));;
rep "X12: no key_share extension (X5 as well)" "true"
  (exit2p (ch2_with (drop_ext ch2_exts 0x33)));;
rep "X12: one x25519 entry that decodes (X5 as well)" "true"
  (exit2p (ch2_ks [x25519_ok]));;
rep "X12 only: the entry for P-256 is rejected (tls_x5 does not hold)" "false"
  (evb (subst [hms,`ms:(byte list)list`;
               ch2_ks [p256_bad],`ch:tls_client_hello`] `tls_x5 ms ch`));;
(* the first ClientHello and the other lengths of the trace are not in X12 *)
rep "X12-: the first ClientHello (ms = []), a rejected P-256 entry only"
  "false" (x12q `[]:(byte list)list` (ch_ks [p256_bad]));;
rep "X12-: ... and an empty list of entries" "false"
  (x12q `[]:(byte list)list` (ch_ks []));;
rep "X12-: ms = [CH1] (a ClientHello that follows a ClientHello)" "false"
  (x12q `[rfc8448_hrr_client_hello_1]` (ch2_ks [p256_bad]));;
rep "X12-: three messages before the ClientHello" "false"
  (x12q `[rfc8448_hrr_client_hello_1; rfc8448_hrr_hello_retry_request;
          rfc8448_hrr_client_hello_2]` (ch2_ks [p256_bad]));;
rep "X12: ms = [CH1; HRR] with the rejected entry (the same, directly)"
  "true" (x12q hms (ch2_ks [p256_bad]));;

(* X12 and the legality of the group: a decoded entry for P-256 is not      *)
(* enough when P-256 is not in the supported_groups of the second hello     *)
(* (the library keeps the entry only for a curve whose slot is recorded) or *)
(* when the policy does not allow it. The extension data of the variants    *)
(* are registered with the decoder of the group lists.                      *)
let grp_ext gs =
  let n = 2 * length gs in
  let d = [n lsr 8; n land 255] @
          List.concat (map (fun g -> [g lsr 8; g land 255]) gs) in
  ignore(reg_dec `tls_get_named_group_list` (bl d)
           (mk_list(map w16 gs,`:int16`)));
  ext 0x0a d;;
let ch2_gs gs = ch2_with (map (fun e -> if fst(dest_pair e) = w16 0x0a
                                        then grp_ext gs else e) ch2_exts);;
let hcfg3 = `TlsCfg (tls_cfg_suites ex_hrr_cfg) [word 0x001d:int16]
  (tls_cfg_certs ex_hrr_cfg)`;;
let exit2pc cfg ch = evb (subst [ptvP,`P:tls_prims`; hms,`ms:(byte list)list`;
   cfg,`cfg:tls_cfg`; ch,`ch:tls_client_hello`] `tls_exit_ch P cfg ms ch`);;
let x12qc cfg ms ch = evb (subst [ptvP,`P:tls_prims`; ms,`ms:(byte list)list`;
   cfg,`cfg:tls_cfg`; ch,`ch:tls_client_hello`] `tls_x12 P cfg ms ch`);;
let x5q ms ch = evb (subst [ms,`ms:(byte list)list`; ch,`ch:tls_client_hello`]
   `tls_x5 ms ch`);;
rep "X12: P-256 entry that decodes, P-256 not in the supported_groups"
  "true" (exit2pc `ex_hrr_cfg` (ch2_gs [0x1d]));;
rep "X12 only: ... (tls_x12 holds, tls_x5 does not)" "true false"
  (x12qc `ex_hrr_cfg` hms (ch2_gs [0x1d]) ^ " " ^ x5q hms (ch2_gs [0x1d]));;
rep "X12-: ... P-256 in the supported_groups after x25519" "false"
  (exit2pc `ex_hrr_cfg` (ch2_gs [0x1d; 0x17]));;
rep "X12-: ... P-256 alone in the supported_groups" "false"
  (exit2pc `ex_hrr_cfg` (ch2_gs [0x17]));;
rep "X12: the entry decodes and P-256 is offered, the policy has x25519 only"
  "true" (exit2pc hcfg3 ch2);;
rep "X12: ... P-256 not offered, a policy with x25519 and P-256 (hcfg2)"
  "true" (exit2pc hcfg2 (ch2_gs [0x1d]));;
rep "X12-: ... P-256 offered, a policy with x25519 and P-256 (hcfg2)"
  "false" (exit2pc hcfg2 ch2);;

(* ---- 1.5 the library's decoder accepts what RFC 8446's does not           *)
(* ----------                                                                *)
print_string "--- 1.5 lenient ClientHello decoder\n";;
let DEC_U16 = REWRITE_RULE[] (MATCH_MP TLS_DECODES TLS_DECODES_GET_U16);;
let DEC_BYTES32 = REWRITE_RULE[I_THM]
  (MATCH_MP TLS_DECODES (SPEC `32` TLS_DECODES_GET_BYTES));;
let DEC_VEC_SID = MATCH_MP TLS_DECODES
  (MATCH_MP (SPECL [`1`;`0`;`32`] TLS_DECODES_GET_VECTOR)
            (ARITH_RULE `32 < 256 EXP 1`));;
let DEC_VEC_COMP0 = MATCH_MP TLS_DECODES
  (MATCH_MP (SPECL [`1`;`0`;`2 EXP 8 - 1`] TLS_DECODES_GET_VECTOR)
            (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`));;
let DEC_VEC_COMP1 = MATCH_MP TLS_DECODES
  (MATCH_MP (SPECL [`1`;`1`;`2 EXP 8 - 1`] TLS_DECODES_GET_VECTOR)
            (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`));;
let DEC_SUITES = BETA_RULE(MATCH_MP TLS_DECODES
  (MATCH_MP (SPECL [`2`;`2`;`2 EXP 16 - 2`] TLS_DECODES_GET_U16_LIST)
            (ARITH_RULE `2 EXP 16 - 2 < 256 EXP 2`)));;
let DEC_EXTS0 = MATCH_MP TLS_DECODES
  (MATCH_MP (SPECL [`0`;`2 EXP 16 - 1`] TLS_DECODES_GET_EXTENSIONS)
            (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`));;


let EMPTY_BOUNDED = prove
 (`tls_bounded 0 (2 EXP 8 - 1) []`,
  REWRITE_TAC[tls_bounded; LENGTH; ARITH]);;

let EMPTY_BOUNDED = prove
 (`tls_bounded 0 (2 EXP 8 - 1) []`,
  REWRITE_TAC[tls_bounded; LENGTH; ARITH]);;

let TLS_LENIENT_CH_NOCOMP = prove
 (`!v r s c es rest.
     LENGTH r = 32 /\ tls_bounded 0 32 s /\
     tls_bounded 2 (2 EXP 16 - 2) (tls_list tls_u16 c) /\
     tls_extensions_wf 0 (2 EXP 16 - 1) es
     ==> tls_get_client_hello_lenient
           (APPEND (tls_u16 v) (APPEND r (APPEND (tls_vector 1 s)
             (APPEND (tls_vector 2 (tls_list tls_u16 c))
               (APPEND (tls_vector 1 []) (APPEND (tls_extensions es) rest))))))
         = SOME(ClientHello v r s c [] (SOME es),rest)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_get_client_hello_lenient] THEN
  SUBGOAL_THEN `~(LENGTH(APPEND (tls_extensions es) (rest:byte list)) < 2)`
    ASSUME_TAC THENL
   [REWRITE_TAC[tls_extensions; LENGTH_APPEND; LENGTH_TLS_VECTOR] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEC_U16; DEC_BYTES32; DEC_VEC_SID; DEC_SUITES; DEC_VEC_COMP0;
               DEC_EXTS0; EMPTY_BOUNDED; tls_bind]);;

(* The 2.2 test: a CertificateVerify that is legal is a signature by the     *)
(* private key of the configured certificate whose chain was just sent.      *)

let TLS_EX_MEM = prove
 (`!(P:A->bool) l. EX P l ==> ?x. MEM x l /\ P x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; MEM] THEN
  ASM_MESON_TAC[]);;

let TLS_CV_OK_KEY_BOUND = prove
 (`!P cfg ms ss sg.
     tls_srv_cv_ok P cfg ms (ss,sg)
     ==> ?cert ch. MEM cert (tls_cfg_certs cfg) /\ tls_ms_ch ms = SOME ch /\
                   tls_opt_chain (tls_ms_cert ms) = tls_cert_chain cert /\
                   tls_cv_scheme_ok ss /\
                   tls_p_SIG P (tls_cert_key cert) ss
                     (tls_cv_content (tls_p_H P) (tls_ms_suite ms) ms) sg`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_cv_ok] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `tls_opt_all
   (\ch. EX (\cert. tls_opt_chain (tls_ms_cert ms) = tls_cert_chain cert /\
                    tls_cert_legal cfg ch cert ss /\
                    tls_p_SIG P (tls_cert_key cert) ss
                      (tls_cv_content (tls_p_H P) (tls_ms_suite ms) ms) sg)
            (tls_cfg_certs cfg))
   (tls_ms_ch ms)` THEN
  STRUCT_CASES_TAC(ISPEC `tls_ms_ch ms` (cases "option")) THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TLS_EX_MEM) THEN
  REWRITE_TAC[tls_cert_legal] THEN MESON_TAC[]);;
