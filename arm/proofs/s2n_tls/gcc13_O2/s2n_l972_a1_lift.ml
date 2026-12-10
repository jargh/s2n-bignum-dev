(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAIL L972 OF THE WRITE PASS OF s2n_negotiate_impl FOR THE             *)
(* HelloRetryRequest OF THE SERVER (the case A1 of s2n_l972_cases.ml: the    *)
(* entry of the table at the position is 18, the secrets of the type 0,      *)
(* nothing is derived): the label lemma S2N_IMW_L972_A1, proved from the     *)
(* glue theorem S2N_L972_GLUE0 (s2n_l972_glue_spec.ml) with the tactics of   *)
(* s2n_l972_lift_lib.ml, which s2n_l972_a0_lift.ml uses for the              *)
(* EncryptedExtensions, the Certificate and the CertificateVerify.           *)
(*                                                                           *)
(* The proof has the two goals of the lift of that case (the hypotheses of   *)
(* the glue from the invariant at the entry, and the invariant and the frame *)
(* of the lemma from the postcondition and the frame of the glue), with the  *)
(* steps that depend on the message replaced. The HelloRetryRequest is the   *)
(* second message of the trace, after the first ClientHello and before the   *)
(* second one: the trace has one message before it (the facts of the         *)
(* position, S2N_L972_A1_FACTS), no ServerHello and no Finished, and no      *)
(* HelloRetryRequest yet; with it appended the second message is a           *)
(* HelloRetryRequest and there is still no ServerHello (its decoding as a    *)
(* ServerHello has the random of the HelloRetryRequest). The bytes that the  *)
(* hashes have absorbed before it are the message_hash message of the first  *)
(* ClientHello (the transcript of a trace that has one), and the transcript  *)
(* update appends the message to them; the parts of the invariant that are   *)
(* conditional on a ServerHello in the trace stay vacuous, and the stored    *)
(* decoding of the message in flight (the ServerHello of the key exchange)   *)
(* is that of the HelloRetryRequest. The premise of the statement of         *)
(* S2N_IMW_L972_A1_STMT, that the message has no cookie extension, is not    *)
(* needed: the invariant of the entry state gives it (s2n_srv_fl_nc), so the *)
(* lemma is proved without it (S2N_IMW_L972_A1S) and the statement of the    *)
(* case file follows.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_lift_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* The HelloRetryRequest after the first ClientHello: the functions of the   *)
(* messages of the trace before and after it.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_L972H_LEN1_NE = prove
 (`!l:A list. LENGTH l = 1 ==> ~(l = [])`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `LENGTH ([]:A list) = 1` THEN REWRITE_TAC[LENGTH] THEN
  ARITH_TAC);;

(* a HelloRetryRequest is a ServerHello message *)
let S2N_L972H_HRR_HD = prove
 (`!m:byte list. tls_hello_retry_request m
                 ==> ~(m = []) /\ HD m = tls_msg_server_hello`,
  GEN_TAC THEN REWRITE_TAC[tls_hello_retry_request] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[tls_handshake; HD; NOT_CONS_NIL]);;

(* the decoding of the HelloRetryRequest as a ServerHello *)
let S2N_L972H_DEC = prove
 (`!m:byte list. tls_hello_retry_request m
     ==> ?sh. tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
              SOME sh /\ tls_sh_is_hrr sh`,
  GEN_TAC THEN REWRITE_TAC[TLS_HRR_EVAL; tls_sh_is_hrr] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `sh:tls_server_hello`
      ASSUME_TAC)
    (ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello
              (m:byte list)` (cases "option")) THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  DISCH_TAC THEN EXISTS_TAC `sh:tls_server_hello` THEN
  ASM_REWRITE_TAC[]);;

(* after the HelloRetryRequest no ServerHello has been sent *)
let S2N_L972H_SENT_SH_POST = prove
 (`!ms (m:byte list). tls_hello_retry_request m
                      ==> ~tls_sent_sh (APPEND ms [m])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC o
              MATCH_MP S2N_L972H_DEC) THEN
  ASM_REWRITE_TAC[TLS_SENT_SH_EVAL; tls_ms_sh; TLS_LAST_DEC_APPEND;
              tls_last_dec; tls_orelse; tls_opt_all]);;

(* before it: the trace is the first ClientHello *)
let S2N_L972H_CH1 = prove
 (`!ms:(byte list)list.
     LENGTH ms = 1 /\
     ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [])
     ==> ?ch. ms = [ch] /\ ~(ch = []) /\ HD ch = tls_msg_client_hello`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ms:(byte list)list` LENGTH_EQ_CONS) THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 = SUC 0`; LENGTH_EQ_NIL] THEN
  STRIP_TAC THEN
  EXISTS_TAC `h:byte list` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                  ms = [])` THEN
  ASM_REWRITE_TAC[FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_L972H_PRE = prove
 (`!ms:(byte list)list.
     LENGTH ms = 1 /\
     ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [])
     ==> ~tls_sent_sh ms /\ ~tls_has_hrr ms`,
  GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    X_CHOOSE_THEN `ch:byte list` STRIP_ASSUME_TAC
      (MATCH_MP S2N_L972H_CH1 th)) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `tls_dec_typed tls_msg_server_hello tls_get_server_hello
                   (ch:byte list) = NONE` ASSUME_TAC THENL
     [MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN
      ASM_REWRITE_TAC[tls_msg_client_hello; tls_msg_server_hello] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[TLS_SENT_SH_EVAL; tls_ms_sh; tls_last_dec; tls_orelse;
                    tls_opt_all];
    ASM_REWRITE_TAC[tls_has_hrr; LENGTH] THEN ARITH_TAC]);;

(* after it: the second message of the trace is the HelloRetryRequest *)
let S2N_L972H_HAS_HRR_POST = prove
 (`!ms (m:byte list).
     LENGTH ms = 1 /\ tls_hello_retry_request m
     ==> tls_has_hrr (APPEND ms [m])`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_has_hrr; LENGTH_APPEND; EL_APPEND; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EL; HD] THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972H_NFIN_POST = prove
 (`!ms (m:byte list).
     tls_hello_retry_request m
     ==> tls_nfin (APPEND ms [m]) = tls_nfin ms`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_L972H_HRR_HD) THEN
  REWRITE_TAC[S2N_HFR_NFIN_APPEND] THEN
  ASM_REWRITE_TAC[tls_msg_server_hello; tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[ADD_0]);;

(* the secrets type and the keys of the HelloRetryRequest (the entry 18) *)
let S2N_L972H_STYPE0 = prove
 (`!x eds. x = 18
           ==> 0 = s2n_tsu_stype_gcc13_O2 x eds /\ ~(x = CLIENT_FINISHED)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN
  DISCH_THEN SUBST1_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_L972H_KEYS0 = prove
 (`!x early md. x = 18
      ==> s2n_server_key_schedule_keys_gcc13_O2 x early md = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_server_key_schedule_keys_gcc13_O2] THEN
  DISCH_THEN SUBST1_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_L972H_MT_NE = prove
 (`!x:num. x = 18
      ==> ~(x = 0) /\ ~(x = 1) /\ ~(x = 11) /\ ~(x = 13) /\ ~(x = 14) /\
          ~(x = 15) /\ ~(x = 16) /\ ~(x = 19)`,
  GEN_TAC THEN ARITH_TAC);;

(* the fields of the connection and the position after the message: the      *)
(* variant of S2N_L972_FIELDS for the HelloRetryRequest (no ServerHello is   *)
(* in the trace before or after it)                                          *)
let s2n_l972h_fields_stmt =
 `!(conn:int64) (tr:tls_ev list) (m:byte list) (s:armstate) (s':armstate).
     s2n_srv_fields_in conn tr s /\
     s2n_srv_fl_pos conn tr [EvMsg F m] s /\
     ~(m = []) /\
     (tls_sent_sh (APPEND (tls_ev_msgs tr) [m]) <=>
      tls_sent_sh (tls_ev_msgs tr)) /\
     (let t = val(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s)
      and mn = val(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s) in
      mn + 1 < LENGTH (tls13_handshake_gcc13_O2 t)) /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__mode))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__mode))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__negotiate_in_use))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__negotiate_in_use))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__actual_protocol_version))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__actual_protocol_version))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s' =
     word(val(read (memory :> bytes32 (word_add conn
            (word s2n_connection__handshake__message_number))) s) + 1)
     ==> s2n_srv_fields_in conn (APPEND tr [EvMsg F m]) s' /\
         s2n_srv_pos_ok conn s'`;;

let S2N_L972H_FIELDS = prove(s2n_l972h_fields_stmt,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; s2n_srv_fl_pos; s2n_srv_fl_nc;
              s2n_srv_pos_ok; LET_DEF; LET_END_DEF; NOT_CONS_NIL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ABBREV_TAC `sm0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s)` THEN
  ABBREV_TAC `t0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__handshake_type))) s)` THEN
  ABBREV_TAC `mn0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__message_number))) s)` THEN
  SUBGOAL_THEN `sm0 = 2` ASSUME_TAC THENL
   [ASM_CASES_TAC `sm0 = 2` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in not (is_imp c) &&
      can (find_term (fun t -> t = `APPEND tr [EvMsg F m]`)) c &&
      can (find_term (fun t -> t = `s2n_rel_progress`)) c)) THEN
    ASM_REWRITE_TAC[s2n_rel_progress; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `sm0 = 2` then MP_TAC th
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th ->
      concl th = `t0 = 35 \/ t0 = 51`)) THEN
    REWRITE_TAC[S2N_HFR_LEN_35; S2N_HFR_LEN_51] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s):int32 =
                word 2` ASSUME_TAC THENL
   [MP_TAC(ISPEC `(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s):int32`
            WORD_VAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word (mn0 + 1):int32) = mn0 + 1` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `mn0 + 1 < LENGTH (tls13_handshake_gcc13_O2 t0)` THEN
    UNDISCH_TAC `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__message_number))) s' =
                word (mn0 + 1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
  REWRITE_TAC[ASSUME `(tls_sent_sh (APPEND (tls_ev_msgs tr) [m:byte list]) <=>
                       tls_sent_sh (tls_ev_msgs tr))`] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `mn0 + 1 < LENGTH (tls13_handshake_gcc13_O2 t0)` THEN
    UNDISCH_TAC `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` THEN ARITH_TAC;
    UNDISCH_TAC `s2n_rel_progress sm0 t0 (mn0 + 1)
                   (APPEND tr [EvMsg F m])` THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ARITH_TAC]);;

(* the secrets of the drivers' invariant after the HelloRetryRequest: no     *)
(* ServerHello and no Finished in the trace before and after, so that only   *)
(* the extract secret type (0) is read                                       *)
let S2N_L972H_SECRETS_KEEP = prove
 (`!P (conn:int64) ss (ms:(byte list)list) (ms':(byte list)list)
    (s:armstate) (s':armstate).
     tls_nfin ms = 0 /\ tls_nfin ms' = 0 /\
     ~tls_sent_sh ms /\ ~tls_sent_sh ms' /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__secrets__extract_secret_type))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__secrets__extract_secret_type))) s /\
     s2n_drv_secrets P conn ss ms s
     ==> s2n_drv_secrets P conn ss ms' s'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  UNDISCH_TAC `s2n_drv_secrets P conn ss ms s` THEN
  REWRITE_TAC[s2n_drv_secrets; s2n_int_secrets; s2n_rel_secrets; LET_DEF;
              LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; ARITH_RULE `~(0 = 2)`;
                  ARITH_RULE `~(0 = 1)`; ARITH_RULE `~(2 = 0)`;
                  ARITH_RULE `0 < 2`]);;

(* ------------------------------------------------------------------------- *)
(* The steps of the lift that depend on the message: the facts of the entry  *)
(* state (the position in the tables, the kind of the message), the closers  *)
(* of the entry goal (the secrets type and the keys of the entry 18, the     *)
(* bytes absorbed), the facts of the final state (the trace, the decoding of *)
(* the message in flight, the fields, the hashes, the secrets) and the       *)
(* dispatcher of the atoms of the invariant.                                 *)
(* ------------------------------------------------------------------------- *)

let l972h_derive_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972h_derive: no assumption " ^ name) in
  let step name f = try f () with Failure s ->
    failwith ("l972h_derive " ^ name ^ ": " ^ s) in
  let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
  let sm2 = MP (SPEC `sm:int32` S2N_L972_VAL2) smw in
  let htw = fnd "htype" (fun c -> c = `htype = word t0:int32`) in
  let mnw = fnd "mn" (fun c -> c = `mn = word m0:int32`) in
  let fields = step "fields" (fun () ->
    CONJUNCTS (MP (fnd "fields" (fun c -> is_imp c &&
         lhand c = `val (sm:int32) = 2` &&
         can (find_term (fun x -> x = `35`)) c)) sm2)) in
  let tdisj = el 0 fields and lt = el 4 fields in
  let entry = step "entry" (fun () ->
    REWRITE_RULE [s2n_l972_entry; GSYM htw; GSYM mnw]
      (fnd "entry" (fun c -> is_eq c &&
         lhand c = `s2n_l972_entry t0 m0` && rand c = `18`))) in
  let prog0 = fnd "prog0" (fun c -> c = `s2n_rel_progress (val (sm:int32))
     (val (htype:int32)) (val (mn:int32)) (tr:tls_ev list)`) in
  let flpos_full = step "flpos" (fun () ->
    REWRITE_RULE [NOT_CONS_NIL]
      (fnd "flpos" (fun c -> is_imp c &&
         lhand c = `~([EvMsg F (m:byte list)] = [])`))) in
  (* D1b-xv: the position fact comes with the clause of the flight (s2n_srv_
     fl_nc), the message without a cookie when it is a HelloRetryRequest *)
  let flpos,flnc =
    if is_conj (concl flpos_full)
    then CONJUNCT1 flpos_full, [CONJUNCT2 flpos_full]
    else flpos_full, [] in
  let prog0' = REWRITE_RULE [sm2] prog0 and flpos' = REWRITE_RULE [sm2] flpos
    in
  let mapev = fnd "mapev" (fun c -> c = `MAP tls_ev_event (APPEND tr
     [EvMsg F (m:byte list)]) = MAP SOME (rs:tls_server_record_event list)`) in
  let facts = step "A1_FACTS" (fun () ->
    MP (SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
               `m:byte list`; `rs:tls_server_record_event list`]
         S2N_L972_A1_FACTS)
       (CONJ tdisj (CONJ lt (CONJ entry (CONJ mapev (CONJ prog0' flpos'))))))
         in
  let fs = CONJUNCTS facts in
  let len1 = el 2 fs in
  let msgsne1 = MP (ISPEC `tls_ev_msgs (tr:tls_ev list)` S2N_L972H_LEN1_NE)
    len1 in
  let nfin = el 3 fs in
  let nfin2 = MP (SPEC `tls_nfin (tls_ev_msgs (tr:tls_ev list))`
    (ARITH_RULE `!x. x = 0 ==> ~(x = 2)`)) nfin in
  let msgsne = SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE in
  let msgsne2 = REWRITE_RULE[tls_ev_msgs] (SPECL [`tr:tls_ev list`; `m:byte
    list`] S2N_L972_MSGS_NE2) in
  ignore msgsne2;
  MAP_EVERY ASSUME_TAC (sm2 :: fields @ [entry; prog0'; flpos'] @ flnc @ fs @
    [msgsne1; nfin2; msgsne]) (asl,w);;
let l972h_ch_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972h_ch: no assumption " ^ name) in
  let th = SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
                  `m:byte list`; `rs:tls_server_record_event list`]
                 S2N_L972_A1_FACTS in
  let ante = fst (dest_imp (concl th)) in
  let ths = map (fun c ->
    snd (find (fun (_,t) -> concl t = c) asl)) (conjuncts ante) in
  let facts = MP th (end_itlist CONJ ths) in
  let chne = el 4 (CONJUNCTS facts) in
  let chne2 = MP (SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_CH_NE) chne
    in
  let imp34 = fnd "actual34" (fun c -> is_imp c && rand c = `actual = word
    34:byte` &&
    can (find_term (fun x -> is_const x && fst (dest_const x) = "FILTER")) c)
      in
  let a34 = MP imp34 chne2 in
  MAP_EVERY ASSUME_TAC [chne; chne2; a34] (asl,w);;
let l972h_mt_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972h_mt: no assumption " ^ name) in
  let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
  let entry = fnd "entry" (fun c -> is_eq c &&
    (try lhs c = `EL (val (mn:int32)) (tls13_handshake_row_gcc13_O2 (val
      (htype:int32)))`
     with Failure _ -> false)) in
  let mtt smt =
    let c = `s2n_conn_message_type_gcc13_O2` in
    mk_comb(mk_comb(mk_comb(mk_comb(c,smt),`hs12:num`),
      `val (htype:int32)`),`val (mn:int32)`) in
  let mk smt =
    let g = mk_eq(mtt smt,`18`) in
    let th = TAC_PROOF((asl,g), REWRITE_TAC[s2n_conn_message_type_gcc13_O2;
      smw] THEN
                       ACCEPT_TAC entry) in
    th :: CONJUNCTS (MATCH_MP S2N_L972H_MT_NE th) in
  MAP_EVERY ASSUME_TAC (mk `sm:int32` @ mk `word 2:int32`) (asl,w);;

let l972h_cl_len : tactic =
  W(fun (asl,w) ->
    if not (can (find_term (fun x -> is_const x && fst(dest_const x) =
                              "s2n_absorbed")) w) then NO_TAC
    else
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN
    (COND_CASES_TAC THENL
     [MATCH_MP_TAC S2N_L972_ABS_LEN THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32; LENGTH] THEN ARITH_TAC]));;
let l972h_cl_bss : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
    let upd = fnd (fun c -> c = `s2n_conn_hash_updated_gcc13_O2 (rq:num->byte)
                                  (val (alg:int32))`) in
    let msgsne = fnd (fun c -> c = `~(tls_ev_msgs (tr:tls_ev list) = [])`) in
    (REWRITE_TAC[upd; msgsne; TLS_EV_MSGS_APPEND_MSG] THEN
     MATCH_MP_TAC S2N_L972_BSS_EQ THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       DISJ2_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC])
    (asl,w);;
(* the secrets type of the message type of the entry (18) *)
let l972h_cl_stype : tactic =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && rand c = `18` &&
       can (find_term (fun x -> x = `sm:int32`)) c &&
       can (find_term (fun x -> is_const x &&
              fst(dest_const x) = "s2n_conn_message_type_gcc13_O2")) c
    then ACCEPT_TAC (CONJUNCT1 (SPEC `val (eds:int32)`
                          (MATCH_MP S2N_L972H_STYPE0 th)))
         THEN NO_TAC
    else NO_TAC);;
let l972h_ks_keys_tac : tactic =
  MATCH_MP_TAC S2N_L972H_KEYS0 THEN FIRST_ASSUM ACCEPT_TAC;;
let l972h_ks_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; l972h_ks_keys_tac; hfr_cl_cmode;
      l972x_entry_close_base]);;
let l972h_close_hyp : tactic = TRY DISCH_TAC THEN REPEAT CONJ_TAC THEN
  l972h_ks_close;;
let l972h_cl_ks_ch : tactic =
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`rt:int64`; `sp:int64`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "nv")) THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL; MAP] th)))
      THEN
  MP_TAC hfr_wsth_ch THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN l972h_close_hyp; ALL_TAC] THEN
  hfr_conn_ne THEN
  CONJ_TAC THENL [hfr_ch_pre; CONJ_TAC] THENL [l972_ch_post; hfr_ch_frame];;
let l972h_cl_h4 : tactic =
  fun (asl,w) ->
    let (vs,b) = strip_forall w in
    let hd = hfr_head_name b in
    if hd = "s2n_key_schedule_contract_gcc13_O2" then
      l972h_cl_ks_ch (asl,w)
    else if hd = "s2n_hfr_pa" then hfr_cl_pa_refl (asl,w)
    else if hd = "s2n_key_schedule_update_kept_gcc13_O2" then
      (if vs = [] then l972x_cl_kept S2N_HFR_FRAME_BYTES_R4 (asl,w)
       else l972x_cl_kept3 S2N_HFR_FRAME_BYTES_R4 (asl,w))
    else if vs <> [] && is_imp b then begin
      let (a,_) = dest_imp b in
      if hfr_head_name a = "s2n_handshake_hashes_frame_gcc13_O2" then
        (if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_handshake_hashes_ctxs_gcc13_O2")) a
         then hfr_cl_pa_tu (asl,w) else hfr_cl_pa_su (asl,w))
      else l972x_cl_kept2 S2N_HFR_FRAME_BYTES_R6 (asl,w)
    end
    else failwith "l972h_cl_h4";;
let l972h_entry_close : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         l972_cl_aligned THEN NO_TAC;
         l972_cl_sp;
         l972h_cl_stype;
         l972h_cl_h4 THEN NO_TAC;
         l972h_cl_bss THEN NO_TAC;
         l972h_cl_len THEN NO_TAC;
         l972_cl_est THEN NO_TAC;
         l972_cl_bit8 THEN NO_TAC;
         l972_cl_sk THEN NO_TAC;
         l972x_entry_close_base];;

let l972h_facts2_tac : tactic = fun (asl,w) ->
  let th = SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
                  `m:byte list`; `rs:tls_server_record_event list`]
                 S2N_L972_A1_FACTS in
  let ante = fst (dest_imp (concl th)) in
  let ths = map (fun c ->
    snd (find (fun (_,t) -> concl t = c) asl)) (conjuncts ante) in
  let facts = MP th (end_itlist CONJ ths) in
  MAP_EVERY ASSUME_TAC (CONJUNCTS facts) (asl,w);;
(* the trace facts of the HelloRetryRequest: before it the trace is the first
   ClientHello (no ServerHello sent, no HelloRetryRequest yet), after it no
   ServerHello either, the HelloRetryRequest is the second message, and no
   Finished is added *)
let l972h_trace_facts_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972h_trace_facts: no assumption " ^ name) in
  let hrr = fnd "hrr" (fun c -> c = `tls_hello_retry_request (m:byte list)`) in
  let len1 = fnd "len1" (fun c ->
    c = `LENGTH (tls_ev_msgs (tr:tls_ev list)) = 1`) in
  let chne = fnd "ch" (fun c ->
    c = `~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
            (tls_ev_msgs (tr:tls_ev list)) = [])`) in
  let nf0 = fnd "nfin0" (fun c ->
    c = `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0`) in
  let ms = `tls_ev_msgs (tr:tls_ev list)` and mm = `m:byte list` in
  let pre = CONJUNCTS (MP (SPEC ms S2N_L972H_PRE) (CONJ len1 chne)) in
  let p_sent = MP (SPECL [ms; mm] S2N_L972H_SENT_SH_POST) hrr in
  let p_hrr = MP (SPECL [ms; mm] S2N_L972H_HAS_HRR_POST) (CONJ len1 hrr) in
  let p_nfin = REWRITE_RULE [nf0] (MP (SPECL [ms; mm] S2N_L972H_NFIN_POST) hrr)
    in
  let rw th = INST [`false`,`r:bool`] (REWRITE_RULE[GSYM
    TLS_EV_MSGS_APPEND_MSG] th) in
  MAP_EVERY ASSUME_TAC (pre @ map rw [p_sent; p_hrr; p_nfin]) (asl,w);;

(* the decoding of the HelloRetryRequest in flight as a ServerHello *)
let l972h_dec_tac : tactic = fun (asl,w) ->
  let hrr = l972_fnd asl `tls_hello_retry_request (m:byte list)` in
  X_CHOOSE_THEN `shh:tls_server_hello` STRIP_ASSUME_TAC
    (MATCH_MP S2N_L972H_DEC hrr) (asl,w);;

let l972h_tfacts_of (asl:(string*thm) list) : thm list =
  let tms =
   [`~tls_sent_sh (tls_ev_msgs (tr:tls_ev list))`;
    `~tls_has_hrr (tls_ev_msgs (tr:tls_ev list))`;
    `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0`;
    `~tls_sent_sh (tls_ev_msgs (APPEND tr [EvMsg false (m:byte list)]))`;
    `tls_has_hrr (tls_ev_msgs (APPEND tr [EvMsg false (m:byte list)]))`;
    `tls_nfin (tls_ev_msgs (APPEND tr [EvMsg false (m:byte list)])) = 0`] in
  mapfilter (fun c -> l972_fnd asl c) tms;;

let l972h_dec_rules (asl:(string*thm) list) : thm list =
  let nil = ISPECL [`tls_msg_server_hello`; `tls_get_server_hello`]
              TLS_DEC_TYPED_NIL in
  let dec = l972_fnd asl `tls_dec_typed tls_msg_server_hello
              tls_get_server_hello (m:byte list) = SOME shh` in
  let ishrr = l972_fnd asl `tls_sh_is_hrr shh` in
  [nil; dec; ishrr; tls_opt_all];;
(* the facts of the entry state that depend on the ServerHello of the trace
   (none sent): the conditions replaced, the facts that become trivial
   dropped *)
let l972h_tf_norm_tac : tactic = fun (asl,w) ->
  let tf = l972h_tfacts_of asl in
  let isr th = exists (fun r -> concl r = concl th) tf in
  let sel = filter (fun (_,th) ->
    let c = concl th in
    not (isr th) && not (is_forall c) &&
    can (find_term (fun x -> is_const x && fst(dest_const x) = "tls_sent_sh"))
      c) asl in
  let ths = mapfilter (fun (_,th) ->
    let th' = REWRITE_RULE (tf @ hfr_arith_lite) th in
    if concl th' = concl th || concl th' = `T` then failwith "same" else th')
    sel in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

let l972h_fields_facts_tac (flem:thm) : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let sm_eq = snd (find (fun (_,t) -> concl t = `sm = word 2:int32`) asl) in
  let hrr = l972_fnd asl `tls_hello_retry_request (m:byte list)` in
  let sent0 = l972_fnd asl `~tls_sent_sh (tls_ev_msgs (tr:tls_ev list))` in
  let sent1 = MP (SPECL [`tls_ev_msgs (tr:tls_ev list)`; `m:byte list`]
                    S2N_L972H_SENT_SH_POST) hrr in
  let hdne = TAC_PROOF((asl, `(tls_sent_sh (APPEND (tls_ev_msgs (tr:tls_ev
      list)) [m:byte list]) <=> tls_sent_sh (tls_ev_msgs tr))`),
    MP_TAC sent0 THEN MP_TAC sent1 THEN CONV_TAC TAUT) in
  let th = SPECL [`conn:int64`; `tr:tls_ev list`; `m:byte list`;
                  `s:armstate`; `s':armstate`] S2N_L972H_FIELDS in
  let (ant,_) = dest_imp (concl th) in
  let prove_c c =
    if c = concl hdne then hdne else
    if hfr_has_head "s2n_srv_fl_pos" (ASSUME c) then
      TAC_PROOF((asl,c),
        REWRITE_TAC[s2n_srv_fl_pos; s2n_srv_fl_nc; LET_DEF; LET_END_DEF] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC (geqs @ [sm_eq; S2N_L972_VAL_WORD2; NOT_CONS_NIL]) THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
    else
    TAC_PROOF((asl,c),
      REWRITE_TAC (hfr_inv_defs @ geqs @ [WORD_ADD_0]) THEN
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_cl_imp;
             (l972a_keep_iter_tac flem THEN
              (fun (asl',w') ->
                 GEN_REWRITE_TAC DEPTH_CONV (hfr_geqs asl') (asl',w')) THEN
              FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC])]) in
  let ths = map prove_c (conjuncts ant) in
  let conc = MP th (end_itlist CONJ ths) in
  let conc' = REWRITE_RULE (hfr_inv_mid_defs @ [APPEND_NIL; ALL]) conc in
  MAP_EVERY ASSUME_TAC (CONJUNCTS conc @ hfr_conjs conc') (asl,w);;
let l972h_hashes_facts_gen_tac (extra:thm list) (flem:thm) (facts:thm list)
   : tactic = fun (asl,w) ->
  let th = l972_hash_inst_tm in
  let (ant,_) = dest_imp (concl th) in
  let keyed = l972_keyed_final_thm flem asl in
  let eqm = snd (find (fun (_,t) ->
    concl t = `read (memory :> bytes(ka,kl)) s' = m'`) asl) in
  let prims = snd (find (fun (_,t) ->
    concl t = `P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`) asl) in
  let qr = snd (find (fun (_,t) ->
    hfr_has_head "s2n_hfr_fin_hashes" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let valalg = snd (find (fun (_,t) ->
    concl t = `val (alg:int32) = tls_suite_prf cst`) asl) in
  let hrr = l972_fnd asl `tls_hello_retry_request (m:byte list)` in
  let len1 = l972_fnd asl `LENGTH (tls_ev_msgs (tr:tls_ev list)) = 1` in
  let prove_c c =
    let tac =
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);
        (* the message is the HelloRetryRequest after the first hello *)
        (DISJ2_TAC THEN CONJ_TAC THENL [ACCEPT_TAC len1; ACCEPT_TAC hrr]);
        (* the lists of the required algorithms *)
        (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
         REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC;
                (l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC);
                (l972a_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC)]);
        (REWRITE_TAC[ALL; valalg] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
         REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
        (* reads that the call keeps *)
        (l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);
        (l972a_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC);
        (l972a_keep_dec0 flem THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
         FIRST_ASSUM ACCEPT_TAC);
        (* the representation after the call *)
        (MP_TAC qr THEN
         REWRITE_TAC ([S2N_ABSORBED_RECV; prims; s2n_prims_of; tls_p_H] @
                      extra) THEN NO_TAC);
        (* the keyed state *)
        (REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
         CONV_TAC(DEPTH_CONV BETA_CONV) THEN
         REWRITE_TAC[eqm] THEN ACCEPT_TAC keyed)] in
    try TAC_PROOF((asl,c), tac)
    with Failure m ->
      (if !l972_hashes_dbg then
         Printf.printf "@@ premise not proved: %s\n%!"
           (let t = flat_str (string_of_term c) in
            String.sub t 0 (min 400 (String.length t))));
      failwith "l972h_hashes_facts_tac" in
  let ths = map prove_c (conjuncts ant) in
  let conc = MP th (end_itlist CONJ ths) in
  let app = SPECL [`tr:tls_ev list`; `F`; `m:byte list`]
              TLS_EV_MSGS_APPEND_MSG in
  let conc1 = REWRITE_RULE [GSYM app; s2n_int_hashes; LET_DEF; LET_END_DEF;
                            APPEND_NIL; tls_ev_msgs; ALL] conc in
  let conc' = REWRITE_RULE (facts @ hfr_arith_lite @ [s2n_fl_msg]) conc1 in
  MAP_EVERY ASSUME_TAC (REWRITE_RULE [GSYM app] conc :: hfr_conjs conc')
    (asl,w);;

let l972h_hashes_facts_tac (flem:thm) (facts:thm list) : tactic =
  l972h_hashes_facts_gen_tac [] flem facts;;
let l972h_kex_facts_tac : tactic = fun (asl,w) ->
  let rules = l972h_dec_rules asl @ [s2n_fl_msg; NOT_CONS_NIL; PAIR_EQ] @
    l972h_tfacts_of asl in
  let sel = filter (fun (_,th) ->
    let c = concl th in
    can (find_term (fun x -> is_const x && fst(dest_const x) =
      "tls_dec_typed")) c &&
    not (can (find_term (fun x -> x = `s':armstate`)) c)) asl in
  let ths = mapfilter (fun (_,th) ->
    let th' = REWRITE_RULE rules th in
    if concl th' = concl th then failwith "same" else th') sel in
  MAP_EVERY ASSUME_TAC (List.concat (map hfr_conjs ths)) (asl,w);;
(* the secrets atom after the HelloRetryRequest *)
let l972h_cl_secrets : tactic = fun (asl,w) ->
  let flem = S2N_L972_FRAME_BYTES_R2 in
  let tf = l972h_tfacts_of asl in
  let lem = ISPECL [`P:tls_prims`; `conn:int64`; `ss:byte list`;
    `tls_ev_msgs (tr:tls_ev list)`;
    `tls_ev_msgs (APPEND tr [EvMsg F (m:byte list)])`; `s:armstate`;
    `s':armstate`] S2N_L972H_SECRETS_KEEP in
  let (ant,_) = dest_imp (concl lem) in
  let prove_c c =
    TAC_PROOF((asl,c),
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        (REWRITE_TAC tf THEN NO_TAC);
        (l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC)]) in
  let ths = map prove_c (conjuncts ant) in
  ACCEPT_TAC (MP lem (end_itlist CONJ ths)) (asl,w);;
let l972h_hyb_close (pre:tactic) : tactic = fun (asl,w) ->
  let tf = l972h_tfacts_of asl @ l972h_dec_rules asl in
  (pre THEN REWRITE_TAC l972_hyb_defs THEN REPEAT CONJ_TAC THEN
   FIRST [l972_cl_rel_secrets;
          l972a_atom_all S2N_L972_FRAME_BYTES_R2 tf]) (asl,w);;
let l972h_atom_tac : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    l972_guard ["tls_inv_abs"] l972_cl_inv_abs;
    l972_guard ["tls_head_ok"] l972_cl_head;
    (REWRITE_TAC[distinctness "list"] THEN NO_TAC);
    (REWRITE_TAC[S2N_SRV_FL_POS_NIL] THEN NO_TAC);
    (REWRITE_TAC[s2n_srv_io_ro; tls_g_fl; LET_DEF; LET_END_DEF;
                 distinctness "list"] THEN NO_TAC);
    l972_guard ["s2n_srv_io_state"] (l972_cl_iost THEN NO_TAC);
    l972_guard ["s2n_srv_out"] (l972_cl_out THEN NO_TAC);
    l972_guard ["s2n_int_bufs"] (l972_cl_bufs THEN NO_TAC);
    l972_guard ["s2n_int_hio"] (l972_cl_hio THEN NO_TAC);
    l972_guard ["s2n_int_out"] (l972_cl_int_out THEN NO_TAC);
    l972_guard ["s2n_drv_secrets"] l972h_cl_secrets;
    l972_guard ["s2n_rel_rec"; "s2n_int_misc"; "s2n_int_aead"; "s2n_int_kex"]
      (l972h_hyb_close ALL_TAC)];;

(* ------------------------------------------------------------------------- *)
(* The lift: the entry goal and the goal after the call, and the lemma.      *)
(* ------------------------------------------------------------------------- *)

let l972h_set_entry : tactic = fun g ->
  hfr_frame_states := (`u0:armstate`,`u1:armstate`);
  hfr_blk_extra := [];
  ALL_TAC g;;

let l972h_set_after : tactic = fun g ->
  hfr_frame_states := (`s:armstate`,`s':armstate`);
  hfr_blk_extra := [];
  ALL_TAC g;;

let l972h_entry_prep : tactic =
  l972_named "e_start" (hfr_entry_start_tac) THEN
  l972_named "e_facts" (l972_facts_tac) THEN
  l972_named "e_prims" (hfr_prims_tac) THEN
  l972_named "e_env" (hfr_env_tac) THEN
  l972_named "e_flags" (hfr_flags_tac) THEN
  l972_named "e_ghostvals" (hfr_ghostvals_tac) THEN
  l972_named "e_abs_unfold" (l972_abs_unfold_tac) THEN
  l972_named "e_derive" (l972h_derive_tac) THEN
  l972_named "e_nfin2" (hfr_nfin2_tac) THEN
  l972_named "e_split1" (hfr_split_tac) THEN
  l972_named "e_resolve1" (hfr_resolve_tac) THEN
  l972_named "e_split2" (hfr_split_tac) THEN
  l972_named "e_msgsne" ((MAP_EVERY ASSUME_TAC
      [SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE;
       SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE2])) THEN
  l972_named "e_resolve2" (hfr_resolve_tac) THEN
  l972_named "e_split3" (hfr_split_tac) THEN
  l972_named "e_resolve3" (hfr_resolve_tac) THEN
  l972_named "e_split4" (hfr_split_tac) THEN
  l972_named "e_regs" (l972_regs_tac) THEN
  l972_named "e_misc" (hfr_misc_tac) THEN
  l972_named "e_out_facts" (l972_out_facts_tac) THEN
  l972_named "e_obnz" (l972_obnz_tac) THEN
  l972_named "e_split5" (hfr_split_tac) THEN
  l972_named "e_resolve4" (hfr_resolve_tac) THEN
  l972_named "e_split6" (hfr_split_tac) THEN
  l972_named "e_nest_norm" (l972_nest_norm_tac) THEN
  l972_named "e_geq" (hfr_geq_norm_asl_tac) THEN
  l972_named "e_blocks" (l972_blocks_tac) THEN
  l972_named "e_carve" (l972_carve_tac) THEN
  l972_named "e_pairwise" (hfr_pairwise_tac) THEN
  l972_named "e_block_fixed" (hfr_block_fixed_tac) THEN
  l972_named "e_stuffer" (l972_stuffer_tac) THEN
  l972_named "e_bounds" (l972_bounds_tac) THEN
  l972_named "e_ch" (l972h_ch_tac) THEN
  l972_named "e_bit8" (l972_bit8_tac) THEN
  l972_named "e_upd" (l972_upd_tac) THEN
  l972_named "e_trace" (l972_trace_tac) THEN
  l972_named "e_bounds7" (l972_bounds7_tac) THEN
  l972_named "e_mt" (l972h_mt_tac) THEN
  l972_named "e_secrets" (l972_secrets_tac) THEN
  l972_named "e_cipher" (l972x_cipher_tac);;

let l972h_entry_tac : tactic =
  l972h_set_entry THEN l972h_entry_prep THEN
  l972_named "e_conj" (CONV_TAC(DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC)
    THEN
  l972_named "e_close" l972h_entry_close;;

let l972h_after_prep : tactic =
  l972_named "a_after_start" (l972_after_start_tac) THEN
  l972_named "a_facts" (l972_facts_tac) THEN
  l972_named "a_prims" (hfr_prims_tac) THEN
  l972_named "a_env" (hfr_env_tac) THEN
  l972_named "a_flags" (hfr_flags_tac) THEN
  l972_named "a_ghostvals" (hfr_ghostvals_tac) THEN
  l972_named "a_abs_unfold" (l972_abs_unfold_tac) THEN
  l972_named "a_derive" (l972h_derive_tac) THEN
  l972_named "a_nfin2" (hfr_nfin2_tac) THEN
  l972_named "a_split1" (hfr_split_tac) THEN
  l972_named "a_resolve1" (hfr_resolve_tac) THEN
  l972_named "a_split2" (hfr_split_tac) THEN
  l972_named "a_msgsne" ((MAP_EVERY ASSUME_TAC
      [SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE;
       SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE2])) THEN
  l972_named "a_resolve2" (hfr_resolve_tac) THEN
  l972_named "a_split3" (hfr_split_tac) THEN
  l972_named "a_resolve3" (hfr_resolve_tac) THEN
  l972_named "a_split4" (hfr_split_tac) THEN
  l972_named "a_regs" (l972_regs_tac) THEN
  l972_named "a_misc" (hfr_misc_tac) THEN
  l972_named "a_out_facts" (l972_out_facts_tac) THEN
  l972_named "a_obnz" (l972_obnz_tac) THEN
  l972_named "a_split5" (hfr_split_tac) THEN
  l972_named "a_resolve4" (hfr_resolve_tac) THEN
  l972_named "a_split6" (hfr_split_tac) THEN
  l972_named "a_nest_norm" (l972_nest_norm_tac) THEN
  l972_named "a_geq" (hfr_geq_norm_asl_tac) THEN
  l972_named "a_blocks" (l972_blocks_tac) THEN
  l972_named "a_carve" (l972_carve_tac) THEN
  l972_named "a_pairwise" (hfr_pairwise_tac) THEN
  l972_named "a_block_fixed" (hfr_block_fixed_tac) THEN
  l972_named "a_stuffer" (l972_stuffer_tac) THEN
  l972_named "a_bounds" (l972_bounds_tac) THEN
  l972_named "a_ch" (l972h_ch_tac) THEN
  l972_named "a_bit8" (l972_bit8_tac) THEN
  l972_named "a_upd" (l972_upd_tac) THEN
  l972_named "a_trace" (l972_trace_tac) THEN
  l972_named "a_bounds7" (l972_bounds7_tac) THEN
  l972_named "a_mt" (l972h_mt_tac) THEN
  l972_named "a_secrets" (l972_secrets_tac) THEN
  l972_named "a_cipher" (l972x_cipher_tac);;

let l972h_cases_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       can (find_term (fun t -> t = `read X0 s' = word 0`)) (lhand(concl th))
    then (REPEAT_TCL DISJ_CASES_THEN
            (fun th' -> MAP_EVERY ASSUME_TAC (CONJUNCTS th'))) th
    else NO_TAC);;

let l972h_inv_facts : tactic =
  l972_named "q" hfr_after_q_tac THEN
  l972_named "expand_lists" hfr_expand_lists_tac THEN
  l972_named "facts2" l972h_facts2_tac THEN
  l972_named "trace_facts" l972h_trace_facts_tac THEN
  l972_named "dec" l972h_dec_tac THEN
  l972_named "oflags" l972_oflags_tac THEN
  l972_named "kblind" (l972_kblind_gen_tac S2N_L972K_BLIND0 []) THEN
  l972_named "kept_facts" l972_kept_facts_tac THEN
  l972_named "pkv_eq" l972_pkv_eq_tac THEN
  l972_named "kblind_cfg" (l972_kblind_gen_tac S2N_L972_KBLIND0_CFG []) THEN
  l972_named "mn_fact" l972_mn_fact_tac THEN
  l972_named "fields" (l972h_fields_facts_tac S2N_L972_FRAME_BYTES_R2) THEN
  l972_named "ghost_facts" l972_ghost_facts_tac THEN
  l972_named "kept_norm" l972_kept_norm_tac THEN
  l972_named "nfin_norm" l972_nfin_norm_tac THEN
  l972_named "ini_owned" l972_ini_owned_tac THEN
  l972_named "ini_apart" l972_ini_apart_tac THEN
  l972_named "p0" l972_p0_facts_tac THEN
  l972_named "kex_facts" l972h_kex_facts_tac THEN
  l972_named "suite_eq" (l972_suite_eq_tac S2N_L972_FRAME_BYTES_R2) THEN
  l972_named "hashes" (fun g -> l972h_hashes_facts_tac S2N_L972_FRAME_BYTES_R2
              (l972h_tfacts_of (fst g)) g);;

let l972h_inv : tactic =
  l972h_inv_facts THEN l972_named "tf_norm" l972h_tf_norm_tac THEN
  l972_named "atoms" l972_atoms_unfold_tac THEN
  l972_named "atom_close" l972h_atom_tac;;

let l972h_d0_tac : tactic =
  l972_d0_top THEN
  (CONJ_TAC THENL [l972x_keep_tac S2N_L972_FRAME_BYTES_R2; ALL_TAC]) THEN
  (CONJ_TAC THENL [l972_d0_mn; ALL_TAC]) THEN
  (CONJ_TAC THENL [l972x_keep_tac S2N_L972_FRAME_BYTES_R2; ALL_TAC]) THEN
  CONJ_TAC THENL [l972h_inv; l972_d0_measure];;

let l972h_after_tac : tactic =
  l972h_set_after THEN l972h_after_prep THEN
  l972_frame_simp_tac THEN l972_after_ex_tac THEN l972_after_live_tac THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [l972x_keep_tac S2N_L972_FRAME_BYTES_R2;
      l972_inv_abs_tac THEN l972h_cases_tac THENL
       [l972_named "d0" l972h_d0_tac; l972_named "d1" l972_d1_tac;
        l972_named "d2" l972_d2_tac]];
    l972_named "frame_goal" l972_frame_goal_tac];;

(* the lemma of the case without the premise of S2N_IMW_L972_A1_STMT (that  *)
(* the message has no cookie: the invariant of the entry state gives it)     *)
let S2N_IMW_L972_A1S_STMT = s2n_l972_case_stmt "s2n_l972_case_a1";;

let () = if frees S2N_IMW_L972_A1S_STMT <> []
         then failwith "S2N_IMW_L972_A1S_STMT: free variables";;

let S2N_IMW_L972_A1S = prove(S2N_IMW_L972_A1S_STMT,
  l972_intro_tac THEN l972_case_tac s2n_l972_case_a1 "s2n_l972_case_a1" THEN
  l972_env_unfold_tac THEN l972_ghost_tac THEN
  HSL_LIFT_TAC (l972_gth0 ()) THEN
  CONJ_TAC THENL [l972h_entry_tac; l972h_after_tac]);;

(* the statement of s2n_l972_cases.ml, with the premise *)
let S2N_IMW_L972_A1 = prove(S2N_IMW_L972_A1_STMT,
  let vs = fst(strip_forall S2N_IMW_L972_A1_STMT) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)) THEN
  MATCH_ACCEPT_TAC (ISPECL vs S2N_IMW_L972_A1S));;
