(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The handshakes of RFC 8448 as runs of the abstract machine                *)
(* (tls13_server_machine.ml): the record layer round trip with a toy AEAD,   *)
(* the 1-RTT handshake in two calls, the HelloRetryRequest handshake in      *)
(* three calls, and the consistency of the handler contracts. The only       *)
(* hypotheses are the Finished checks of the examples (closed for SHA-256 in *)
(* tls13_server_finished_kats.ml).                                           *)
(* ========================================================================= *)

needs "common/tls13_server_trace_kats.ml";;

(* a124 w1: the record layer round trip (AEAD_CORRECT), a toy AEAD, and the
   witnesses of the runs of RFC 8448.                                       *)

let TLS_INNER_ROUNDTRIP = prove
 (`!d t n. ~(t = word 0)
           ==> tls_unpad 0 (REVERSE (tls_inner_plaintext (d,t,n))) =
               SOME(d,t,n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TLS_UNPAD; tls_inner_plaintext; REVERSE_APPEND; REVERSE;
              REVERSE_REPLICATE; APPEND; SUB_0; LE_0; REVERSE_REVERSE] THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;

let TLS_CIPHERTEXT_DECODE = prove
 (`!e. LENGTH e <= 2 EXP 14 + 256
       ==> tls_decode tls_get_ciphertext
             (tls_record (word 23:byte,word 0x303:int16,e)) =
           SOME(word 23,word 0x303,e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tls_get_ciphertext`; `tls_record`; `tls_ciphertext_wf`;
                 `tls_record (word 23:byte,word 0x303:int16,e:byte list)`;
                 `(word 23:byte,word 0x303:int16,e:byte list)`]
    TLS_DECODE_DECODES) THEN
  REWRITE_TAC[TLS_DECODES_GET_CIPHERTEXT; tls_ciphertext_wf; tls_bounded] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

(* A record protected by SEAL is opened by OPEN to its content and type, if  *)
(* OPEN inverts SEAL and SEAL adds the 16 bytes of the tag (AEAD_CORRECT).   *)

let TLS_PROTECT_UNPROTECT = prove
 (`!(SEAL:tls_sealf) (OPEN:tls_openf) a k iv sn t d.
     (!a k n aad p. OPEN a k n aad (SEAL a k n aad p) = SOME p) /\
     (!a k n aad p. LENGTH(SEAL a k n aad p) = LENGTH p + 16) /\
     ~(t = word 0) /\ LENGTH d + 1 <= 2 EXP 14 + 1 /\
     LENGTH d + 17 <= 2 EXP 14 + 256
     ==> tls_unprotect OPEN a k iv sn (tls_protect SEAL a k iv sn t d) t d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_unprotect; tls_protect] THEN
  MAP_EVERY EXISTS_TAC
   [`(SEAL:tls_sealf) (a:num) (k:byte list)
      (tls_record_nonce (iv:byte list) (sn:num))
      (tls_record_aad (LENGTH (tls_inner_plaintext (d:byte list,t:byte,0))
                       + 16))
      (tls_inner_plaintext (d,t,0))`;
    `tls_inner_plaintext (d:byte list,t:byte,0)`; `0`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_CIPHERTEXT_DECODE THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; tls_inner_plaintext; LENGTH; REPLICATE] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_INNER_ROUNDTRIP THEN ASM_REWRITE_TAC[]]);;

(* A toy AEAD for the witnesses: the tag is 16 zero bytes. It meets          *)
(* AEAD_CORRECT, which is all that the witnesses need of the record layer.   *)

let ex_SEAL = new_definition
 `ex_SEAL (a:num) (k:byte list) (n:byte list) (aad:byte list)
          (p:byte list) = APPEND p (REPLICATE 16 (word 0:byte))`;;

let ex_OPEN = new_definition
 `ex_OPEN (a:num) (k:byte list) (n:byte list) (aad:byte list)
          (c:byte list) =
    if LENGTH c < 16 then NONE else SOME(SUB_LIST(0,LENGTH c - 16) c)`;;

let EX_AEAD_CORRECT = prove
 (`(!a k n aad p. ex_OPEN a k n aad (ex_SEAL a k n aad p) = SOME p) /\
   (!a k n aad p. LENGTH(ex_SEAL a k n aad p) = LENGTH p + 16)`,
  REWRITE_TAC[ex_SEAL; ex_OPEN; LENGTH_APPEND; LENGTH_REPLICATE] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `~(p + 16 < 16)`; ARITH_RULE `(p + 16) - 16 = p`] THEN
  SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH]);;

(* a124 w2: the runs of RFC 8448 as runs of the abstract machine. *)

let ex_inst th = INST [`ex_SEAL`,`SEAL:tls_sealf`; `ex_OPEN`,`OPEN:tls_openf`]
  th;;
let wP = `ex_P (H:tls_hashf) ex_SEAL ex_OPEN`;;
let m i = el i ex_ms;;
let evm r i = mk_comb(mk_comb(`EvMsg`,r),m i);;
let tr1 = mk_list([evm `T` 0; evm `F` 1; evm `F` 2; evm `F` 3; evm `F` 4;
                   evm `F` 5],`:tls_ev`);;
let tr2 = mk_list([evm `T` 0; evm `F` 1; evm `F` 2; evm `F` 3; evm `F` 4;
                   evm `F` 5; evm `T` 6],`:tls_ev`);;

(* the server's flight up to its Finished is a run of A.2 to WAIT_FINISHED *)
let run_conv = REWRITE_CONV[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM;
   TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
   TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE; CONS_11;
   NOT_CONS_NIL; EXISTS_SIMP; UNWIND_THM2; AND_CLAUSES; OR_CLAUSES;
   NOT_CLAUSES; EQ_CLAUSES; tls_server_finished; tls_server_flight2;
   COND_CLAUSES; EXISTS_BOOL_THM; RIGHT_EXISTS_AND_THM;
   LEFT_EXISTS_AND_THM];;

let EX_RUN_FLIGHT = prove
 (`tls_server_run S_START
    [RecvClientHello; SendServerHello; SendEncryptedExtensions F;
     SendCertificate; SendCertificateVerify; SendFinished] S_WAIT_FINISHED`,
  CONV_TAC run_conv);;

(* the trace of the first call: ClientHello received, the flight sent       *)
let rs1 = `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
            HandshakeEvent (SendEncryptedExtensions F);
            HandshakeEvent SendCertificate;
            HandshakeEvent SendCertificateVerify; HandshakeEvent
              SendFinished]`;;
let ex_instm tm = subst [`ex_SEAL`,`SEAL:tls_sealf`;
  `ex_OPEN`,`OPEN:tls_openf`] tm;;
let fs_tm = ex_instm (ex_ok false 5);;
let fc_tm = ex_instm (ex_ok true 6);;
let EX_TRACE1 = prove
 (subst [tr1,`tr:tls_ev list`; fs_tm,`fs:bool`]
   `fs ==> tls_srv_trace (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr
     S_WAIT_FINISHED`,
  STRIP_TAC THEN REWRITE_TAC[tls_srv_trace; tls_srv_legal; APPEND] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST (FIRST_ASSUM ACCEPT_TAC ::
           map (ACCEPT_TAC o ex_inst)
               [EX_CH_OK; EX_SH_OK; EX_EE_OK; EX_CERT_OK; EX_CV_OK]);
    EXISTS_TAC rs1 THEN REPEAT CONJ_TAC THENL
     [CONV_TAC ex_ev;
      REWRITE_TAC[tls_server_handshake_events; tls_server_record_handshake;
                  MAP; ITLIST; APPEND; APPEND_NIL] THEN
      ACCEPT_TAC EX_RUN_FLIGHT;
      CONV_TAC ex_ev; CONV_TAC ex_ev; CONV_TAC ex_ev]]);;

(* the run of A.2 and the trace of the whole handshake, for the toy AEAD *)
let EX_TRACE2 = ex_inst EX_TRACE;;

(* lengths of the messages, for the sizes of records *)
let msg_defs = [rfc8448_1rtt_client_hello; rfc8448_1rtt_server_hello;
  rfc8448_1rtt_encrypted_extensions; rfc8448_1rtt_server_certificate;
  rfc8448_1rtt_server_certificate_verify; rfc8448_1rtt_server_finished;
  rfc8448_1rtt_client_finished];;
let len_thm def =
  let c = lhs(concl def) in
  prove(mk_eq(mk_comb(`LENGTH:byte list->num`,c),
              mk_small_numeral(length(dest_list(rhs(concl def))))),
        CONV_TAC(LAND_CONV(RAND_CONV(REWR_CONV def) THENC LENGTH_CONV) THENC
          NUM_REDUCE_CONV));;
let msg_lens = map len_thm msg_defs;;
Compute.add_thms (LENGTH_APPEND :: msg_lens) ex_cs;;

let TLS_STRIP_REFL = prove
 (`!x:byte list. tls_strip x x = SOME []`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[tls_strip]);;
let TLS_PREFIX_REFL = prove
 (`!x:byte list. tls_is_prefix x x`,
  REWRITE_TAC[tls_is_prefix] THEN GEN_TAC THEN EXISTS_TAC `[]:byte list` THEN
  REWRITE_TAC[APPEND_NIL]);;

(* The first boundary: the ClientHello record read, the server's flight    *)
(* (ServerHello in a plaintext record, the four others in one protected     *)
(* record, as RFC 8448 has them) written and sent, the server waiting for   *)
(* the client's Finished.                                                    *)

let rec1_tm = `tls_record (word 22:byte,word 0x301:int16,
                           rfc8448_1rtt_client_hello)`;;
let ri1_tm = `[TlsRec (word 22) rfc8448_1rtt_client_hello F]`;;
let flight_tm = `APPEND (APPEND (APPEND rfc8448_1rtt_encrypted_extensions
                  rfc8448_1rtt_server_certificate)
                  rfc8448_1rtt_server_certificate_verify)
                  rfc8448_1rtt_server_finished`;;
let ro1_tm = subst [flight_tm,`flight:byte list`]
  `[TlsRec (word 22) rfc8448_1rtt_server_hello F;
    TlsRec (word 22) flight T]`;;
let s1_tm = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`]
  `tls_srv_wire (ex_P H ex_SEAL ex_OPEN) tr ex_ss ro`;;
let view1_tm = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   ri1_tm,`ri:tls_rec list`; rec1_tm,`rec1:byte list`; s1_tm,`s1:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri ro rec1 [] s1 []
     S_WAIT_FINISHED F`;;

let msg_hds = map (fun def ->
  let c = lhs(concl def) in
  let w = hd(dest_list(rhs(concl def))) in
  prove(mk_eq(mk_comb(`HD:byte list->byte`,c),w),
        CONV_TAC(LAND_CONV(RAND_CONV(REWR_CONV def)) THENC
                 REWRITE_CONV[HD]))) msg_defs;;
Compute.add_thms msg_hds ex_cs;;

(* the records written are checked in the evaluator with unfolded messages *)
Compute.add_thms (msg_defs @ [tls_items; tls_flush; tls_msg_prot; tls_ro_ok;
                  tls_strip; tls_opt_all; tls_msg_server_hello;
                  tls_msg_client_hello; tls_msg_encrypted_extensions;
                  tls_msg_certificate; tls_msg_certificate_verify;
                  tls_msg_finished; tls_ev_msgs]) ex_cs_w;;

let EX_VIEW1 = prove
 (mk_imp(fs_tm, view1_tm),
  STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [rec1_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_TRACE1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec1_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* a124 w3: lemmas on the wire of a trace extended by a received message,   *)
(* the second boundary of the 1-RTT run, and the run.                       *)

let TLS_LAST_DEC_APPEND = prove
 (`!(f:byte list->A option) ms m. f m = NONE
     ==> tls_last_dec f (APPEND ms [m]) = tls_last_dec f ms`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_last_dec; tls_orelse] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[tls_orelse]);;

let TLS_EL1_APPEND = prove
 (`!ms m:byte list. 2 <= LENGTH ms ==> EL 1 (APPEND ms [m]) = EL 1 ms`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `a:byte list` (X_CHOOSE_THEN `t1:(byte list)list`
       SUBST_ALL_TAC)) (ISPEC `ms:(byte list)list` list_CASES) THEN
  REWRITE_TAC[LENGTH; ARITH] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `b:byte list` (X_CHOOSE_THEN `t2:(byte list)list`
       SUBST_ALL_TAC)) (ISPEC `t1:(byte list)list` list_CASES) THEN
  REWRITE_TAC[LENGTH; ARITH] THEN
  REWRITE_TAC[ARITH_RULE `1 = SUC 0`; EL; HD; TL; APPEND]);;

let TLS_SH_PREFIX_APPEND = prove
 (`!ms m. 4 <= LENGTH ms
          ==> tls_sh_prefix (APPEND ms [m]) = tls_sh_prefix ms`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_sh_prefix; tls_has_hrr; LENGTH_APPEND; LENGTH] THEN
  SUBGOAL_THEN `EL 1 (APPEND ms [m:byte list]) = EL 1 ms` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_EL1_APPEND THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 <= LENGTH(ms:(byte list)list) /\
                2 <= LENGTH ms + SUC 0`
    (fun th -> REWRITE_TAC[th; TAUT `T /\ p <=> p`]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC SUB_LIST_APPEND_LEFT THEN ASM_ARITH_TAC);;

let TLS_SRV_WIRE_RECV = prove
 (`!P tr (m:byte list) ss ro.
     4 <= LENGTH(tls_ev_msgs tr) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m = NONE
     ==> tls_srv_wire P (APPEND tr [EvMsg T m]) ss ro =
         tls_srv_wire P tr ss ro`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tls_ev_msgs (APPEND tr [EvMsg T m]) =
                APPEND (tls_ev_msgs tr) [m]` ASSUME_TAC THENL
   [SPEC_TAC(`tr:tls_ev list`,`tr:tls_ev list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_msgs] THEN
    STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
    ASM_REWRITE_TAC[tls_ev_msgs; APPEND];
    ALL_TAC] THEN
  REWRITE_TAC[tls_srv_wire] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tls_ms_suite (APPEND (tls_ev_msgs tr) [m]) =
                tls_ms_suite (tls_ev_msgs tr)` SUBST1_TAC THENL
   [REWRITE_TAC[tls_ms_suite; tls_ms_sh] THEN
    SUBGOAL_THEN `tls_last_dec
       (tls_dec_typed tls_msg_server_hello tls_get_server_hello)
       (APPEND (tls_ev_msgs tr) [m]) =
       tls_last_dec (tls_dec_typed tls_msg_server_hello tls_get_server_hello)
       (tls_ev_msgs tr)` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC TLS_LAST_DEC_APPEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`tls_ev_msgs tr`; `m:byte list`] TLS_SH_PREFIX_APPEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* The second boundary: the client's Finished record (protected with the     *)
(* client handshake traffic key, sequence number 0) has been read and        *)
(* processed; the handshake is complete.                                     *)

let cfin_tm = `rfc8448_1rtt_client_finished`;;
let cfrec_tm = subst [tr2,`tr:tls_ev list`; cfin_tm,`cfin:byte list`]
  `tls_protect (tls_p_SEAL (ex_P (H:tls_hashf) ex_SEAL ex_OPEN))
     (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
     (tls_c_hs_key (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     (tls_c_hs_iv (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     0 (word 22:byte) cfin`;;
let r2_tm = subst [rec1_tm,`r1:byte list`; cfrec_tm,`cf:byte list`]
  `APPEND (r1:byte list) (cf:byte list)`;;
let ri2_tm = subst [cfin_tm,`cfin:byte list`]
  `[TlsRec (word 22) rfc8448_1rtt_client_hello F;
    TlsRec (word 22) cfin T]`;;
let s2_tm = subst [tr2,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`]
  `tls_srv_wire (ex_P H ex_SEAL ex_OPEN) tr ex_ss ro`;;
let view2_tm = subst [tr2,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   ri2_tm,`ri:tls_rec list`; r2_tm,`r2:byte list`; s2_tm,`s2:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri ro r2 [] s2 []
     S_CONNECTED F`;;

(* a124 w4: the second boundary of the 1-RTT run and the run itself. *)

let EX_UNPROTECT = prove
 (`!a k iv. tls_unprotect (tls_p_OPEN (ex_P H ex_SEAL ex_OPEN)) a k iv 0
              (tls_protect (tls_p_SEAL (ex_P H ex_SEAL ex_OPEN)) a k iv 0
                 (word 22) rfc8448_1rtt_client_finished)
              (word 22) rfc8448_1rtt_client_finished`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ex_P; tls_p_SEAL; tls_p_OPEN] THEN
  MP_TAC(SPECL [`ex_SEAL`; `ex_OPEN`; `a:num`; `k:byte list`;
                `iv:byte list`; `0`; `word 22:byte`;
                `rfc8448_1rtt_client_finished`] TLS_PROTECT_UNPROTECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EX_AEAD_CORRECT; el 6 msg_lens] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    SIMP_TAC[]]);;

let EX_VIEW2 = prove
 (mk_imp(mk_conj(fs_tm, fc_tm), view2_tm),
  STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [r2_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_TRACE2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec1_tm; cfrec_tm] THEN
    REWRITE_TAC[COND_CLAUSES] THEN CONJ_TAC THENL
     [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
      MAP_EVERY EXISTS_TAC [cfrec_tm; `[]:byte list`] THEN
      REWRITE_TAC[APPEND_NIL; EX_UNPROTECT] THEN CONV_TAC ex_ev];
    CONV_TAC ex_ev THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* THE RUN: from a fresh connection to done, on the messages of RFC 8448.   *)

let g0_tm = subst [rec1_tm,`rec1:byte list`]
  `TlsGhost ex_ss [] [] [] [] [] [] [] rec1`;;
let g1_tm = subst [tr1,`tr:tls_ev list`; ri1_tm,`ri:tls_rec list`;
   ro1_tm,`ro:tls_rec list`; rec1_tm,`rec1:byte list`; s1_tm,`s1:byte list`]
  `TlsGhost ex_ss tr [] ri ro rec1 [] s1 []`;;
let g1w_tm = subst [tr1,`tr:tls_ev list`; ri1_tm,`ri:tls_rec list`;
   ro1_tm,`ro:tls_rec list`; rec1_tm,`rec1:byte list`; s1_tm,`s1:byte list`;
   cfrec_tm,`cf:byte list`]
  `TlsGhost ex_ss tr [] ri ro rec1 [] s1 cf`;;
let g2_tm = subst [tr2,`tr:tls_ev list`; ri2_tm,`ri:tls_rec list`;
   ro1_tm,`ro:tls_rec list`; r2_tm,`r2:byte list`; s2_tm,`s2:byte list`]
  `TlsGhost ex_ss tr [] ri ro r2 [] s2 []`;;

let sel_thms = [tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R;
                tls_g_rest; tls_g_S; tls_g_inp];;

(* the call consumes all that the callback has *)
let CONSUME_ALL = prove
 (`!(inp:byte list) R. ?k. k <= LENGTH inp /\
        APPEND R inp = APPEND R (SUB_LIST(0,k) inp) /\
        [] = SUB_LIST(k,LENGTH inp - k) inp`,
  REPEAT GEN_TAC THEN EXISTS_TAC `LENGTH(inp:byte list)` THEN
  REWRITE_TAC[LE_REFL; SUB_LIST_LENGTH; SUB_REFL; SUB_LIST_CLAUSES]);;

let EX_PROT_PRIM = `ex_P (H:tls_hashf) ex_SEAL ex_OPEN`;;

let TLS_PREFIX_NIL = prove (`!l:A list. tls_is_prefix [] l`,
  REWRITE_TAC[tls_is_prefix; APPEND] THEN MESON_TAC[]);;
let TLS_PREFIX_APPEND = prove (`!a c:A list. tls_is_prefix a (APPEND a c)`,
  REWRITE_TAC[tls_is_prefix] THEN MESON_TAC[]);;

(* the first call: from the fresh connection to blocked on read *)
let step1_tm = subst [g0_tm,`g0:tls_ghost`; g1_tm,`g1:tls_ghost`]
  `tls_step (ex_P H ex_SEAL ex_OPEN) ex_cfg F F g0 g1 OcBlockedRead`;;
let EX_STEP1 = prove
 (mk_imp(fs_tm, step1_tm),
  DISCH_TAC THEN REWRITE_TAC[tls_step; tls_oc_post] THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND; APPEND_NIL] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[APPEND] (SPECL [rec1_tm; `[]:byte list`]
                                           CONSUME_ALL));
    REWRITE_TAC[tls_is_prefix; APPEND] THEN EXISTS_TAC tr1 THEN
    REWRITE_TAC[];
    REWRITE_TAC[TLS_PREFIX_NIL];
    REWRITE_TAC[TLS_PREFIX_NIL];
    REWRITE_TAC[TLS_PREFIX_NIL];
    EXISTS_TAC `S_WAIT_FINISHED` THEN
    REWRITE_TAC(tls_inv_st :: tls_srv_waits :: tls_rec_incomplete :: sel_thms)
    THEN REWRITE_TAC[APPEND_NIL; LENGTH; ARITH; NOT_CLAUSES; EQ_CLAUSES] THEN
    FIRST_ASSUM(MP_TAC o MP EX_VIEW1) THEN REWRITE_TAC[];
    REWRITE_TAC(tls_g_wire :: sel_thms) THEN REWRITE_TAC[APPEND_NIL]]);;

let TLS_PREFIX_REFL_G = prove (`!x:A list. tls_is_prefix x x`,
  REWRITE_TAC[tls_is_prefix] THEN GEN_TAC THEN EXISTS_TAC `[]:A list` THEN
  REWRITE_TAC[APPEND_NIL]);;

(* the peer delivers the client's Finished record *)
let world_tm = subst [g1_tm,`g1:tls_ghost`; g1w_tm,`g1w:tls_ghost`]
  `tls_world g1 g1w`;;
let EX_WORLD = prove
 (world_tm,
  REWRITE_TAC[tls_world] THEN EXISTS_TAC cfrec_tm THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND]);;

(* the second call: the handshake is complete *)
let step2_tm = subst [g1w_tm,`g1:tls_ghost`; g2_tm,`g2:tls_ghost`]
  `tls_step (ex_P H ex_SEAL ex_OPEN) ex_cfg F F g1 g2 OcDone`;;
let EX_WIRE_SAME = prove
 (subst [tr2,`tr2:tls_ev list`; tr1,`tr1:tls_ev list`;
         ro1_tm,`ro:tls_rec list`]
   `tls_srv_wire (ex_P H ex_SEAL ex_OPEN) tr2 ex_ss ro =
    tls_srv_wire (ex_P H ex_SEAL ex_OPEN) tr1 ex_ss ro`,
  MP_TAC(SPECL [`ex_P (H:tls_hashf) ex_SEAL ex_OPEN`; tr1;
                `rfc8448_1rtt_client_finished`; `ex_ss`; ro1_tm]
         TLS_SRV_WIRE_RECV) THEN
  ANTS_TAC THENL [CONV_TAC ex_ev; REWRITE_TAC[APPEND]]);;

let EX_STEP2 = prove
 (mk_imp(mk_conj(fs_tm,fc_tm), step2_tm),
  DISCH_TAC THEN REWRITE_TAC[tls_step; tls_oc_post] THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND; APPEND_NIL] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(SPECL [cfrec_tm; rec1_tm] CONSUME_ALL);
    REWRITE_TAC[tls_is_prefix; APPEND] THEN
    EXISTS_TAC `[EvMsg T rfc8448_1rtt_client_finished]` THEN
    REWRITE_TAC[APPEND];
    REWRITE_TAC[tls_is_prefix; APPEND] THEN
    EXISTS_TAC `[TlsRec (word 22) rfc8448_1rtt_client_finished T]` THEN
    REWRITE_TAC[APPEND];
    REWRITE_TAC[TLS_PREFIX_REFL_G];
    REWRITE_TAC[EX_WIRE_SAME; TLS_PREFIX_REFL_G];
    FIRST_ASSUM(MP_TAC o MP EX_VIEW2) THEN
    REWRITE_TAC(tls_inv_st :: tls_rec_incomplete :: sel_thms) THEN
    REWRITE_TAC[APPEND_NIL; LENGTH; ARITH; NOT_CLAUSES; EQ_CLAUSES];
    REWRITE_TAC(tls_g_wire :: sel_thms) THEN REWRITE_TAC[APPEND_NIL]]);;

(* THE RUN of the abstract machine from a fresh connection to done.        *)

let rules = CONJUNCTS tls_runs_RULES;;
let run_tm = subst [g2_tm,`g2:tls_ghost`]
  `tls_runs (ex_P H ex_SEAL ex_OPEN) ex_cfg F F g2`;;
let EX_RUN_1RTT = prove
 (mk_imp(mk_conj(fs_tm,fc_tm), run_tm),
  DISCH_TAC THEN MATCH_MP_TAC (el 3 rules) THEN EXISTS_TAC g1w_tm THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (el 1 rules) THEN EXISTS_TAC g1_tm THEN CONJ_TAC THENL
     [MATCH_MP_TAC (el 2 rules) THEN EXISTS_TAC g0_tm THEN
      EXISTS_TAC `OcBlockedRead` THEN REPEAT CONJ_TAC THENL
       [MATCH_ACCEPT_TAC(SPECL [`ex_P (H:tls_hashf) ex_SEAL ex_OPEN`;
                                `ex_cfg`; `F`; `F`; `ex_ss`; rec1_tm]
                                (el 0 rules));
        FIRST_ASSUM(fun th -> ACCEPT_TAC(MP EX_STEP1 (CONJUNCT1 th)));
        REWRITE_TAC[TLS_OC_DISTINCT]];
      ACCEPT_TAC EX_WORLD];
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MP EX_STEP2 th))]);;

(* a124 w5: the handshake with a HelloRetryRequest of RFC 8448, 5, as a run  *)
(* of the abstract machine in three calls: ClientHello 1 read and the        *)
(* HelloRetryRequest sent (blocked on read, state START), ClientHello 2 read *)
(* and the flight sent (blocked on read), the client's Finished read (done). *)

let hms_defs = [rfc8448_hrr_client_hello_1; rfc8448_hrr_hello_retry_request;
  rfc8448_hrr_client_hello_2; rfc8448_hrr_server_hello;
  rfc8448_hrr_encrypted_extensions; rfc8448_hrr_server_certificate;
  rfc8448_hrr_server_certificate_verify; rfc8448_hrr_server_finished;
  rfc8448_hrr_client_finished];;
let hm i = el i ex_hrr_msgs;;
let hlens = map len_thm hms_defs;;
let hhds = map (fun def ->
  let c = lhs(concl def) in
  let w = hd(dest_list(rhs(concl def))) in
  prove(mk_eq(mk_comb(`HD:byte list->byte`,c),w),
        CONV_TAC(LAND_CONV(RAND_CONV(REWR_CONV def)) THENC
                 REWRITE_CONV[HD]))) hms_defs;;
Compute.add_thms (LENGTH_APPEND :: hlens @ hhds) ex_cs;;
Compute.add_thms (hms_defs @ [tls_hello_retry_request]) ex_cs_w;;

let hP = `ex_hrr_P (H:tls_hashf) ex_SEAL ex_OPEN`;;
let hevm r i = mk_comb(mk_comb(`EvMsg`,r),hm i);;
let htr_a = mk_list([hevm `T` 0; hevm `F` 1],`:tls_ev`);;
let htr_b = mk_list([hevm `T` 0; hevm `F` 1; hevm `T` 2; hevm `F` 3;
                     hevm `F` 4; hevm `F` 5; hevm `F` 6; hevm `F` 7],
                    `:tls_ev`);;
let htr_c = mk_list([hevm `T` 0; hevm `F` 1; hevm `T` 2; hevm `F` 3;
                     hevm `F` 4; hevm `F` 5; hevm `F` 6; hevm `F` 7;
                     hevm `T` 8],`:tls_ev`);;
let hinst th = INST [`ex_SEAL`,`SEAL:tls_sealf`; `ex_OPEN`,`OPEN:tls_openf`]
  th;;
let hinstm tm = subst [`ex_SEAL`,`SEAL:tls_sealf`; `ex_OPEN`,`OPEN:tls_openf`]
  tm;;
let hok recv k = hinstm (ex_okg (ex_hrr_cps) ex_hrr_msgs recv k);;
let hfs_tm = hok false 7;;
let hfc_tm = hok true 8;;

let hdirs = [true;false;true;false;false;false;false;false;true];;
let hoks = map (fun k -> ex_prove (hok (el k hdirs) k)) (0--6);;
let hrs_a = `[HandshakeEvent RecvClientHello; HandshakeEvent
  SendHelloRetryRequest]`;;
let hrs_b = `[HandshakeEvent RecvClientHello; HandshakeEvent
  SendHelloRetryRequest;
   HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
   HandshakeEvent (SendEncryptedExtensions F); HandshakeEvent SendCertificate;
   HandshakeEvent SendCertificateVerify; HandshakeEvent SendFinished]`;;

let HRR_RUN_A = prove
 (`tls_server_run S_START
    [RecvClientHello; SendHelloRetryRequest] S_START`,
  CONV_TAC run_conv);;
let HRR_RUN_B = prove
 (`tls_server_run S_START
    [RecvClientHello; SendHelloRetryRequest; RecvClientHello; SendServerHello;
     SendEncryptedExtensions F; SendCertificate; SendCertificateVerify;
     SendFinished] S_WAIT_FINISHED`,
  CONV_TAC run_conv);;

let hprefix_trace tr rs run fin_tm st =
  let ants = if fin_tm = `T` then `T` else fin_tm in
  prove
   (mk_imp(ants, subst [tr,`tr:tls_ev list`; st,`st:tls_server_state`]
      `tls_srv_trace (ex_hrr_P H ex_SEAL ex_OPEN) ex_hrr_cfg ex_hrr_ss tr st`),
    STRIP_TAC THEN REWRITE_TAC[tls_srv_trace; tls_srv_legal; APPEND] THEN
    CONJ_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST (FIRST_ASSUM ACCEPT_TAC :: map ACCEPT_TAC hoks);
      EXISTS_TAC rs THEN REPEAT CONJ_TAC THENL
       [CONV_TAC ex_ev;
        REWRITE_TAC[tls_server_handshake_events; tls_server_record_handshake;
                    MAP; ITLIST; APPEND; APPEND_NIL] THEN ACCEPT_TAC run;
        CONV_TAC ex_ev; CONV_TAC ex_ev; CONV_TAC ex_ev]]);;

let HRR_TRACE_A = hprefix_trace htr_a hrs_a HRR_RUN_A `T` `S_START`;;
let HRR_TRACE_B = hprefix_trace htr_b hrs_b HRR_RUN_B hfs_tm
  `S_WAIT_FINISHED`;;
let HRR_TRACE_C = hinst EX_HRR_TRACE;;

(* terms of the three boundaries *)
let hrec1_tm = `tls_record (word 22:byte,word 0x301:int16,
                            rfc8448_hrr_client_hello_1)`;;
let hrec2_tm = `tls_record (word 22:byte,word 0x303:int16,
                            rfc8448_hrr_client_hello_2)`;;
let hri_a_tm = `[TlsRec (word 22) rfc8448_hrr_client_hello_1 F]`;;
let hri_b_tm = `[TlsRec (word 22) rfc8448_hrr_client_hello_1 F;
                 TlsRec (word 22) rfc8448_hrr_client_hello_2 F]`;;
let hri_c_tm = `[TlsRec (word 22) rfc8448_hrr_client_hello_1 F;
                 TlsRec (word 22) rfc8448_hrr_client_hello_2 F;
                 TlsRec (word 22) rfc8448_hrr_client_finished T]`;;
let hflight_tm = `APPEND (APPEND (APPEND rfc8448_hrr_encrypted_extensions
                   rfc8448_hrr_server_certificate)
                   rfc8448_hrr_server_certificate_verify)
                   rfc8448_hrr_server_finished`;;
let hro_a_tm = `[TlsRec (word 22) rfc8448_hrr_hello_retry_request F]`;;
let hro_b_tm = subst [hflight_tm,`flight:byte list`]
  `[TlsRec (word 22) rfc8448_hrr_hello_retry_request F;
    TlsRec (word 22) rfc8448_hrr_server_hello F;
    TlsRec (word 22) flight T]`;;
let hwire tr ro = subst [tr,`tr:tls_ev list`; ro,`ro:tls_rec list`]
  `tls_srv_wire (ex_hrr_P H ex_SEAL ex_OPEN) tr ex_hrr_ss ro`;;
let hs_a_tm = hwire htr_a hro_a_tm;;
let hs_b_tm = hwire htr_b hro_b_tm;;
let hs_c_tm = hwire htr_c hro_b_tm;;
let hr_a_tm = hrec1_tm;;
let hr_b_tm = subst [hrec1_tm,`a:byte list`; hrec2_tm,`b:byte list`]
  `APPEND (a:byte list) (b:byte list)`;;
let hcfrec_tm = subst [htr_c,`tr:tls_ev list`]
  `tls_protect (tls_p_SEAL (ex_hrr_P (H:tls_hashf) ex_SEAL ex_OPEN))
     (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
     (tls_c_hs_key (ex_hrr_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_hrr_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     (tls_c_hs_iv (ex_hrr_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_hrr_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     0 (word 22:byte) rfc8448_hrr_client_finished`;;
let hr_c_tm = subst [hr_b_tm,`a:byte list`; hcfrec_tm,`b:byte list`]
  `APPEND (a:byte list) (b:byte list)`;;
let hview tr ri ro r s st = subst [tr,`tr:tls_ev list`; ri,`ri:tls_rec list`;
   ro,`ro:tls_rec list`; r,`r:byte list`; s,`s:byte list`;
     st,`st:tls_server_state`]
  `tls_srv_view (ex_hrr_P H ex_SEAL ex_OPEN) ex_hrr_cfg ex_hrr_ss tr ri ro r []
     s [] st F`;;
let hview_a_tm = hview htr_a hri_a_tm hro_a_tm hr_a_tm hs_a_tm `S_START`;;
let hview_b_tm = hview htr_b hri_b_tm hro_b_tm hr_b_tm hs_b_tm
  `S_WAIT_FINISHED`;;
let hview_c_tm = hview htr_c hri_c_tm hro_b_tm hr_c_tm hs_c_tm `S_CONNECTED`;;

let ex_hrr_P_def = find (fun th ->
  try fst(dest_const(lhs(concl th))) = "ex_hrr_P" with _ -> false)
  (!the_definitions);;

let HRR_UNPROTECT = prove
 (`!a k iv. tls_unprotect (tls_p_OPEN (ex_hrr_P H ex_SEAL ex_OPEN)) a k iv 0
              (tls_protect (tls_p_SEAL (ex_hrr_P H ex_SEAL ex_OPEN)) a k iv 0
                 (word 22) rfc8448_hrr_client_finished)
              (word 22) rfc8448_hrr_client_finished`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ex_hrr_P_def; tls_p_SEAL; tls_p_OPEN] THEN
  MP_TAC(SPECL [`ex_SEAL`; `ex_OPEN`; `a:num`; `k:byte list`;
                `iv:byte list`; `0`; `word 22:byte`;
                `rfc8448_hrr_client_finished`] TLS_PROTECT_UNPROTECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EX_AEAD_CORRECT; el 8 hlens] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    SIMP_TAC[]]);;

let HRR_VIEW_A = prove
 (hview_a_tm,
  REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [hr_a_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(MP HRR_TRACE_A TRUTH);
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [hr_a_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

let HRR_VIEW_B = prove
 (mk_imp(hfs_tm, hview_b_tm),
  STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [hr_b_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HRR_TRACE_B THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [hrec1_tm; hrec2_tm] THEN
    REWRITE_TAC[COND_CLAUSES] THEN CONJ_TAC THENL
     [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
      MAP_EVERY EXISTS_TAC [hrec2_tm; `[]:byte list`] THEN
      REWRITE_TAC[APPEND_NIL; COND_CLAUSES] THEN
      EXISTS_TAC `word 0x0303:int16` THEN CONV_TAC ex_ev];
    CONV_TAC ex_ev THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL_G]]);;

let HRR_VIEW_C = prove
 (mk_imp(mk_conj(hfs_tm,hfc_tm), hview_c_tm),
  STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [hr_c_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HRR_TRACE_C THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [hrec1_tm; subst [hrec2_tm,`a:byte list`;
        hcfrec_tm,`b:byte list`] `APPEND (a:byte list) (b:byte list)`] THEN
    REWRITE_TAC[COND_CLAUSES; APPEND_ASSOC] THEN CONJ_TAC THENL
     [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
      MAP_EVERY EXISTS_TAC [hrec2_tm; hcfrec_tm] THEN
      REWRITE_TAC[COND_CLAUSES; APPEND_ASSOC] THEN CONJ_TAC THENL
       [EXISTS_TAC `word 0x0303:int16` THEN CONV_TAC ex_ev;
        MAP_EVERY EXISTS_TAC [hcfrec_tm; `[]:byte list`] THEN
        REWRITE_TAC[APPEND_NIL; HRR_UNPROTECT] THEN CONV_TAC ex_ev]];
    CONV_TAC ex_ev THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL_G]]);;

(* THE RUN: three calls and two deliveries by the peer *)
let hg0_tm = subst [hrec1_tm,`r1:byte list`]
  `TlsGhost ex_hrr_ss [] [] [] [] [] [] [] r1`;;
let hgh tr ri ro r s inp = subst [tr,`tr:tls_ev list`; ri,`ri:tls_rec list`;
   ro,`ro:tls_rec list`; r,`r:byte list`; s,`s:byte list`; inp,`inp:byte list`]
  `TlsGhost ex_hrr_ss tr [] ri ro r [] s inp`;;
let hga_tm = hgh htr_a hri_a_tm hro_a_tm hr_a_tm hs_a_tm `[]:byte list`;;
let hga'_tm = hgh htr_a hri_a_tm hro_a_tm hr_a_tm hs_a_tm hrec2_tm;;
let hgb_tm = hgh htr_b hri_b_tm hro_b_tm hr_b_tm hs_b_tm `[]:byte list`;;
let hgb'_tm = hgh htr_b hri_b_tm hro_b_tm hr_b_tm hs_b_tm hcfrec_tm;;
let hgc_tm = hgh htr_c hri_c_tm hro_b_tm hr_c_tm hs_c_tm `[]:byte list`;;
let hstep g g' oc = subst [g,`g:tls_ghost`; g',`g':tls_ghost`; oc,`oc:tls_oc`]
  `tls_step (ex_hrr_P H ex_SEAL ex_OPEN) ex_hrr_cfg F F g g' oc`;;

let HRR_STEP1 = prove
 (hstep hg0_tm hga_tm `OcBlockedRead`,
  REWRITE_TAC[tls_step; tls_oc_post] THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND; APPEND_NIL] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[APPEND] (SPECL [hrec1_tm; `[]:byte list`]
                                           CONSUME_ALL));
    REWRITE_TAC[tls_is_prefix; APPEND] THEN EXISTS_TAC htr_a THEN
    REWRITE_TAC[];
    REWRITE_TAC[TLS_PREFIX_NIL];
    REWRITE_TAC[TLS_PREFIX_NIL];
    REWRITE_TAC[TLS_PREFIX_NIL];
    EXISTS_TAC `S_START` THEN
    REWRITE_TAC(tls_inv_st :: tls_srv_waits :: tls_rec_incomplete :: sel_thms)
    THEN REWRITE_TAC[APPEND_NIL; LENGTH; ARITH; NOT_CLAUSES; EQ_CLAUSES] THEN
    ACCEPT_TAC HRR_VIEW_A;
    REWRITE_TAC(tls_g_wire :: sel_thms) THEN REWRITE_TAC[APPEND_NIL]]);;

let HRR_WORLD_A = prove
 (subst [hga_tm,`g1:tls_ghost`; hga'_tm,`g2:tls_ghost`] `tls_world g1 g2`,
  REWRITE_TAC[tls_world] THEN EXISTS_TAC hrec2_tm THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND]);;
let HRR_WORLD_B = prove
 (subst [hgb_tm,`g1:tls_ghost`; hgb'_tm,`g2:tls_ghost`] `tls_world g1 g2`,
  REWRITE_TAC[tls_world] THEN EXISTS_TAC hcfrec_tm THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND]);;

let HRR_STEP2 = prove
 (mk_imp(hfs_tm, hstep hga'_tm hgb_tm `OcBlockedRead`),
  DISCH_TAC THEN REWRITE_TAC[tls_step; tls_oc_post] THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND; APPEND_NIL] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(SPECL [hrec2_tm; hrec1_tm] CONSUME_ALL);
    REWRITE_TAC[tls_is_prefix; APPEND] THEN
    EXISTS_TAC `[EvMsg T rfc8448_hrr_client_hello_2;
                 EvMsg F rfc8448_hrr_server_hello;
                 EvMsg F rfc8448_hrr_encrypted_extensions;
                 EvMsg F rfc8448_hrr_server_certificate;
                 EvMsg F rfc8448_hrr_server_certificate_verify;
                 EvMsg F rfc8448_hrr_server_finished]` THEN
    REWRITE_TAC[APPEND];
    REWRITE_TAC[tls_is_prefix; APPEND] THEN
    EXISTS_TAC `[TlsRec (word 22) rfc8448_hrr_client_hello_2 F]` THEN
    REWRITE_TAC[APPEND];
    REWRITE_TAC[tls_is_prefix; APPEND] THEN
    EXISTS_TAC (subst [hflight_tm,`flight:byte list`]
     `[TlsRec (word 22) rfc8448_hrr_server_hello F;
       TlsRec (word 22) flight T]`) THEN
    REWRITE_TAC[APPEND];
    REWRITE_TAC[tls_srv_wire; tls_wire_out; COND_CLAUSES; APPEND_NIL;
                TLS_PREFIX_APPEND];
    EXISTS_TAC `S_WAIT_FINISHED` THEN
    REWRITE_TAC(tls_inv_st :: tls_srv_waits :: tls_rec_incomplete :: sel_thms)
    THEN REWRITE_TAC[APPEND_NIL; LENGTH; ARITH; NOT_CLAUSES; EQ_CLAUSES] THEN
    FIRST_ASSUM(MP_TAC o MP HRR_VIEW_B) THEN REWRITE_TAC[];
    REWRITE_TAC(tls_g_wire :: sel_thms) THEN REWRITE_TAC[APPEND_NIL]]);;

let HRR_WIRE_SAME = prove
 (subst [htr_c,`tr2:tls_ev list`; htr_b,`tr1:tls_ev list`;
         hro_b_tm,`ro:tls_rec list`]
   `tls_srv_wire (ex_hrr_P H ex_SEAL ex_OPEN) tr2 ex_hrr_ss ro =
    tls_srv_wire (ex_hrr_P H ex_SEAL ex_OPEN) tr1 ex_hrr_ss ro`,
  MP_TAC(SPECL [`ex_hrr_P (H:tls_hashf) ex_SEAL ex_OPEN`; htr_b;
                `rfc8448_hrr_client_finished`; `ex_hrr_ss`; hro_b_tm]
         TLS_SRV_WIRE_RECV) THEN
  ANTS_TAC THENL [CONV_TAC ex_ev; REWRITE_TAC[APPEND]]);;

let HRR_STEP3 = prove
 (mk_imp(mk_conj(hfs_tm,hfc_tm), hstep hgb'_tm hgc_tm `OcDone`),
  DISCH_TAC THEN REWRITE_TAC[tls_step; tls_oc_post] THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND; APPEND_NIL] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(SPECL [hcfrec_tm; hr_b_tm] CONSUME_ALL);
    REWRITE_TAC[tls_is_prefix; APPEND] THEN
    EXISTS_TAC `[EvMsg T rfc8448_hrr_client_finished]` THEN
    REWRITE_TAC[APPEND];
    REWRITE_TAC[tls_is_prefix; APPEND] THEN
    EXISTS_TAC `[TlsRec (word 22) rfc8448_hrr_client_finished T]` THEN
    REWRITE_TAC[APPEND];
    REWRITE_TAC[TLS_PREFIX_REFL_G];
    REWRITE_TAC[HRR_WIRE_SAME; TLS_PREFIX_REFL_G];
    FIRST_ASSUM(MP_TAC o MP HRR_VIEW_C) THEN
    REWRITE_TAC(tls_inv_st :: tls_rec_incomplete :: sel_thms) THEN
    REWRITE_TAC[APPEND_NIL; LENGTH; ARITH; NOT_CLAUSES; EQ_CLAUSES];
    REWRITE_TAC(tls_g_wire :: sel_thms) THEN REWRITE_TAC[APPEND_NIL]]);;

let hrun_tm = subst [hgc_tm,`g:tls_ghost`]
  `tls_runs (ex_hrr_P H ex_SEAL ex_OPEN) ex_hrr_cfg F F g`;;
let HRR_RUN = prove
 (mk_imp(mk_conj(hfs_tm,hfc_tm), hrun_tm),
  DISCH_TAC THEN MATCH_MP_TAC (el 3 rules) THEN EXISTS_TAC hgb'_tm THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (el 1 rules) THEN EXISTS_TAC hgb_tm THEN CONJ_TAC THENL
     [MATCH_MP_TAC (el 2 rules) THEN EXISTS_TAC hga'_tm THEN
      EXISTS_TAC `OcBlockedRead` THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC (el 1 rules) THEN EXISTS_TAC hga_tm THEN CONJ_TAC THENL
         [MATCH_MP_TAC (el 2 rules) THEN EXISTS_TAC hg0_tm THEN
          EXISTS_TAC `OcBlockedRead` THEN REPEAT CONJ_TAC THENL
           [MATCH_ACCEPT_TAC(SPECL [`ex_hrr_P (H:tls_hashf) ex_SEAL ex_OPEN`;
                                    `ex_hrr_cfg`; `F`; `F`; `ex_hrr_ss`;
                                      hrec1_tm]
                                   (el 0 rules));
            ACCEPT_TAC HRR_STEP1;
            REWRITE_TAC[TLS_OC_DISTINCT]];
          ACCEPT_TAC HRR_WORLD_A];
        FIRST_ASSUM(fun th -> ACCEPT_TAC(MP HRR_STEP2 (CONJUNCT1 th)));
        REWRITE_TAC[TLS_OC_DISTINCT]];
      ACCEPT_TAC HRR_WORLD_B];
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MP HRR_STEP3 th))]);;

(* a124 ev3: the SEND handler contract is consistent (replaces E9 of the    *)
(* review). Before the handler of the ServerHello (the ClientHello read, no *)
(* record written, nothing sent) and after it (the ServerHello written to   *)
(* handshake.io, in flight, not yet in the records) the views hold with the *)
(* SAME records written ro = [] and the same bytes sent S = []: only the    *)
(* flag part differs. With part = F the view after it is false.             *)

let tr0 = mk_list([evm `T` 0],`:tls_ev`);;
let trA = mk_list([evm `T` 0; evm `F` 1],`:tls_ev`);;

let EX_RUN_0 = prove
 (`tls_server_run S_START [RecvClientHello] S_RECVD_CH`,
  CONV_TAC run_conv);;
let EX_RUN_A = prove
 (`tls_server_run S_START [RecvClientHello; SendServerHello] S_SENT_SH`,
  CONV_TAC run_conv);;

let trace_of tr rs st run =
  prove(subst [tr,`tr:tls_ev list`; rs,`rs:tls_server_record_event list`;
               st,`st:tls_server_state`]
   `tls_srv_trace (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr st`,
  REWRITE_TAC[tls_srv_trace; tls_srv_legal; APPEND] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST (map (ACCEPT_TAC o ex_inst) [EX_CH_OK; EX_SH_OK]);
    EXISTS_TAC rs THEN REPEAT CONJ_TAC THENL
     [CONV_TAC ex_ev;
      REWRITE_TAC[tls_server_handshake_events; tls_server_record_handshake;
                  MAP; ITLIST; APPEND; APPEND_NIL] THEN ACCEPT_TAC run;
      CONV_TAC ex_ev; CONV_TAC ex_ev; CONV_TAC ex_ev]]);;

let EX_TRACE_0 = trace_of tr0 `[HandshakeEvent RecvClientHello]`
  `S_RECVD_CH` EX_RUN_0;;
let EX_TRACE_A = trace_of trA
  `[HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello]`
  `S_SENT_SH` EX_RUN_A;;

let mk_view tr st part = subst [tr,`tr:tls_ev list`; st,`st:tls_server_state`;
   part,`part:bool`; ri1_tm,`ri:tls_rec list`; rec1_tm,`rec1:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri [] rec1 [] []
     [] st part`;;

let view_tac trace =
  REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [rec1_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [ACCEPT_TAC trace;
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec1_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[tls_is_prefix; APPEND] THEN MESON_TAC[]];;

(* before: the ClientHello read, nothing written or sent                    *)
let EX_VIEW_PRE = prove(mk_view tr0 `S_RECVD_CH` `F`, view_tac EX_TRACE_0);;
(* after: the ServerHello in flight, the records and the output as before   *)
let EX_VIEW_POST = prove(mk_view trA `S_SENT_SH` `T`, view_tac EX_TRACE_A);;
(* with part = F the ServerHello would have to be in the records            *)
let EX_VIEW_POST_NOT_F = prove(mk_neg(mk_view trA `S_SENT_SH` `F`),
  REWRITE_TAC[tls_srv_view; NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> name_of(fst(strip_comb t)) = "tls_ro_ok"))
         (concl th)
    then MP_TAC th else NO_TAC) THEN
  CONV_TAC ex_ev_w);;

(* the receive handler: the ClientHello that the driver has parsed from the *)
(* record is pending (in the records, not in the trace), and after the      *)
(* handler it is in the trace (in flight): the same records, bytes read     *)
(* and sent.                                                                *)
let EX_RUN_NIL = prove(`tls_server_run S_START [] S_START`,
  CONV_TAC run_conv);;
let EX_TRACE_NIL = prove
 (`tls_srv_trace (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss [] S_START`,
  REWRITE_TAC[tls_srv_trace; tls_srv_legal] THEN
  EXISTS_TAC `[]:tls_server_record_event list` THEN
  REWRITE_TAC[MAP; tls_server_handshake_events; ITLIST; EX_RUN_NIL;
              tls_srv_ccs_ok; tls_srv_auth_ok; tls_opt_all; tls_ms_ch1;
              tls_first_dec; tls_ev_msgs]);;

let EX_VIEW_RECV_PRE = prove
 (subst [rec1_tm,`rec1:byte list`; ri1_tm,`ri:tls_rec list`]
   `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss [] ri [] rec1 [] []
      rfc8448_1rtt_client_hello S_START F`,
  REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [rec1_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [ACCEPT_TAC EX_TRACE_NIL;
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec1_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[tls_is_prefix; APPEND] THEN MESON_TAC[]]);;
let EX_VIEW_RECV_POST = prove(mk_view tr0 `S_RECVD_CH` `T`,
  view_tac EX_TRACE_0);;
