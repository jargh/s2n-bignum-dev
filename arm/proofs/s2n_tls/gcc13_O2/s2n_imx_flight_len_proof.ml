(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_IMX_FLIGHT_LEN (s2n_imx_ck.ml): the message in flight of a   *)
(* sender is legal, so its bytes decode as a handshake message (RFC 8446,    *)
(* 4: the type and a 24-bit length), whose body then has less than 2 EXP 24  *)
(* bytes: the legality of the trace with the message appended gives the      *)
(* legality of the last message (S2N_IFL_LEGAL_LAST), the legality of a      *)
(* message asks for the decoding of its bytes by tls_get_handshake, which    *)
(* has a well formed message (a bounded body) whose encoding is the bytes,   *)
(* and the encoding of a type and a body has 4 bytes more than the body, so  *)
(* the bodies of the message and of the decoding have the same length.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imx_ck.ml";;

let S2N_IFL_OPT_ALL_SOME = prove
 (`!(Q:A->bool) x. tls_opt_all Q x ==> ?y. x = SOME y /\ Q y`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:A option` (cases "option")) THEN
  REWRITE_TAC[tls_opt_all; option_DISTINCT; injectivity "option"] THEN
  MESON_TAC[]);;

let S2N_IFL_LEGAL_LAST = prove
 (`!tr P cfg ss ms b m.
     tls_srv_legal P cfg ss ms (APPEND tr [EvMsg b m])
     ==> ?ms'. tls_srv_ok P cfg ss ms' b m`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[APPEND; tls_srv_legal] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_srv_legal] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let S2N_IFL_HS_LENGTH = prove
 (`!t body. LENGTH (tls_handshake (t:byte,body:byte list)) = 4 + LENGTH body`,
  REWRITE_TAC[tls_handshake; LENGTH; LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_IMX_FLIGHT_LEN = prove(S2N_IMX_FLIGHT_LEN_STMT,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              tls_srv_view; TLS_SRV_TRACE_ORDER] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_IFL_LEGAL_LAST) THEN
  REWRITE_TAC[tls_srv_ok] THEN
  DISCH_THEN(X_CHOOSE_THEN `ms':(byte list)list` MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_IFL_OPT_ALL_SOME) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) =
      `tls_decode tls_get_handshake (tls_handshake (mt,body))`)) THEN
  MP_TAC(ISPEC `y:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `b:byte list`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:byte list->num` o
    check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `tls_handshake (mt:byte,body:byte list)`)) THEN
  REWRITE_TAC[S2N_IFL_HS_LENGTH] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
