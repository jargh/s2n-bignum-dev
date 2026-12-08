(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The precondition of the change_cipher_spec send handler at a head state   *)
(* of the driver (S2N_IMW_CCS_PRE of s2n_negotiate_impl_write_spec.ml): a    *)
(* lemma about definitions. At a head state with nothing in flight, no       *)
(* handshake bytes pending and the handshake not complete, the invariant of  *)
(* the drivers gives the invariant inside a call (the memory part with the   *)
(* pending bytes in the form of the receive handlers, the internal part with *)
(* the secrets as between calls: the other alternative of s2n_drv_secrets    *)
(* needs the client's Finished in the trace), the empty handshake.io (the    *)
(* state of handshake.io with no handshake bytes: the cursors are 0) and     *)
(* the room that the handler needs (s2n_hsl_hio_ok, from s2n_int_hio).       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let S2N_IMW_BYTELIST_NIL = prove
 (`!(a:int64) n (s:armstate). read (memory :> bytelist(a,n)) s = [] ==> n = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_RDLIST] THEN
  DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
  REWRITE_TAC[LENGTH; LENGTH_BYTELIST_OF_NUM]);;

(* the empty handshake.io: from the state of the bytes read with none left *)

let S2N_IMW_HS_IN_NIL_IO_MSG = prove
 (`!(conn:int64) (s:armstate).
     s2n_srv_hs_in conn [] s ==> s2n_srv_io_msg conn [] s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_hs_in; s2n_srv_io_msg; LET_DEF; LET_END_DEF; LENGTH] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP S2N_IMW_BYTELIST_NIL th)) THEN
  REWRITE_TAC[S2N_RDLIST; bytelist_of_num; GSYM VAL_EQ_0] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let imwcp_head th =
  try fst(dest_const(fst(strip_comb(concl th)))) with Failure _ -> "";;

let S2N_IMW_CCS_PRE_PROVED = prove(S2N_IMW_CCS_PRE_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if imwcp_head th = "s2n_drv_mem"
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_drv_mem] th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if imwcp_head th = "s2n_drv_int_core"
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE
      [ASSUME `~(tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 2)`;
       s2n_drv_int_core; s2n_drv_secrets] th))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_srv_inv_send_in; s2n_srv_mem_in; s2n_srv_pending_in_h] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           REWRITE_TAC[s2n_srv_int_core] THEN REPEAT CONJ_TAC THEN
           FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM(fun th ->
      if imwcp_head th = "s2n_srv_io_state"
      then ACCEPT_TAC(MATCH_MP S2N_IMW_HS_IN_NIL_IO_MSG
        (CONJUNCT1(REWRITE_RULE
          [s2n_srv_io_state; ASSUME `tls_g_fl (g:tls_ghost) = []`;
           ASSUME `tls_g_hb (g:tls_ghost) = []`] th)))
      else NO_TAC);
    FIRST_ASSUM(fun th ->
      if imwcp_head th = "s2n_int_hio"
      then ACCEPT_TAC(MATCH_MP S2N_HSL_HIO_OK_OF_INT_HIO
        (CONJ th (ASSUME
          `~(tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 2)`)))
      else NO_TAC)]);;
