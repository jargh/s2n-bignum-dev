(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The call of s2n_read_full_record of s2n_handshake_read_io (RD) from its   *)
(* two parts: the streams that start with a byte of 128 or more or whose    *)
(* header has a length above 16384, and the ghost states in the class X14    *)
(* (RD_SPECIAL), and the others (RD_TLS).                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_lemmas.ml";;

let S2N_RIO_RD =
  let c = `\s:armstate. s2n_rio_cond_ssl2 g \/ s2n_rio_cond_x11 g \/
                        tls_x14 P cfg (tls_g_R g) (tls_g_S g)` in
  prove
   (S2N_RIO_RD_STMT,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    W(fun (asl,w) ->
      let h0 = snd(find (fun (_,th) -> concl th = s2n_rio_hyps) asl) in
      let tls_th = MP (SPECL s2n_rio_vars S2N_RIO_RD_TLS) h0
      and spl_th = MP (SPECL s2n_rio_vars S2N_RIO_RD_SPECIAL) h0 in
      let args th = snd(strip_comb(concl th)) in
      let ps = el 1 (args spl_th) and qs = el 2 (args spl_th)
      and pt = el 1 (args tls_th) and qt = el 2 (args tls_th) in
      MATCH_MP_TAC S2N_RIO_ENSURES_CASES THEN EXISTS_TAC c THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
        EXISTS_TAC ps THEN EXISTS_TAC qs THEN
        REPEAT CONJ_TAC THENL
         [GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT;
          GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT;
          ACCEPT_TAC spl_th];
        MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
        EXISTS_TAC pt THEN EXISTS_TAC qt THEN
        REPEAT CONJ_TAC THENL
         [GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT;
          GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT;
          ACCEPT_TAC tls_th]]));;
