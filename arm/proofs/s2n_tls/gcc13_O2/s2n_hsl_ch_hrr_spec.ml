(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The HelloRetryRequest of the trace of the abstract machine, for the lift  *)
(* of s2n_establish_session (package D3b): a statement of the choices file   *)
(* (s2n_hsl_ch_choices_proof.ml) that the later parts of the lift use, as an *)
(* assumed statement of its own, so that a session needs only this spec.     *)
(*                                                                           *)
(* If the trace of the machine (the abstract invariant at the entry of the   *)
(* handler of a ClientHello) has messages of the shape that the lift allows  *)
(* (S2N_HCP_MS_SHAPE: none, or a ClientHello and a HelloRetryRequest), has   *)
(* some messages and the HelloRetryRequest has no cookie (tls_hrr_nocookie), *)
(* then the messages are exactly two, m1 and m2, and m2 decodes as a         *)
(* ServerHello hrr that is a HelloRetryRequest (tls_sh_is_hrr) with a group  *)
(* g0 (the group of its key_share extension) and no cookie. The proof (in    *)
(* s2n_hsl_ch_hrr_proof.ml, that of the choices file repeated) reads the     *)
(* legality of the trace (tls_srv_legal): the second message is accepted by  *)
(* the machine as a HelloRetryRequest (tls_srv_hrr_ok).                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_choices_spec.ml";;

let S2N_HCC_HRR_FACTS_STMT =
 `!P cfg (ss:byte list) (tr:tls_ev list) (st:tls_server_state).
    tls_srv_trace P cfg ss tr st /\
    S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\ ~(tls_ev_msgs tr = []) /\
    tls_hrr_nocookie (tls_ev_msgs tr)
    ==> ?m1 m2 hrr g0. tls_ev_msgs tr = [m1;m2] /\
          tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 =
          SOME hrr /\
          tls_sh_is_hrr hrr /\ tls_hrr_group hrr = SOME g0 /\
          tls_hrr_cookie hrr = NONE`;;

let S2N_HCC_HRR_FACTS = assume_spec S2N_HCC_HRR_FACTS_STMT;;
