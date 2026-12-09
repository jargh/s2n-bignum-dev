(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract of the handler of the ClientHello (S2N_HSL_CH_RECV_CONTRACT *)
(* of s2n_hsl_ch_spec.ml, message type 1 of the state machine of the server) *)
(* for s2n_establish_session, from the theorem of s2n_establish_session     *)
(* (s2n_establish_session_gen_spec.ml, with the carved model of the          *)
(* connection and of the configuration, the callee s2n_client_hello_recv    *)
(* discharged by s2n_contracts_discharged_es_gen.ml) and the lemmas of the   *)
(* layers of the lift (s2n_hsl_ch_*_spec.ml). The proof is the tactic        *)
(* S2N_HCD_RECV_TAC of s2n_hsl_ch_glue.ml: the entry state and the ghosts of *)
(* the statement (S2N_HSL_CH_ENTRY_TAC, S2N_HSL_CH_ESD2_RS2), the post of    *)
(* the call, the cases of its result (an error of one of the calls: the      *)
(* frame and the heap of the carved model; the flags with the SSLv2 bit set  *)
(* are excluded by the parse), and for the success the pool of the facts at *)
(* the exit and the instances of the lemmas of the layers (hcd_chain), from *)
(* which the invariant s2n_srv_inv_send_in, the keys kept and the position  *)
(* of the handshake in flight (s2n_srv_fl_pos) are assembled.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_glue.ml";;

let () = hcd_final := true;;

let S2N_HSL_CH_RECV_CONTRACT = prove
 (`!(n:num) (cbw:num) (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (sk:num) (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
   (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
   (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
   (sctx:int64) (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
   (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
   (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
   (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
   (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
   (dh:tls_dhf) (ptv:num->byte list->bool)
   (kct:num->byte list->num->byte list) (kss:num->byte list->num->byte list)
   (pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
   (mpc:num->int64->int64) (ksz:num->int32) (sko:num->N)
   (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32)
   (xv:num->int64->x509_obj option) (xo:num->X) (dhv:num->int64->bool)
   (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64) (tt:int64) (P:tls_prims)
   (cfg:tls_cfg).
     1360 <= n /\ 65888 <= sk + n
     ==> s2n_hs_recv_contract_rep s2n_establish_session
         (word 1)
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg
         (\sp h g body s. T)`,
  S2N_HCD_RECV_TAC);;
