(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The handlers of the change_cipher_spec records and of the Finished        *)
(* messages lifted to the contracts of the top-level statement: from the     *)
(* committed theorem of each handler (its assumed statement, the only        *)
(* hypothesis of each lemma; for the Finished handlers the statement         *)
(* strengthened with the state of the hash workspace, in                     *)
(* s2n_tls13_server_finished_send_ws_spec.ml and the like) to the repaired   *)
(* contract of s2n_hsl_defs.ml, whose parameters are all those of the        *)
(* environment of the statement, for any stack window n that holds the frame *)
(* of the handler. The tactics are in s2n_hsl_ccs.ml (the change_cipher_spec *)
(* records), s2n_hsl_finsend.ml (the Finished message of the server) and     *)
(* s2n_hsl_finrecv.ml (the Finished message of the client), the facts about  *)
(* the invariant and the abstract machine in s2n_hsl_msg.ml, s2n_hsl_fin.ml  *)
(* and s2n_hsl_recv.ml.                                                      *)
(*                                                                           *)
(* The contracts of the senders (s2n_hs_ccs_send_contract_rep,               *)
(* s2n_hs_send_contract_rep) and of the receiver of the Finished message     *)
(* (s2n_hs_recv_contract_rep) have a ghost for what the handler keeps        *)
(* (kepto, the fields of the output stuffer out, of the handshake state and  *)
(* of the input side; kept, the fields of header_in, buffer_in, `in` and     *)
(* handshake.io and the bytes of handshake.io up to its write cursor): the   *)
(* statements of the lemmas are unchanged, the proofs show the equality at   *)
(* the return of a success from the frame of the theorem of the handler.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ccs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finsend.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finrecv.ml";;

(* the lemma: the contract of s2n_ccs_send                                  *)

let S2N_HSL_CCS_SEND_CONTRACT = prove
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
     176 <= sk + n
     ==> s2n_hs_ccs_send_contract_rep s2n_ccs_send
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg`,
  HSL_CCS_SEND_INTRO_TAC THEN
  HSL_LIFT_TAC hsl_ccs_send_thm THEN
  CONJ_TAC THENL
   [HSL_CCS_SEND_ANT_TAC;
    HSL_CCS_SEND_AFTER_TAC THEN
    CONJ_TAC THENL [HSL_CCS_SEND_POST_TAC; HSL_CCS_SEND_FRAME_TAC]]);;

(* the lemma: the contract of s2n_basic_ccs_recv                            *)

let S2N_HSL_CCS_RECV_CONTRACT = prove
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
     112 <= sk + n
     ==> s2n_hs_ccs_recv_contract_rep s2n_basic_ccs_recv
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg`,
  HSL_CCS_RECV_INTRO_TAC THEN
  HSL_LIFT_TAC hsl_ccs_recv_thm THEN
  CONJ_TAC THENL
   [HSL_CCS_RECV_ANT_TAC;
    HSL_CCS_RECV_AFTER_TAC THEN
    CONJ_TAC THENL [HSL_CCS_RECV_POST_TAC; HSL_CCS_RECV_FRAME_TAC]]);;

(* the lemma: the contract of s2n_tls13_server_finished_send (message type  *)
(* 20, not the ServerHello), from the statement strengthened with the state *)
(* of the hash workspace and the high water mark of handshake.io             *)

let S2N_HSL_FIN_SEND_CONTRACT = prove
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
     1248 <= n
     ==> s2n_hs_send_contract_rep s2n_tls13_server_finished_send
         (word 20) F
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg
         (\sp h g s. s2n_hsl_fin_foot pc imp hs12 sm12 pkv ka kl mds mdr mo
            blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
            outpf live sk n tlsb sp h g s)`,
  HSL_FIN_INTRO_TAC THEN HSL_FIN_GHOST_TAC THEN
  HSL_LIFT_TAC hsl_fin_thm THEN
  CONJ_TAC THENL [HSL_FIN_ANT_TAC; HSL_FIN_AFTER_TAC]);;


(* the lemma: the contract of s2n_tls13_client_finished_recv (message type  *)
(* 20), from the statement strengthened with the state of the hash          *)
(* workspace and the flags of handshake.io                                  *)

let S2N_HSL_FIN_RECV_CONTRACT = prove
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
     1280 <= n
     ==> s2n_hs_recv_contract_rep s2n_tls13_client_finished_recv
         (word 20)
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg
         (\sp h g body s. s2n_hsl_finr_foot pc imp hs12 sm12 pkv ka kl mds
            mdr mo blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol
            inpf outpf live sk n tlsb sp h g body s)`,
  HSL_FINR_INTRO_TAC THEN HSL_FINR_GHOST_TAC THEN
  HSL_LIFT_TAC hsl_finr_thm THEN
  CONJ_TAC THENL [HSL_FINR_ANT_TAC; HSL_FINR_AFTER_TAC]);;
