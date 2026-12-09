(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The handlers of the hello messages lifted to the contracts of the top-    *)
(* level statement: from the committed theorem of each handler (its assumed  *)
(* statement, and for the callbacks of the extension lists the assumed lemma *)
(* s2n_hssh_hrr_callbacks_spec.ml: they are the only hypotheses of each      *)
(* lemma) to the repaired contract s2n_hs_send_contract_rep of               *)
(* s2n_hsl_defs.ml. The tactics are in s2n_hssh_lift.ml, the facts about the *)
(* abstract machine in s2n_hssh_rfc.ml, the definitions of what the lifts    *)
(* need beyond the invariant in s2n_hssh_defs.ml.                            *)
(*                                                                           *)
(* S2N_HSSH_HRR_SEND_CONTRACT: s2n_server_hello_retry_send, the              *)
(* HelloRetryRequest (message type server_hello, sh = F), for any stack      *)
(* window n that holds the frame of the handler (65776 bytes below the stack *)
(* pointer at entry: 32 for its frame and 65744 for its callees, of which    *)
(* the library functions may use sk and the recreation of the transcript 880 *)
(* more, hence sk + 880 <= 65744). The hypotheses of the lemma are about the *)
(* environment, not about the code:                                          *)
(*  - s2n_hssh_data: the bytes of the writable data of the image that are    *)
(*    not relocated slots (the static initializers, and what s2n_init        *)
(*    leaves), implied by the environment s2n_srv_env;                       *)
(*  - s2n_hssh_regions: the pointers of the connection to the static objects *)
(*    of the library (the curve, the cipher suite), implied by the           *)
(*    invariant;                                                             *)
(*  - s2n_hssh_hrr_inv: what the invariant does not say at the position of   *)
(*    the HelloRetryRequest (the driver sends it for the first ClientHello   *)
(*    only; the key share of the client was not usable, so there is no key   *)
(*    object of the client and no kem group; the versions are TLS 1.3; the   *)
(*    cookie is empty; the extensions supported_versions and key_share were  *)
(*    requested; room in handshake.io; a session id of at most 32 bytes; the *)
(*    blob of handshake.io is neither the hashes block nor the secure        *)
(*    parameters; the ClientHello has a key_share extension with no entry    *)
(*    for the group of the connection), implied by the invariant and the     *)
(*    position (s2n_hssh_hrr_pos: the tables of the state machine give       *)
(*    HELLO_RETRY_MSG, the trace is the first ClientHello).                  *)
(*                                                                           *)
(* The foot of the lemma, s2n_hssh_hrr_foot, is the blindness hypothesis of  *)
(* the handler: the part of the invariant that the contract does not         *)
(* describe holds at every state that agrees with the entry state outside    *)
(* the regions that the handler writes (the stack window, the TLS block,     *)
(* AWS-LC's region, the hashes block, the stuffer blob, the fields of the    *)
(* connection) and whose region of AWS-LC has the same decoders; and the     *)
(* position of the driver (s2n_hssh_hrr_pos).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_lift.ml";;

(* the lemma: the contract of s2n_server_hello_retry_send (the message    *)
(* HelloRetryRequest)                                                      *)

let S2N_HSSH_HRR_SEND_CONTRACT_STMT =
 `!(n:num) (cbw:num) (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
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
     65776 <= sk + n /\ sk + 880 <= 65744 /\
     (!s. s2n_srv_env pc imp hs12 sm12 s ==> s2n_hssh_data pc mds s) /\
     (!h g s.
        s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
          cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
          h g s
        ==> s2n_hssh_regions pc conn s) /\
     (!h g s.
        s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
          cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
          h g s /\
        s2n_hssh_hrr_pos conn hs12 g s
        ==> s2n_hssh_hrr_inv conn g s)
     ==> s2n_hs_send_contract_rep s2n_server_hello_retry_send
         tls_msg_server_hello F
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
         SIGN dps xv xo dhv dho rko ro tl tt P cfg
         (s2n_hssh_hrr_foot n pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
            cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
            sk tlsb)`;;

let S2N_HSSH_HRR_SEND_CONTRACT = prove
 (S2N_HSSH_HRR_SEND_CONTRACT_STMT,
  HSSH_HRR_SETUP_TAC THENL [HSSH_HRR_ANT_TAC; HSSH_HRR_AFTER_TAC]);;
