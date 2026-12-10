(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lift of the handler s2n_server_hello_send to the contract of the top- *)
(* level statement (s2n_hs_send_contract_rep of s2n_hsl_defs.ml): from its   *)
(* assumed fair statement (s2n_hssh_sh_fair_spec.ml) and the assumed lemma   *)
(* of the callbacks of its extension list with the KEM parameters kept       *)
(* (S2N_HSSH_SH_KEM_KEEP of s2n_hssh_sh_kem_keep_spec.ml: the lemma of       *)
(* s2n_hssh_server_hello_send_kx_callbacks_spec.ml with one clause more in   *)
(* the relation of the key share callback, D1b-xv), which are the only       *)
(* hypotheses of the lemma. The tactics are in s2n_hssh_sh_lift.ml, the      *)
(* facts about the abstract machine in s2n_hssh_sh_rfc.ml, the definitions   *)
(* of what the lift needs beyond the invariant in s2n_hssh_sh_defs.ml (the   *)
(* HelloRetryRequest lift is in s2n_contracts_discharged_hssh.ml).           *)
(*                                                                           *)
(* S2N_HSSH_SH_SEND_CONTRACT: s2n_server_hello_send, the ServerHello         *)
(* (message type server_hello, sh = T), for any stack window n that holds    *)
(* the frame of the handler (65888 bytes below the stack pointer at entry),  *)
(* with the stack bound sk + 352 <= 65536 of the callbacks. The hypotheses   *)
(* of the lemma are about the environment, not about the code:               *)
(*  - rand_public_bytes_fair_contract: the contract of the random generator  *)
(*    of AWS-LC with the clause that its bytes are not the random of a       *)
(*    HelloRetryRequest (s2n_hssh_get_public_random_data_fair_spec.ml; the   *)
(*    theorem of the generator says nothing about the bytes);                *)
(*  - s2n_hssh_pkv_tie and s2n_hssh_pkv_kv: a signing key of the             *)
(*    configuration (what the decoder pkv of AWS-LC's region sees) is a non- *)
(*    NULL object that the key agreement decoder kv also sees, and the key   *)
(*    agreement calls keep the signing keys of the other pointers (to move   *)
(*    into the ties of the environment);                                     *)
(*  - s2n_hssh_data, s2n_hssh_sh_data and s2n_hssh_regions: the library      *)
(*    state of the image that the committed theorems read (implied by the    *)
(*    environment s2n_srv_env and the invariant);                            *)
(*  - s2n_hssh_sh_inv: what the invariant does not say at the position of    *)
(*    the ServerHello (the versions are TLS 1.3, the extensions              *)
(*    supported_versions and key_share were requested, no pre-shared key,    *)
(*    the key object of the server and the hybrid and KEM slots are NULL,    *)
(*    room in handshake.io, a session id of at most 32 bytes, the blob of    *)
(*    handshake.io is not the secure parameters, the policy and its KEM list *)
(*    are static objects of the image);                                      *)
(*  - s2n_hssh_sh_peer: the key object of the client is the public key of    *)
(*    the share of the ClientHello for the group of the connection, whose    *)
(*    curve is a static object of the image.                                 *)
(*                                                                           *)
(* The foot of the lemma, s2n_hssh_sh_foot, is the blindness hypothesis of   *)
(* the handler: the part of the invariant that the contract does not         *)
(* describe holds at every state that agrees with the entry state outside    *)
(* the regions that the handler writes (the stack window, the TLS block,     *)
(* AWS-LC's region, the blob of the stuffer, the fields of the connection)   *)
(* and outside the free space of the allocator, and whose region of AWS-LC   *)
(* has the same decoders; the position of the driver (s2n_hssh_sh_pos: the   *)
(* tables of the state machine give SERVER_HELLO, the trace is the first     *)
(* ClientHello alone, so a ServerHello after a HelloRetryRequest is another  *)
(* case); and the configuration is apart from the regions of the allocator,  *)
(* the stack and the thread-local block (s2n_hssh_cfg_apart).                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_lift.ml";;

(* the lemma: the contract of s2n_server_hello_send (the message         *)
(* ServerHello)                                                           *)

let S2N_HSSH_SH_SEND_CONTRACT_STMT =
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
     65888 <= sk + n /\ sk + 352 <= 65536 /\
     rand_public_bytes_fair_contract (imp "RAND_public_bytes") ea el ev sk
      ka kl rko /\
     s2n_hssh_pkv_tie kv kko pkv /\ s2n_hssh_pkv_kv kv pkv /\
     (!s. s2n_srv_env pc imp hs12 sm12 s ==> s2n_hssh_data pc mds s) /\
     (!s. s2n_srv_env pc imp hs12 sm12 s ==> s2n_hssh_sh_data pc s) /\
     (!h g s. s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
       cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
              ==> s2n_hssh_regions pc conn s) /\
     (!h g s. s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
       cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
              s2n_hssh_sh_pos conn hs12 g s
              ==> s2n_hssh_sh_inv pc conn g s) /\
     (!h g s. s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
       cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
              s2n_hssh_sh_pos conn hs12 g s
              ==> s2n_hssh_sh_peer P ka kl kv conn g s)
     ==> s2n_hs_send_contract_rep s2n_server_hello_send
         tls_msg_server_hello T
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc
   fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
   heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL
   OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv
   dho rko ro tl tt P cfg
         (s2n_hssh_sh_foot n pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
           P cfg conn recvf
      sendf rctx sctx io iol inpf outpf live sk tlsb regions)`;;

let S2N_HSSH_SH_SEND_CONTRACT = prove
 (S2N_HSSH_SH_SEND_CONTRACT_STMT,
  HSSH_SH_SETUP_TAC THENL [HSSH_SH_ANT_TAC; HSSH_SH_AFTER_TAC]);;
