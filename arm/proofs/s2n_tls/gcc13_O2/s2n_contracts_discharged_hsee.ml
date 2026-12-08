(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The handlers of the EncryptedExtensions, Certificate and                  *)
(* CertificateVerify messages of the server lifted to the repaired contract  *)
(* s2n_hs_send_contract_rep of the top-level statement (s2n_hsl_defs.ml):    *)
(* from the committed theorem of each handler (its assumed statement; the    *)
(* only hypotheses of each lemma are the statements of the theorems of the   *)
(* handler and of its callbacks) to the contract, for any stack window n     *)
(* that holds the frame of the handler. The foot of each handler (the        *)
(* hypothesis of blindness of the rest of the invariant, and the facts that  *)
(* the invariant does not give) is defined in s2n_hsee_defs.ml,              *)
(* s2n_hsee_cert_defs.ml and s2n_hsee_cv_defs.ml.                            *)
(*                                                                           *)
(* The lift of a handler: the ghost values of its theorem (the bytes of the  *)
(* connection and of the library's data, the fields of handshake.io) are the *)
(* values read at the entry state; the antecedent of the theorem and its     *)
(* precondition are shown at the entry state from the invariant and the      *)
(* foot; the postcondition of the contract from that of the theorem: the     *)
(* message in handshake.io is a legal message of the abstract machine (the   *)
(* invariant holds at the state with the message in flight), the stuffer     *)
(* has advanced over it, the rest of the invariant holds by the blindness    *)
(* hypothesis, the frame of the theorem is subsumed by that of the contract. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_cert_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_cv_lift.ml";;

(* ------------------------------------------------------------------------- *)
(* s2n_encrypted_extensions_send, the handler of the EncryptedExtensions     *)
(* message (type 8): it writes the extension list of the connection (the     *)
(* server_name and the application protocol, when the ClientHello has them   *)
(* and the connection has them to send) after the header of the message in   *)
(* handshake.io. The theorem of the handler is S2N_HSEE_EE_SEND_FLAGS        *)
(* (s2n_hsee_ee_flags_spec.ml: that of s2n_encrypted_extensions_send_spec.ml *)
(* with the callbacks of the list by their key-carrying contracts and the    *)
(* flags byte of handshake.io in the outcome), whose callbacks are those of  *)
(* S2N_HSEE_EES_JCALLBACKS (s2n_hsee_ee_callbacks_spec.ml: their facts about *)
(* the slot of strlen and the configuration are facts about the data         *)
(* segment of the library and the configuration, not about the environment   *)
(* region). The hypotheses of the lemma are those two statements. The stack  *)
(* window needed is 65712 bytes.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_EE_SEND_CONTRACT_STMT =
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
     65712 <= sk + n
     ==> s2n_hs_send_contract_rep s2n_encrypted_extensions_send
         tls_msg_encrypted_extensions F
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg
         (s2n_hsee_ee_foot pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
            cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
            tlsb sk n)`;;

let S2N_HSEE_EE_SEND_CONTRACT = prove
 (S2N_HSEE_EE_SEND_CONTRACT_STMT,
  hsee_intro_tac THEN hsee_ghost_tac THEN
  GHOST_INTRO_TAC `fflags:byte`
   `read (memory :> bytes8
           (word(cc DIV 2 EXP (8 * s2n_connection__config)):int64))` THEN
  GHOST_INTRO_TAC `xvc:num`
   `read (memory :> bytes(word(cc DIV 2 EXP (8 * s2n_connection__config)):
                           int64,s2n_config_size))` THEN
  HSL_LIFT_TAC hsee_ee_inst THEN
  CONJ_TAC THENL [HSEE_EE_PRE_TAC; HSEE_EE_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* s2n_server_cert_send, the handler of the Certificate message (type 11):   *)
(* it writes the empty request context and the certificate_list of the       *)
(* chain of the certificate of the connection (the certificate of the stored *)
(* choice), with the empty extension blocks (the chain and key has no OCSP   *)
(* response and no list of timestamps, so that the callbacks of the list     *)
(* certificate_extensions send nothing), after the header of the message in  *)
(* handshake.io. The stack window needed is 528 bytes.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_CERT_SEND_CONTRACT_STMT =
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
     528 <= sk + n
     ==> s2n_hs_send_contract_rep s2n_server_cert_send
         tls_msg_certificate F
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg
         (s2n_hsee_cert_foot pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
            cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
            tlsb sk n)`;;

let S2N_HSEE_CERT_SEND_CONTRACT = prove
 (S2N_HSEE_CERT_SEND_CONTRACT_STMT,
  hsee_intro_tac THEN hsee_ghost_tac THEN
  GHOST_INTRO_TAC `chk:int64`
   `read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake_params__our_chain_and_key)))` THEN
  GHOST_INTRO_TAC `cch:int64` `read (memory :> bytes64 chk)` THEN
  GHOST_INTRO_TAC `cxv:num` `read (memory :> bytes(chk,88))` THEN
  HSEE_EXISTS3_TAC hsee_cert_rel THEN
  CONJ_TAC THENL
   [HSEE_CERT_EXISTS_TAC;
    MAP_EVERY X_GEN_TAC [`cert:tls_cert`; `chain:(int64#byte list)list`;
                         `cdata:int64->int64`] THEN
    HSL_LIFT_TAC hsee_cert_inst THEN
    CONJ_TAC THENL [HSEE_CERT_PRE_TAC; HSEE_CERT_POST_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* s2n_tls13_cert_verify_send, the handler of the CertificateVerify message  *)
(* (type 15): it writes the signature scheme of the connection and the       *)
(* signature, with the private key of the chain and key, of the content of   *)
(* RFC 8446, 4.4.3 (64 spaces, the context string of the server, a 0 byte    *)
(* and the Transcript-Hash of the messages up to the Certificate) after the  *)
(* header of the message in handshake.io. The stack window needed is 2992    *)
(* bytes (below the stack of the library, sk). The theorem of the handler is *)
(* stated for structures apart from the regions of the allocator, so the     *)
(* lemma carves the six blocks of the foot out of the allocator model        *)
(* (s2n_hsee_carve.ml). The hypotheses of the lemma are the statement of the *)
(* handler (with the decoder of AWS-LC's region of the type N instead of the *)
(* type variable K of the committed statement) and those of the callees of   *)
(* s2n_tls13_keys_from_conn and s2n_tls13_keys_free that the discharge       *)
(* lemmas of their proofs assume (the contracts of the keys, for the         *)
(* triple of the decoders of the theorem).                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_CV_SEND_CONTRACT_STMT =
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
     2992 <= n
     ==> s2n_hs_send_contract_rep s2n_tls13_cert_verify_send
         tls_msg_certificate_verify F
         n cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol
         eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions
         align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
         aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
         dps xv xo dhv dho rko ro tl tt P cfg
         (s2n_hsee_cv_foot pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
            cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
            regions scv sko ksz tlsb sk n)`;;

let S2N_HSEE_CV_SEND_CONTRACT = prove
 (S2N_HSEE_CV_SEND_CONTRACT_STMT, HSEE_CV_LEMMA_TAC);;
