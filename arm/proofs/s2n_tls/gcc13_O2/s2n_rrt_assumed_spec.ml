(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The hypotheses of the proof of the call of s2n_read_full_record of        *)
(* s2n_handshake_read_io (S2N_RIO_RD_TLS, s2n_rio_rd_tls_proof.ml) that      *)
(* are statements of other files or of the environment, assumed with the    *)
(* text of the lemma (the link discharges those that have a lemma):          *)
(*                                                                           *)
(*  - S2N_RRT_BLINDING_EK: S2N_BLINDING_CONTRACT_EK_DISCHARGE of             *)
(*    s2n_contracts_discharged_blinding_ek.ml (the contract of the error     *)
(*    blinding, for the decoder type R of AWS-LC's region of the random      *)
(*    number generator).                                                     *)
(*  - S2N_RRT_AEAD_AESGCM, S2N_RRT_AEAD_CHACHA: S2N_RECORD_PARSE_AEAD_       *)
(*    DECRYPT_AES_GCM and _CHACHA20_POLY1305 of s2n_record_parse_aead_proof. *)
(*    ml, at the decoder type K+L of the read (the sum of the decoders of    *)
(*    the digest group and of the AEAD group): the decrypt functions of the  *)
(*    AEAD ciphers meet the contract of s2n_record_parse_aead for the open   *)
(*    of AWS-LC.                                                             *)
(*  - S2N_RRT_AEAD_KEEPS: the tie of the decoder ao of the AEAD group in     *)
(*    s2n_lib_ties lacks the private key objects pkv, the signing contexts  *)
(*    scv and sko of AWS-LC (true of the library: an AEAD call does not      *)
(*    touch them): until the tie has them (the change of the environment of  *)
(*    the windows), this is the consequence of the ties that the record      *)
(*    layer needs to keep the configuration after a protected record.        *)
(*  - the contract of the default clock for the clock callback of the       *)
(*    configuration, at the environment of the driver, is not assumed any    *)
(*    more: with the repaired clock contract (its GOT slot cgf as a state    *)
(*    fact of the precondition) it is a lemma of s2n_rrt_env_clock_proof.ml. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_heap_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_spec.ml";;

let S2N_RRT_BLINDING_EK_STMT =
 `!pc tga msf nsf rpf tlsb ea el ev conn cfg clk ctx fr frl ka kl
    (ko:num->R) cgf.
     s2n_blinding_contract_ek_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) pc tga msf nsf rpf
      tlsb ea el ev conn cfg clk ctx fr frl ka kl ko cgf`;;

let S2N_RRT_AEAD_AESGCM_STMT =
 `!pc tga opf sk tlsb ea el ev ka kl
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K+L)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option).
     evp_aead_ctx_open_contract opf ea el ev sk ka kl aeadv blkv cipv ko
                                OPEN /\
     sk + 64 <= 4096
     ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2
          (word(pc + s2n_aead_cipher_aes_gcm_decrypt)) 4096 pc tga opf tlsb
          ea el ev ka kl aeadv blkv cipv ko OPEN`;;

let S2N_RRT_AEAD_CHACHA_STMT =
 `!pc tga opf sk tlsb ea el ev ka kl
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K+L)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option).
     evp_aead_ctx_open_contract opf ea el ev sk ka kl aeadv blkv cipv ko
                                OPEN /\
     sk + 64 <= 4096
     ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2
          (word(pc + s2n_aead_chacha20_poly1305_decrypt)) 4096 pc tga opf
          tlsb ea el ev ka kl aeadv blkv cipv ko OPEN`;;

let S2N_RRT_AEAD_KEEPS_STMT =
 `!mdr mo aeadv blkv cipv ao kv kko pkv scv sko xv xo dhv dho rko ro.
    s2n_lib_ties mdr (mo:num->K) aeadv blkv cipv (ao:num->L) kv
                 (kko:num->M) pkv scv (sko:num->N) xv (xo:num->X) dhv
                 (dho:num->D) (rko:num->R) (ro:num->Q)
    ==> !m1 m2. ao m1 = ao m2
                ==> pkv m1 = pkv m2 /\ scv m1 = scv m2 /\ sko m1 = sko m2`;;

let S2N_RRT_BLINDING_EK = assume_spec S2N_RRT_BLINDING_EK_STMT;;
let S2N_RRT_AEAD_AESGCM = assume_spec S2N_RRT_AEAD_AESGCM_STMT;;
let S2N_RRT_AEAD_CHACHA = assume_spec S2N_RRT_AEAD_CHACHA_STMT;;
let S2N_RRT_AEAD_KEEPS = assume_spec S2N_RRT_AEAD_KEEPS_STMT;;
