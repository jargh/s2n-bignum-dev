(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contracts of AWS-LC's EVP functions (crypto_kex_contracts.ml) and of  *)
(* the allocator (utils/alloc_contract.ml) are parametrized by the number sk *)
(* of bytes of stack that the function may use below its return address: the *)
(* function is assumed to modify only that window (word_sub stackpointer     *)
(* (word sk), sk) of the stack besides what the contract says, and the       *)
(* contract asks the window to be apart from the regions of the environment. *)
(* A contract for a smaller window is a stronger statement about the         *)
(* function: with sk <= w, the contract for sk implies the contract for w    *)
(* (the same function modifies a smaller region, and the precondition of     *)
(* the contract for w gives that of the contract for sk, since the window of *)
(* sk lies inside that of w). The statements below say so for every contract *)
(* that the key share callbacks (s2n_client_key_share_recv_kv_spec.ml and    *)
(* s2n_client_key_share_recv_gen_kv_spec.ml take the contracts at the window *)
(* 2000) use, and for the other EVP contracts of crypto_kex_contracts.ml     *)
(* with a window: a theorem about a library whose functions use at most      *)
(* sk <= 2000 bytes of stack gets the contracts at 2000 from those at sk by  *)
(* these lemmas (instantiate w with 2000). The contracts of memset, memmove  *)
(* and __tls_get_addr have no window. They are lemmas about the definitions  *)
(* of the contracts, with no code: the statements here (S2N_SKM_..._STMT)    *)
(* are proved in s2n_skmono_proof.ml, which the users need (the statements   *)
(* have the type variables K and H of the contracts, so they cannot be       *)
(* assumed as specs).                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;

let S2N_SKM_EVP_PKEY_NEW_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_new_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_new_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_SET_TYPE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_set_type_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_set_type_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_SET1_TLS_ENCODEDPOINT_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K)
    (pt:num->byte list->byte list).
     sk <= w /\
     evp_pkey_set1_tls_encodedpoint_contract f ea el ev sk ka kl kv ko pt
     ==> evp_pkey_set1_tls_encodedpoint_contract f ea el ev w ka kl kv ko pt`;;

let S2N_SKM_EVP_PKEY_CTX_NEW_ID_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_ctx_new_id_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_ctx_new_id_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_CTX_INIT_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_ctx_init_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_ctx_init_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_CTX_SET_EC_PARAMGEN_CURVE_NID_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_ctx_set_ec_paramgen_curve_nid_contract f ea el ev w ka kl
          kv ko`;;

let S2N_SKM_EVP_PKEY_PARAMGEN_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_paramgen_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_paramgen_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_CTX_FREE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_ctx_free_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_ctx_free_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_FREE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_free_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_free_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_MALLOC_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num)
    (regions:(int64#num)list) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H).
     sk <= w /\ malloc_contract f ea el ev sk regions heap_repr live alloc
     ==> malloc_contract f ea el ev w regions heap_repr live alloc`;;

let S2N_SKM_FREE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num)
    (regions:(int64#num)list) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (free:H->int64->H).
     sk <= w /\ free_contract f ea el ev sk regions heap_repr live free
     ==> free_contract f ea el ev w regions heap_repr live free`;;

let S2N_SKM_EVP_PKEY_CTX_NEW_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_ctx_new_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_ctx_new_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_KEYGEN_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_keygen_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_keygen_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_DERIVE_SET_PEER_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_derive_set_peer_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_derive_set_peer_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_GET1_EC_KEY_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K).
     sk <= w /\ evp_pkey_get1_ec_key_contract f ea el ev sk ka kl kv ko
     ==> evp_pkey_get1_ec_key_contract f ea el ev w ka kl kv ko`;;

let S2N_SKM_EVP_PKEY_GET1_TLS_ENCODEDPOINT_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (ko:num->K)
    (pub:num->num->byte list).
     sk <= w /\
     evp_pkey_get1_tls_encodedpoint_contract f ea el ev sk ka kl kv ko pub
     ==> evp_pkey_get1_tls_encodedpoint_contract f ea el ev w ka kl kv ko
          pub`;;
