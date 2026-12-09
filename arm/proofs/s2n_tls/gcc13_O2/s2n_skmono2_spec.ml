(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Monotonicity in the window of stack for the contracts of the digest       *)
(* group (crypto_contracts.ml: EVP_MD_CTX_new, _free, _reset, _copy_ex, _md  *)
(* and _size, EVP_DigestInit_ex, _Update, _Final_ex and _FinalXOF) and of    *)
(* the AEAD group (crypto_aead_contracts.ml: the algorithms, EVP_AEAD_CTX_   *)
(* zero, _init, _seal, _open, _cleanup and _free, OPENSSL_malloc and the     *)
(* cipher contexts): as in s2n_skmono_spec.ml for the key agreement          *)
(* functions, the contract for a window sk gives the contract for every      *)
(* larger window w. The environment of the top-level theorem has these       *)
(* groups at the small window (s2n_lib_small of toplevel_env.ml, window      *)
(* 3072), and a statement that needs them at a window of its own (the        *)
(* lookup in the domain-name map, 4096 less 352; the record layer, 4032 and  *)
(* 3568 less 64) takes them with these lemmas at the window it needs. They   *)
(* are lemmas about the definitions of the contracts, with no code; the      *)
(* statements (S2N_SKM2_..._STMT) are proved in s2n_skmono2_proof.ml, which  *)
(* the users need (they have the type variable K of the contracts, so they   *)
(* cannot be assumed as specs).                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;

let S2N_SKM2_EVP_MD_CTX_NEW_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K).
     sk <= w /\ evp_md_ctx_new_contract f ea el ev sk ka kl mdr ko
     ==> evp_md_ctx_new_contract f ea el ev w ka kl mdr ko`;;

let S2N_SKM2_EVP_MD_CTX_FREE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K).
     sk <= w /\ evp_md_ctx_free_contract f ea el ev sk ka kl mdr ko
     ==> evp_md_ctx_free_contract f ea el ev w ka kl mdr ko`;;

let S2N_SKM2_EVP_MD_CTX_RESET_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K).
     sk <= w /\ evp_md_ctx_reset_contract f ea el ev sk ka kl mdr ko
     ==> evp_md_ctx_reset_contract f ea el ev w ka kl mdr ko`;;

let S2N_SKM2_EVP_MD_CTX_COPY_EX_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K).
     sk <= w /\ evp_md_ctx_copy_ex_contract f ea el ev sk ka kl mdr ko
     ==> evp_md_ctx_copy_ex_contract f ea el ev w ka kl mdr ko`;;

let S2N_SKM2_EVP_MD_CTX_MD_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (mds:num->int64).
     sk <= w /\ evp_md_ctx_md_contract f ea el ev sk ka kl mdr mds
     ==> evp_md_ctx_md_contract f ea el ev w ka kl mdr mds`;;

let S2N_SKM2_EVP_MD_CTX_SIZE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (HL:num->num).
     sk <= w /\ evp_md_ctx_size_contract f ea el ev sk ka kl mdr HL
     ==> evp_md_ctx_size_contract f ea el ev w ka kl mdr HL`;;

let S2N_SKM2_EVP_DIGESTINIT_EX_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) (mds:num->int64).
     sk <= w /\ evp_digestinit_ex_contract f ea el ev sk ka kl mdr ko mds
     ==> evp_digestinit_ex_contract f ea el ev w ka kl mdr ko mds`;;

let S2N_SKM2_EVP_DIGESTUPDATE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K).
     sk <= w /\ evp_digestupdate_contract f ea el ev sk ka kl mdr ko
     ==> evp_digestupdate_contract f ea el ev w ka kl mdr ko`;;

let S2N_SKM2_EVP_DIGESTFINAL_EX_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K)
    (H:num->byte list->byte list) (HL:num->num).
     sk <= w /\ evp_digestfinal_ex_contract f ea el ev sk ka kl mdr ko H HL
     ==> evp_digestfinal_ex_contract f ea el ev w ka kl mdr ko H HL`;;

let S2N_SKM2_EVP_DIGESTFINALXOF_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K)
    (H:num->byte list->byte list) (HL:num->num).
     sk <= w /\ evp_digestfinalxof_contract f ea el ev sk ka kl mdr ko H HL
     ==> evp_digestfinalxof_contract f ea el ev w ka kl mdr ko H HL`;;

let S2N_SKM2_EVP_AEAD_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aead:int64).
     sk <= w /\ evp_aead_contract f ea el ev sk ka kl aeadv blkv cipv ko aead
     ==> evp_aead_contract f ea el ev w ka kl aeadv blkv cipv ko aead`;;

let S2N_SKM2_EVP_AEAD_CTX_ZERO_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K).
     sk <= w /\ evp_aead_ctx_zero_contract f ea el ev sk ka kl aeadv blkv cipv
          ko
     ==> evp_aead_ctx_zero_contract f ea el ev w ka kl aeadv blkv cipv ko`;;

let S2N_SKM2_EVP_AEAD_CTX_INIT_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) (aeads:num->int64).
     sk <= w /\ evp_aead_ctx_init_contract f ea el ev sk ka kl aeadv blkv cipv
          ko aeads
     ==> evp_aead_ctx_init_contract f ea el ev w ka kl aeadv blkv cipv ko
          aeads`;;

let S2N_SKM2_EVP_AEAD_CTX_SEAL_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list).
     sk <= w /\ evp_aead_ctx_seal_contract f ea el ev sk ka kl aeadv blkv cipv
          ko SEAL
     ==> evp_aead_ctx_seal_contract f ea el ev w ka kl aeadv blkv cipv ko
          SEAL`;;

let S2N_SKM2_EVP_AEAD_CTX_OPEN_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K)
    (OPEN:num->byte list->byte list->byte list->byte list-> (byte list)option).
     sk <= w /\ evp_aead_ctx_open_contract f ea el ev sk ka kl aeadv blkv cipv
          ko OPEN
     ==> evp_aead_ctx_open_contract f ea el ev w ka kl aeadv blkv cipv ko
          OPEN`;;

let S2N_SKM2_EVP_AEAD_CTX_CLEANUP_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K).
     sk <= w /\ evp_aead_ctx_cleanup_contract f ea el ev sk ka kl aeadv blkv
          cipv ko
     ==> evp_aead_ctx_cleanup_contract f ea el ev w ka kl aeadv blkv cipv ko`;;

let S2N_SKM2_EVP_AEAD_CTX_FREE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K).
     sk <= w /\ evp_aead_ctx_free_contract f ea el ev sk ka kl aeadv blkv cipv
          ko
     ==> evp_aead_ctx_free_contract f ea el ev w ka kl aeadv blkv cipv ko`;;

let S2N_SKM2_OPENSSL_MALLOC_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K).
     sk <= w /\ openssl_malloc_contract f ea el ev sk ka kl aeadv blkv cipv ko
     ==> openssl_malloc_contract f ea el ev w ka kl aeadv blkv cipv ko`;;

let S2N_SKM2_EVP_CIPHER_CTX_NEW_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K).
     sk <= w /\ evp_cipher_ctx_new_contract f ea el ev sk ka kl aeadv blkv cipv
          ko
     ==> evp_cipher_ctx_new_contract f ea el ev w ka kl aeadv blkv cipv ko`;;

let S2N_SKM2_EVP_CIPHER_CTX_FREE_STMT =
 `!(f:int64) (ea:int64) (el:num) (ev:num) (sk:num) (w:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K).
     sk <= w /\ evp_cipher_ctx_free_contract f ea el ev sk ka kl aeadv blkv
          cipv ko
     ==> evp_cipher_ctx_free_contract f ea el ev w ka kl aeadv blkv cipv ko`;;
