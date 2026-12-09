(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lemmas of s2n_skmono2_spec.ml: the tactic                    *)
(* S2N_SKM_CONTRACT_TAC of s2n_skmono_proof.ml (unfold both contracts,       *)
(* instantiate the contract for sk at the state variables of that for w,     *)
(* prove its precondition from the one for w with the lemmas about windows,  *)
(* and subsume the frame) proves each of them.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono_proof.ml";;

let S2N_SKM2_EVP_MD_CTX_NEW = prove
 (S2N_SKM2_EVP_MD_CTX_NEW_STMT,
  S2N_SKM_CONTRACT_TAC evp_md_ctx_new_contract);;

let S2N_SKM2_EVP_MD_CTX_FREE = prove
 (S2N_SKM2_EVP_MD_CTX_FREE_STMT,
  S2N_SKM_CONTRACT_TAC evp_md_ctx_free_contract);;

let S2N_SKM2_EVP_MD_CTX_RESET = prove
 (S2N_SKM2_EVP_MD_CTX_RESET_STMT,
  S2N_SKM_CONTRACT_TAC evp_md_ctx_reset_contract);;

let S2N_SKM2_EVP_MD_CTX_COPY_EX = prove
 (S2N_SKM2_EVP_MD_CTX_COPY_EX_STMT,
  S2N_SKM_CONTRACT_TAC evp_md_ctx_copy_ex_contract);;

let S2N_SKM2_EVP_MD_CTX_MD = prove
 (S2N_SKM2_EVP_MD_CTX_MD_STMT,
  S2N_SKM_CONTRACT_TAC evp_md_ctx_md_contract);;

let S2N_SKM2_EVP_MD_CTX_SIZE = prove
 (S2N_SKM2_EVP_MD_CTX_SIZE_STMT,
  S2N_SKM_CONTRACT_TAC evp_md_ctx_size_contract);;

let S2N_SKM2_EVP_DIGESTINIT_EX = prove
 (S2N_SKM2_EVP_DIGESTINIT_EX_STMT,
  S2N_SKM_CONTRACT_TAC evp_digestinit_ex_contract);;

let S2N_SKM2_EVP_DIGESTUPDATE = prove
 (S2N_SKM2_EVP_DIGESTUPDATE_STMT,
  S2N_SKM_CONTRACT_TAC evp_digestupdate_contract);;

let S2N_SKM2_EVP_DIGESTFINAL_EX = prove
 (S2N_SKM2_EVP_DIGESTFINAL_EX_STMT,
  S2N_SKM_CONTRACT_TAC evp_digestfinal_ex_contract);;

let S2N_SKM2_EVP_DIGESTFINALXOF = prove
 (S2N_SKM2_EVP_DIGESTFINALXOF_STMT,
  S2N_SKM_CONTRACT_TAC evp_digestfinalxof_contract);;

let S2N_SKM2_EVP_AEAD = prove
 (S2N_SKM2_EVP_AEAD_STMT,
  S2N_SKM_CONTRACT_TAC evp_aead_contract);;

let S2N_SKM2_EVP_AEAD_CTX_ZERO = prove
 (S2N_SKM2_EVP_AEAD_CTX_ZERO_STMT,
  S2N_SKM_CONTRACT_TAC evp_aead_ctx_zero_contract);;

let S2N_SKM2_EVP_AEAD_CTX_INIT = prove
 (S2N_SKM2_EVP_AEAD_CTX_INIT_STMT,
  S2N_SKM_CONTRACT_TAC evp_aead_ctx_init_contract);;

let S2N_SKM2_EVP_AEAD_CTX_SEAL = prove
 (S2N_SKM2_EVP_AEAD_CTX_SEAL_STMT,
  S2N_SKM_CONTRACT_TAC evp_aead_ctx_seal_contract);;

let S2N_SKM2_EVP_AEAD_CTX_OPEN = prove
 (S2N_SKM2_EVP_AEAD_CTX_OPEN_STMT,
  S2N_SKM_CONTRACT_TAC evp_aead_ctx_open_contract);;

let S2N_SKM2_EVP_AEAD_CTX_CLEANUP = prove
 (S2N_SKM2_EVP_AEAD_CTX_CLEANUP_STMT,
  S2N_SKM_CONTRACT_TAC evp_aead_ctx_cleanup_contract);;

let S2N_SKM2_EVP_AEAD_CTX_FREE = prove
 (S2N_SKM2_EVP_AEAD_CTX_FREE_STMT,
  S2N_SKM_CONTRACT_TAC evp_aead_ctx_free_contract);;

let S2N_SKM2_OPENSSL_MALLOC = prove
 (S2N_SKM2_OPENSSL_MALLOC_STMT,
  S2N_SKM_CONTRACT_TAC openssl_malloc_contract);;

let S2N_SKM2_EVP_CIPHER_CTX_NEW = prove
 (S2N_SKM2_EVP_CIPHER_CTX_NEW_STMT,
  S2N_SKM_CONTRACT_TAC evp_cipher_ctx_new_contract);;

let S2N_SKM2_EVP_CIPHER_CTX_FREE = prove
 (S2N_SKM2_EVP_CIPHER_CTX_FREE_STMT,
  S2N_SKM_CONTRACT_TAC evp_cipher_ctx_free_contract);;
