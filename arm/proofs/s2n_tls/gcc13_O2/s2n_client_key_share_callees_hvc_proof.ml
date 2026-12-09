(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract of the decoder of a point with the verdict of the library    *)
(* (s2n_ks_parse_point_vc_contract_gcc13_O2 of                               *)
(* s2n_client_key_share_callees_hvc_spec.ml) from the theorem of the decoder *)
(* of s2n_ecc_evp_parse_params_point_hvc_proof.ml, as the lemmas of          *)
(* s2n_client_key_share_callees_proof.ml for the generic contracts: the      *)
(* hypotheses are the seven contracts of AWS-LC of s2n_lib_vc_hvc_spec.ml    *)
(* and that of EVP_PKEY_CTX_free, with the stack sk of the library.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_hvc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_parse_params_point_hvc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_proof.ml";;

let S2N_KS_PARSE_POINT_VC_CONTRACT_GCC13_O2 = prove
 (`!pc tga pnf stf s1f cnf pif scf pgf cff sk ka kl
    (kv:num->int64->kex_obj option) (ko:num->K) pt
    (ptv:num->byte list->bool) (ssz:num->num) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_new_vc_contract pnf ea el ev sk ka kl kv ko /\
     evp_pkey_set_type_vc_contract stf ea el ev sk ka kl kv ko /\
     evp_pkey_set1_tls_encodedpoint_vc_contract s1f ea el ev sk ka kl kv ko
      pt ptv ssz /\
     evp_pkey_ctx_new_id_vc_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_vc_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_vc_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_vc_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko
     ==> s2n_ks_parse_point_vc_contract_gcc13_O2 pc (sk + 48) tga pnf stf s1f
          cnf pif scf pgf cff tlsb ea el ev ka kl kv ko pt ptv ssz`,
  S2N_KS_CALLEE_TAC s2n_ks_parse_point_vc_contract_gcc13_O2
   S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
