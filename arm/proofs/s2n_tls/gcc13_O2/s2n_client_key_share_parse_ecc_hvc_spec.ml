(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_parse_ecc(key_share, curve, ecc_params) in the image *)
(* with the verdict of the library: the statement of                         *)
(* s2n_client_key_share_parse_ecc_spec.ml (read it for the description of    *)
(* the function) with the contract of the decoder of the point               *)
(* s2n_ks_parse_point_vc_contract_gcc13_O2 of                                *)
(* s2n_client_key_share_callees_hvc_spec.ml in place of the generic one, and *)
(* two additions.                                                            *)
(*  (1) The curve (when not NULL) is one that the image has: its NID is     *)
(*      that of X25519 or of a NIST curve and its share size byte cs is the  *)
(*      size of the points of the group, ssz (val nid).                      *)
(*  (2) The key left in ecc_params is not NULL (the point was accepted) if   *)
(*      and only if the point is valid in the group: ptv (val nid) b.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_hvc_spec.ml";;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key_share curve ecc_params data rc wc cs nid b m pc returnaddress
   stackpointer tga pnf stf s1f cnf pif scf pgf cff pff tlsb ea el ev ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) pt
   (ptv:num->byte list->bool) (ssz:num->num).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 3200 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_ks_read_point_contract_gcc13_O2 pc tga tlsb ea el ev /\
     s2n_ks_parse_point_vc_contract_gcc13_O2 pc 3120 tga pnf stf s1f cnf pif
      scf pgf cff tlsb ea el ev ka kl kv ko pt ptv ssz /\
     s2n_ks_params_free_contract_gcc13_O2 pc 3104 pff ea el ev ka kl kv ko /\
     ~(key_share = word 0) /\ ~(ecc_params = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 3200),3200))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; key_share,40;
          ecc_params,16] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; key_share,40; ecc_params,16] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; key_share,40; ecc_params,16] /\
     ALL (nonoverlapping (key_share,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ecc_params,16] /\
     ALL (nonoverlapping (ecc_params,16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(curve = word 0)
      ==> (val(nid:int32) = 948 \/ val nid = 415 \/ val nid = 715 \/
           val nid = 716) /\
          val(cs:byte) = ssz (val nid) /\
          val rc + val cs <= val wc /\ ~(data = word 0) /\
          ~(word_add data (word(val rc)) = word 0) /\
          ALL (nonoverlapping (curve,32))
           [word_sub stackpointer (word 3200),3200; tlsb,libs2n_tls_size;
            ka,kl; key_share,40; ecc_params,16] /\
          ALL (nonoverlapping (word_add data (word(val rc)),val cs))
           [word_sub stackpointer (word 3200),3200; tlsb,libs2n_tls_size;
            ka,kl; key_share,40; ecc_params,16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_key_share_parse_ecc) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key_share /\ read X1 s = curve /\
               read X2 s = ecc_params /\
               (~(curve = word 0)
                ==> read (memory :> bytes32(word_add curve (word 4))) s =
                    nid /\
                    read (memory :> bytes8(word_add curve (word 16))) s =
                    cs) /\
               read (memory :> bytes64 key_share) s = data /\
               read (memory :> bytes32(word_add key_share (word 24))) s = rc /\
               read (memory :> bytes32(word_add key_share (word 28))) s = wc /\
               read (memory :> bytelist(word_add data (word(val rc)),val cs))
                    s = b /\
               read (memory :> bytes64(word_add ecc_params (word 8))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_new))) s =
               pnf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_set_type))) s =
               stf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_set1_tls_encodedpoint))) s =
               s1f /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
               cnf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                    s = scf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
               pgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add key_share (word 24))) s =
                  word(val rc + val cs) /\
                  ?pk m'. read (memory :> bytes64
                                 (word_add ecc_params (word 8))) s = pk /\
                          read (memory :> bytes(ka,kl)) s = m' /\
                          evp_kex_frame kv ko m pk m' /\
                          (if pk = word 0
                           then read (memory :> bytes64 ecc_params) s = word 0
                           else read (memory :> bytes64 ecc_params) s =
                                curve /\
                                kv m pk = NONE /\
                                kv m' pk =
                                SOME(Kex_pkey(Evp_pkey_public (val nid)
                                                (pt (val nid) b)))) /\
                          (~(pk = word 0) <=> ptv (val nid) b)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 3200),3200);
                      memory :> bytes(word_add key_share (word 24),4);
                      memory :> bytes(word_add key_share (word 36),1);
                      memory :> bytes(ecc_params,16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let () = assert
  (frees S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   = []);;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees: the contract of the decoder   *)
(* replaced by the seven contracts of AWS-LC of s2n_lib_vc_hvc_spec.ml and   *)
(* the contract of EVP_PKEY_CTX_free, with 3072 bytes of stack.              *)
(* ------------------------------------------------------------------------- *)

let s2n_cks_evp_vc_hyps =
  [`evp_pkey_new_vc_contract pnf ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_set_type_vc_contract stf ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_set1_tls_encodedpoint_vc_contract s1f ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K) pt
     (ptv:num->byte list->bool) (ssz:num->num)`;
   `evp_pkey_ctx_new_id_vc_contract cnf ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_ctx_init_vc_contract pif ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_ctx_set_ec_paramgen_curve_nid_vc_contract scf ea el ev 3072 ka
     kl (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_paramgen_vc_contract pgf ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_ctx_free_contract cff ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`];;

let s2n_cks_parse_ecc_vc_contracts =
  [`s2n_ks_read_point_contract_gcc13_O2 pc tga tlsb ea el ev`,[];
   `s2n_ks_parse_point_vc_contract_gcc13_O2 pc 3120 tga pnf stf s1f cnf pif
     scf pgf cff tlsb ea el ev ka kl (kv:num->int64->kex_obj option)
     (ko:num->K) pt (ptv:num->byte list->bool) (ssz:num->num)`,
   s2n_cks_evp_vc_hyps;
   `s2n_ks_params_free_contract_gcc13_O2 pc 3104 pff ea el ev ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`,s2n_cks_evp_free_hyps];;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_cks_replace_hyps
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   s2n_cks_parse_ecc_vc_contracts;;

let () = assert
  (s2n_cks_nhyps
    S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
   s2n_cks_nhyps
    S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT + 6);;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
