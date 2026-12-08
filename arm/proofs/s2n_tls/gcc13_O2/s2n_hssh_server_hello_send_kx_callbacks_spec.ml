(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callbacks of the list of the TLS 1.3 ServerHello with the key-        *)
(* carrying contract: the lemma of s2n_server_hello_send_callbacks_spec.ml   *)
(* (S2N_SHSC_TLS13_GCALLBACKS_GCC13_O2) with the send contracts replaced by  *)
(* the key-carrying contracts of s2n_hssh_kx_spec.ml (jcontract), for the    *)
(* decoder ko of the key agreement functions (the kko of the environment)    *)
(* and the relations J of s2n_shkx_J_gcc13_O2: supported_versions (type 0)   *)
(* and pre_shared_key (type 2) change neither the kex_params nor AWS-LC's    *)
(* region, key_share (type 1) creates the key pair of s2n_hssh_jks. The      *)
(* hypotheses are those of the committed lemma, with the decoder pkv of the  *)
(* signing keys and the tie s2n_hssh_pkv_tie of s2n_hssh_kx_spec.ml.         *)
(*                                                                           *)
(* THE GUARD: the two conjuncts about the two bytes at ckem + 14 (the public *)
(* key length of the KEM of the client) are for a non-NULL ckem only: for a  *)
(* plain ECDHE group ckem is NULL and the bytes are in the first page, in    *)
(* neither the data nor the external region, so the committed form (without  *)
(* the guard) has an antecedent that is false for ECDHE (found by the lift   *)
(* of s2n_server_hello_send, notes of a157).                                 *)
(*                                                                           *)
(* STATUS: AN ASSUMED SPEC, TO BE PROVED, from the theorems of the callbacks *)
(* (key_share: S2N_SERVER_KEY_SHARE_SEND_LIVE_GCC13_O2_IMAGE_SUBROUTINE_     *)
(* CORRECT, whose postcondition has the key pair and evp_kex_frame; the      *)
(* other two: the lifting lemma of their extended contracts, with m' = m).   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_spec.ml";;

let S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc
   curve (sm:int32) (htype:int32) (mn:int32) hs12 config override cpolicy
   eprefs ccurve cpkey ciana
   cnid ccs cgk skem kprefs cnt groups g ids ckg ckem pklen cpkdata cpksz
   hcurve hnid hcs hgk fm ff sk cnf pif scf pgf cxf kif kgf pff cff gef osf
   nrf enf (kv:num->int64->kex_obj option) (ko:num->K)
   (pub:num->num->byte list) (kct:num->byte list->num->byte list)
   (kss:num->byte list->num->byte list) (pkv:num->int64->num option).
     allocator_model regions align heap_repr live alloc free /\
     s2n_hssh_pkv_tie kv ko pkv /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract kif ea el ev sk ka kl kv ko /\
     evp_pkey_keygen_contract kgf ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     evp_pkey_get1_tls_encodedpoint_contract gef ea el ev sk ka kl kv ko pub /\
     openssl_free_contract osf ea el ev sk ka kl kv ko /\
     evp_pkey_kem_new_raw_public_key_contract nrf ea el ev sk ka kl kv ko /\
     evp_pkey_encapsulate_contract enf ea el ev sk ka kl kv ko kct kss /\
     sk + 352 <= 65536 /\
     ~(curve = word 0) /\ ckem = word 0 /\
     ~(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
       HELLO_RETRY_MSG) /\
     val htype < 256 /\ val mn < 32 /\ ~(ccs = word 0) /\
     (~(cgk = word 0)
      ==> cgk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
          cgk = word(pc + s2n_ecc_evp_generate_key_nist_curves)) /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__state_machine 4 = val sm /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__handshake_type 4 = val htype /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__message_number 4 = val mn /\
     s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__config 8 =
     val config /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__security_policy_override 8 = val override /\
     cc < 2 EXP (8 * s2n_connection_size) /\
     (!r. MEM r [curve,32]
          ==> contained r (word(pc + libs2n_data),libs2n_data_size) \/
              contained r (xa,xl)) /\
     (~(ckem = word 0)
      ==> contained (word_add ckem (word s2n_kem__public_key_length),2)
           (word(pc + libs2n_data),libs2n_data_size) \/
          contained (word_add ckem (word s2n_kem__public_key_length),2)
           (xa,xl)) /\
     (~(config = word 0)
      ==> contained (config,s2n_config_size)
           (word(pc + libs2n_data),libs2n_data_size) \/
          contained (config,s2n_config_size) (xa,xl)) /\
     (~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0)
      ==> contained ((if override = word 0 then cpolicy else override),
                     s2n_security_policy_size)
           (word(pc + libs2n_data),libs2n_data_size) \/
          contained ((if override = word 0 then cpolicy else override),
                     s2n_security_policy_size) (xa,xl)) /\
     (!s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
          read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
          dv /\
          read (memory :> bytes(xa,xl)) s = xv /\
          read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes16 curve) s = ciana /\
              read (memory :> bytes32(word_add curve (word 4))) s = cnid /\
              read (memory :> bytes8(word_add curve (word 16))) s = ccs /\
              read (memory :> bytes64(word_add curve (word 24))) s = cgk /\
              (~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__security_policy))) s = cpolicy /\
                   (~(override = word 0 /\ cpolicy = word 0)
                    ==> read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__ecc_preferences)))
                              s = eprefs /\
                        read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__kem_preferences)))
                              s = kprefs)) /\
              (~(ckem = word 0)
               ==> read (memory :> bytes16(word_add ckem
                     (word s2n_kem__public_key_length))) s = pklen) /\
              (~(kprefs = word 0)
               ==> read (memory :> bytes8(word_add kprefs
                      (word s2n_kem_preferences__tls13_kem_group_count))) s =
                   cnt /\
                   read (memory :> bytes64(word_add kprefs
                      (word s2n_kem_preferences__tls13_kem_groups))) s =
                   groups /\
                   (!j. j < val cnt
                        ==> read (memory :> bytes64
                                   (word_add groups (word(8 * j)))) s =
                            g j /\
                            read (memory :> bytes16(word_add (g j)
                                   (word s2n_kem_group__iana_id))) s =
                            ids j)) /\
              (~(hcurve = word 0)
               ==> read (memory :> bytes32(word_add hcurve (word 4))) s =
                   hnid /\
                   read (memory :> bytes8(word_add hcurve (word 16))) s =
                   hcs /\
                   read (memory :> bytes64(word_add hcurve (word 24))) s =
                   hgk) /\
              read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                   s =
              num_of_wordlist tls13_handshakes_gcc13_O2 /\
              read (memory :> bytes(word(pc + data_handshakes),32768)) s =
              hs12 /\
              read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s =
              word(pc + data_s2n_ecc_curve_none) /\
              read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
              read (memory :> bytes64(word(pc + got_free))) s = ff /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
              cnf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                   s = scf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
              pgf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
              cxf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_keygen_init))) s = kif /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_keygen))) s =
              kgf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
              pff /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
              cff /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_get1_tls_encodedpoint))) s =
              gef /\
              read (memory :> bytes64(word(pc + got_OPENSSL_free))) s = osf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_kem_new_raw_public_key))) s =
              nrf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_encapsulate))) s = enf /\
              read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
              word(pc + s2n_mem_malloc_no_mlock_impl) /\
              read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
              word(pc + s2n_mem_free_no_mlock_impl) /\
              read (memory :> bytes8(word(pc + data_initialized))) s =
              word 1)
     ==> !r v.
           LENGTH r = 32
           ==> !j. j < 3
                   ==> s2n_extension_send_should_send_gcontract_gcc13_O2
                        (s2n_shsc_should_gcc13_O2 pc j) pc
                        tga mmf msf tlsb ea el ev xa xl xv T conn
                        (s2n_extension_send_put_gcc13_O2
                          (s2n_server_hello_send_conn_gcc13_O2 cc r)
                          s2n_connection__extension_requests_sent 3 v)
                        (s2n_shsc_ps_gcc13_O2
                          (s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey skem
                            ckg ckem cpkdata cpksz hcurve) j)
                        (s2n_shsc_b_gcc13_O2 cc j) /\
                       s2n_extension_send_send_jcontract_gcc13_O2
                        (s2n_shsc_send_gcc13_O2 pc j) 65536 pc
                        tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko
                        regions heap_repr live T conn
                        (s2n_extension_send_put_gcc13_O2
                          (s2n_server_hello_send_conn_gcc13_O2 cc r)
                          s2n_connection__extension_requests_sent 3 v)
                        (s2n_shsc_ps_gcc13_O2
                          (s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey skem
                            ckg ckem cpkdata cpksz hcurve) j)
                        (s2n_shsc_ps_gcc13_O2
                          (s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey skem
                            ckg ckem cpkdata cpksz hcurve) (SUC j))
                        (s2n_shsc_l_gcc13_O2 cc ccs j)
                        (s2n_shsc_d_gcc13_O2 cc ciana cnid ccs pub j)
                        (s2n_shkx_J_gcc13_O2 kv pkv pub ciana cnid ccs j) /\
                       (!x. s2n_shsc_ps_gcc13_O2
                             (s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey
                               skem ckg ckem cpkdata cpksz hcurve) j x
                            ==> s2n_shsc_ps_gcc13_O2
                                 (s2n_kssg_kex_gcc13_O2 conn curve ccurve
                                   cpkey skem ckg ckem cpkdata cpksz hcurve)
                                 (SUC j) x)`;;

let S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2 =
  assume_spec S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2_STMT;;
