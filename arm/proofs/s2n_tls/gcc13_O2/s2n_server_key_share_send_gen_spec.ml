(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send(conn, out) (s2n_server_key_share_send_spec.ml)  *)
(* meets the generalized contract of the send callbacks of                   *)
(* s2n_extension_send_gen_spec.ml, for a connection whose group is an ECDHE  *)
(* curve (the kem group of the server is NULL) and whose current message is  *)
(* not a HelloRetryRequest, i.e. the key_share of a TLS 1.3 ServerHello: the *)
(* data are the KeyShareEntry tls_key_share_server (ciana,pub (val cnid) k)  *)
(* of the curve's identifier ciana and the public value of some new key pair *)
(* of private key k, of 4 + ccs bytes for the curve's share size ccs, or the *)
(* callback fails. The kex_params of the connection before the call satisfy  *)
(* s2n_kssg_kex_gcc13_O2 below (the fields that the function reads: the      *)
(* curve, no key yet, no kem group, the client's curve, key and KEM          *)
(* parameters, and the hybrid curve); afterwards they are not constrained.   *)
(*                                                                           *)
(* The hypotheses are those of the statement of s2n_server_key_share_send:   *)
(* the contracts of the allocator and of AWS-LC (whose region is (ka,kl)),   *)
(* with its stack window of sk + 352 bytes inside the 65536 of the contract; *)
(* the fields of the connection outside the kex_params (the state of the     *)
(* handshake and the configuration pointers) in its bytes cc; and the        *)
(* environment: the GOT slots, the allocator's hooks, the tables of the      *)
(* handshake and the structures that the function reads through pointers    *)
(* (the curve, the configuration and its security policy, the KEM of the     *)
(* client) with their contents in every state in which the image, the       *)
(* library's data and the second region (xa,xl) have their contents, and     *)
(* those structures in one of these regions. The client sent no KEM key      *)
(* share (its KEM parameters are NULL), since the generalized contract gives *)
(* no contents of the allocator's blocks, where its public key would be.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecdhe_server_curve"; "s2n_ecdhe_server_pkey"; "s2n_kss_pq_skg";
   "s2n_ecdhe_client_curve"; "s2n_ecdhe_client_pkey"; "s2n_kss_pq_skem";
   "s2n_kss_pq_ckg"; "s2n_kss_pq_ckem"; "s2n_kss_pq_cpkdata";
   "s2n_kss_pq_cpksz"; "s2n_kss_hpe_curve"; "s2n_kss_hpe_pkey";
   "s2n_connection__kex_params"; "s2n_connection__kex_params_size"];;

let () = assert (layout "s2n_connection__kex_params" = 592 &&
                 layout "s2n_ecdhe_client_curve" = 648 &&
                 layout "s2n_ecdhe_client_pkey" = 656 &&
                 layout "s2n_kss_pq_cpkdata" = 784 &&
                 layout "s2n_kss_pq_cpksz" = 792 &&
                 layout "s2n_kss_hpe_curve" = 752 &&
                 layout "s2n_kss_hpe_pkey" = 760);;

(* ------------------------------------------------------------------------- *)
(* The kex_params kx of the connection at conn that the function reads, as   *)
(* reads in every state in which the kex_params are kx.                      *)
(* ------------------------------------------------------------------------- *)

let s2n_kssg_kex_gcc13_O2 = new_definition
 `s2n_kssg_kex_gcc13_O2 (conn:int64) (curve:int64) (ccurve:int64)
    (cpkey:int64) (skem:int64) (ckg:int64) (ckem:int64) (cpkdata:int64)
    (cpksz:int32) (hcurve:int64) (kx:num) <=>
   !s. read (memory :> bytes(word_add conn (word s2n_connection__kex_params),
                             s2n_connection__kex_params_size)) s = kx
       ==> read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_server_curve))) s = curve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_server_pkey))) s = word 0 /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_skg))) s = word 0 /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_client_curve))) s = ccurve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_client_pkey))) s = cpkey /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_skem))) s = skem /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_ckg))) s = ckg /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_ckem))) s = ckem /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_cpkdata))) s = cpkdata /\
           read (memory :> bytes32(word_add conn
                  (word s2n_kss_pq_cpksz))) s = cpksz /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_hpe_curve))) s = hcurve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_hpe_pkey))) s = word 0`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free ins conn cc
   curve (sm:int32) (htype:int32) (mn:int32) hs12 config override cpolicy
   eprefs ccurve cpkey ciana
   cnid ccs cgk skem kprefs cnt groups g ids ckg ckem pklen cpkdata cpksz
   hcurve hnid hcs hgk fm ff sk cnf pif scf pgf cxf kif kgf pff cff gef osf
   nrf enf (kv:num->int64->kex_obj option) (ko:num->K)
   (pub:num->num->byte list) (kct:num->byte list->num->byte list)
   (kss:num->byte list->num->byte list).
     allocator_model regions align heap_repr live alloc free /\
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
     (!r. MEM r [curve,32;
                 word_add ckem (word s2n_kem__public_key_length),2]
          ==> contained r (word(pc + libs2n_data),libs2n_data_size) \/
              contained r (xa,xl)) /\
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
              read (memory :> bytes16(word_add ckem
                     (word s2n_kem__public_key_length))) s = pklen /\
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
     ==> s2n_extension_send_send_gcontract_gcc13_O2
          (word(pc + s2n_server_key_share_send)) 65536 pc tga mmf msf tlsb
          ea el ev xa xl xv dv ka kl regions heap_repr live ins conn cc
          (s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey skem ckg ckem cpkdata
            cpksz hcurve)
          (\x. T) (4 + val ccs)
          (\d. ?k. d = tls_key_share_server(ciana,pub (val cnid) k) /\
                   LENGTH(pub (val cnid) k) = val ccs)`;;

let S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2 =
  assume_spec S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2_STMT;;
