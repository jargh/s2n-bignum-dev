(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callbacks of the list tls13_server_hello_extensions (the list of a    *)
(* TLS 1.3 ServerHello, entry 3 of extension_lists): the generalized         *)
(* contracts of s2n_extension_send_gen_spec.ml that the hypothesis of        *)
(* s2n_server_hello_send_spec.ml asks for them, from the theorems of the     *)
(* callbacks. In this build the array of the list holds (by relocations, see *)
(* reloc.py) the types of supported_versions (should_send                   *)
(* s2n_extension_send_if_tls13_connection, send                              *)
(* s2n_server_supported_versions_send), key_share (s2n_extension_always_send *)
(* and s2n_server_key_share_send) and pre_shared_key (s2n_server_psk_should_ *)
(* send and s2n_server_psk_send); s2n_shsc_should_gcc13_O2 and               *)
(* s2n_shsc_send_gcc13_O2 below are those pointers.                          *)
(*                                                                           *)
(* For the bytes of the connection that the hypothesis has (the bytes cc at  *)
(* the start with any random r and any bitmap of the requests sent v), with  *)
(* PS j the kex_params that the key_share callback needs                     *)
(* (s2n_kssg_kex_gcc13_O2 of s2n_server_key_share_send_gen_spec.ml) before   *)
(* the type 2 and nothing after it: supported_versions sends the selected    *)
(* version (the server protocol version of cc), when the protocol version of *)
(* the connection is TLS 1.3; key_share always sends, a KeyShareEntry of the *)
(* curve of the connection with a new public key (an ECDHE curve, not a      *)
(* HelloRetryRequest); pre_shared_key sends the index of the chosen PSK      *)
(* (2 bytes), when a PSK was chosen. The hypotheses are those of the theorem *)
(* of key_share's generalized contract (S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_ *)
(* GCC13_O2), for the bytes cc.                                              *)
(* The two bytes at ckem + 14 (of the KEM of the client) are as there: under *)
(* ~(ckem = word 0).                                                         *)
(*                                                                           *)
(* S2N_SHSC_TLS13_GCALLBACKS_KEM_GCC13_O2 at the end is the same lemma for a *)
(* connection whose group is a KEM group (pure or hybrid): key_share sends   *)
(* the KeyShareEntry of the kem group with the KEM ciphertext for the        *)
(* client's public key (S2N_SERVER_KEY_SHARE_SEND_GEN_KEM_GCC13_O2), and the *)
(* contracts are for the allocator model with the blocks bl frozen (among    *)
(* them the block of the client's public key).                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_supported_versions_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_always_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_psk_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_psk_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extension_send_if_tls13_connection"; "s2n_extension_always_send";
   "s2n_server_psk_should_send"; "s2n_server_supported_versions_send";
   "s2n_server_key_share_send"; "s2n_server_psk_send";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__psk_params__chosen_psk_wire_index"];;

(* ------------------------------------------------------------------------- *)
(* The callbacks, the kex_params, the results of should_send and the data of *)
(* the three types.                                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_shsc_should_gcc13_O2 = new_definition
 `s2n_shsc_should_gcc13_O2 (pc:num) (j:num):int64 =
    word(pc + EL j [s2n_extension_send_if_tls13_connection;
                    s2n_extension_always_send; s2n_server_psk_should_send])`;;

let s2n_shsc_send_gcc13_O2 = new_definition
 `s2n_shsc_send_gcc13_O2 (pc:num) (j:num):int64 =
    word(pc + EL j [s2n_server_supported_versions_send;
                    s2n_server_key_share_send; s2n_server_psk_send])`;;

let s2n_shsc_ps_gcc13_O2 = new_definition
 `s2n_shsc_ps_gcc13_O2 (P:num->bool) (j:num) =
    if j < 2 then P else (\x:num. T)`;;

let s2n_shsc_b_gcc13_O2 = new_definition
 `s2n_shsc_b_gcc13_O2 (cc:num) (j:num) <=>
    EL j
     [33 < val(s2n_connection_protocol_version_gcc13_O2
                (word(cc DIV 2 EXP
                   (8 * s2n_connection__actual_protocol_version)))
                (word(cc DIV 2 EXP (8 * s2n_connection__mode)))
                (word(cc DIV 2 EXP
                   (8 * s2n_connection__client_protocol_version)))
                (word(cc DIV 2 EXP
                   (8 * s2n_connection__server_protocol_version))));
      T;
      ~(word(cc DIV 2 EXP (8 * s2n_connection__psk_params__chosen_psk)):
        int64 = word 0)]`;;


let s2n_shsc_sv_gcc13_O2 = new_definition
 `s2n_shsc_sv_gcc13_O2 (cc:num) =
    tls_supported_versions_server
     (word(256 * (val(word(cc DIV 2 EXP
                    (8 * s2n_connection__server_protocol_version)):byte)
                  DIV 10) +
           val(word(cc DIV 2 EXP
                (8 * s2n_connection__server_protocol_version)):byte)
           MOD 10))`;;

let s2n_shsc_psk_gcc13_O2 = new_definition
 `s2n_shsc_psk_gcc13_O2 (cc:num) =
    tls_u16(word(cc DIV 2 EXP
      (8 * s2n_connection__psk_params__chosen_psk_wire_index)))`;;

let s2n_shsc_l_gcc13_O2 = new_definition
 `s2n_shsc_l_gcc13_O2 (cc:num) (ccs:byte) (j:num) =
    EL j [LENGTH(s2n_shsc_sv_gcc13_O2 cc); 4 + val ccs;
          LENGTH(s2n_shsc_psk_gcc13_O2 cc)]`;;

let s2n_shsc_d_gcc13_O2 = new_definition
 `s2n_shsc_d_gcc13_O2 (cc:num) (ciana:int16) (cnid:int32) (ccs:byte)
    (pub:num->num->byte list) (j:num) =
    EL j
     [(\d. d = s2n_shsc_sv_gcc13_O2 cc);
      (\d. ?k. d = tls_key_share_server(ciana,pub (val cnid) k) /\
               LENGTH(pub (val cnid) k) = val ccs);
      (\d. d = s2n_shsc_psk_gcc13_O2 cc)]`;;

(* ------------------------------------------------------------------------- *)
(* The statement: the hypothesis of s2n_server_hello_send_spec.ml about the  *)
(* callbacks, for this list (n = 3), under the hypotheses of the theorem of  *)
(* key_share's generalized contract for the bytes cc.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SHSC_TLS13_GCALLBACKS_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc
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
                       s2n_extension_send_send_gcontract_gcc13_O2
                        (s2n_shsc_send_gcc13_O2 pc j) 65536 pc
                        tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions
                        heap_repr live T conn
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
                        (s2n_shsc_d_gcc13_O2 cc ciana cnid ccs pub j) /\
                       (!x. s2n_shsc_ps_gcc13_O2
                             (s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey
                               skem ckg ckem cpkdata cpksz hcurve) j x
                            ==> s2n_shsc_ps_gcc13_O2
                                 (s2n_kssg_kex_gcc13_O2 conn curve ccurve
                                   cpkey skem ckg ckem cpkdata cpksz hcurve)
                                 (SUC j) x)`;;

let S2N_SHSC_TLS13_GCALLBACKS_GCC13_O2 =
  assume_spec S2N_SHSC_TLS13_GCALLBACKS_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The same list for a KEM group: key_share sends the KeyShareEntry of the   *)
(* kem group of the connection with the KEM ciphertext for the client's      *)
(* public key (and, for a hybrid group, an ECDHE share), with the theorem of *)
(* s2n_server_key_share_send_gen_spec.ml for a KEM group, whose length and   *)
(* data give those of the type 1 (s2n_shsc_kem_l_gcc13_O2 and               *)
(* s2n_shsc_kem_d_gcc13_O2), and PS j the kex_params of a KEM group          *)
(* (s2n_kssg_kem_kex_gcc13_O2) before the type 2; the contracts are for the  *)
(* allocator model with the blocks bl frozen, among them the block of the    *)
(* client's public key. The hypotheses are those of that theorem, for the    *)
(* bytes cc.                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_shsc_kem_l_gcc13_O2 = new_definition
 `s2n_shsc_kem_l_gcc13_O2 (cc:num) (kl:num) (j:num) =
    EL j [LENGTH(s2n_shsc_sv_gcc13_O2 cc); kl;
          LENGTH(s2n_shsc_psk_gcc13_O2 cc)]`;;

let s2n_shsc_kem_d_gcc13_O2 = new_definition
 `s2n_shsc_kem_d_gcc13_O2 (cc:num) (kd:byte list->bool) (j:num) =
    EL j [(\d. d = s2n_shsc_sv_gcc13_O2 cc); kd;
          (\d. d = s2n_shsc_psk_gcc13_O2 cc)]`;;

let S2N_SHSC_TLS13_GCALLBACKS_KEM_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc
   kg (sm:int32) (htype:int32) (mn:int32) hs12 config override cpolicy
   eprefs ccurve cpkey skem kprefs cnt groups g ids kgiana kgcurve kgkem
   kfirst ckg ckem pklen cpkdata cpksz enc knid ksslen kctlen pkb bl cv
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
     ~(kg = word 0) /\ ~(kgkem = word 0) /\ ~(ckem = word 0) /\
     ~(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
       HELLO_RETRY_MSG) /\
     val htype < 256 /\ val mn < 32 /\
     ~(ksslen = word 0) /\ ~(kctlen = word 0) /\
     (~(enc = word 0) ==> enc = word(pc + s2n_evp_kem_encapsulate)) /\
     (~(kgcurve = word(pc + data_s2n_ecc_curve_none))
      ==> val kctlen + val hcs < 65536 /\ ~(hcs = word 0) /\
          ~(hcurve = word 0) /\
          (~(hgk = word 0)
           ==> hgk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
               hgk = word(pc + s2n_ecc_evp_generate_key_nist_curves))) /\
     MEM (cpkdata,val pklen) bl /\ LENGTH pkb = val pklen /\
     cv (cpkdata,val pklen) = num_of_bytelist pkb /\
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
     (!r. MEM r [kg,s2n_kem_group_size; ckem,48;
                 word_add ckem (word s2n_kem__public_key_length),2]
          ==> contained r (word(pc + libs2n_data),libs2n_data_size) \/
              contained r (xa,xl)) /\
     (~(kgcurve = word(pc + data_s2n_ecc_curve_none))
      ==> contained (hcurve,32) (word(pc + libs2n_data),libs2n_data_size) \/
          contained (hcurve,32) (xa,xl)) /\
     (~(kprefs = word 0)
      ==> !r. MEM r [kprefs,32] \/
              (?j. j < val(cnt:byte) /\
                   (r = (word_add groups (word(8 * j)),8) \/
                    r = (word_add ((g:num->int64) j)
                                  (word s2n_kem_group__iana_id),2)))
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
          ==> (~(config = word 0)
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
              read (memory :> bytes16(word_add kg
                     (word s2n_kem_group__iana_id))) s = kgiana /\
              read (memory :> bytes64(word_add kg
                     (word s2n_kem_group__curve))) s = kgcurve /\
              read (memory :> bytes64(word_add kg
                     (word s2n_kem_group__kem))) s = kgkem /\
              read (memory :> bytes8(word_add kg
                     (word s2n_kem_group__send_kem_first))) s = kfirst /\
              read (memory :> bytes16(word_add ckem
                     (word s2n_kem__public_key_length))) s = pklen /\
              read (memory :> bytes64(word_add ckem
                     (word s2n_kem__encapsulate))) s = enc /\
              read (memory :> bytes32(word_add ckem
                     (word s2n_kem__kem_nid))) s = knid /\
              read (memory :> bytes16(word_add ckem
                     (word s2n_kem__shared_secret_key_length))) s = ksslen /\
              read (memory :> bytes16(word_add ckem
                     (word s2n_kem__ciphertext_length))) s = kctlen /\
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
                          (s2n_kssg_kem_kex_gcc13_O2 conn kg ccurve cpkey skem
                            ckg ckem cpkdata cpksz hcurve) j)
                        (s2n_shsc_b_gcc13_O2 cc j) /\
                       s2n_extension_send_send_gcontract_gcc13_O2
                        (s2n_shsc_send_gcc13_O2 pc j) 65536 pc
                        tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions
                        (s2n_kssg_frozen_repr_gcc13_O2 heap_repr live bl cv)
                        (s2n_kssg_frozen_live_gcc13_O2 live bl) T conn
                        (s2n_extension_send_put_gcc13_O2
                          (s2n_server_hello_send_conn_gcc13_O2 cc r)
                          s2n_connection__extension_requests_sent 3 v)
                        (s2n_shsc_ps_gcc13_O2
                          (s2n_kssg_kem_kex_gcc13_O2 conn kg ccurve cpkey skem
                            ckg ckem cpkdata cpksz hcurve) j)
                        (s2n_shsc_ps_gcc13_O2
                          (s2n_kssg_kem_kex_gcc13_O2 conn kg ccurve cpkey skem
                            ckg ckem cpkdata cpksz hcurve) (SUC j))
                        (s2n_shsc_kem_l_gcc13_O2 cc
                          (s2n_kssg_kem_l_gcc13_O2
                            (kgcurve = word(pc + data_s2n_ecc_curve_none))
                            kctlen hcs) j)
                        (s2n_shsc_kem_d_gcc13_O2 cc
                          (s2n_kssg_kem_d_gcc13_O2
                            (kgcurve = word(pc + data_s2n_ecc_curve_none))
                            kfirst kgiana knid kctlen hnid hcs pkb pub kct)
                          j) /\
                       (!x. s2n_shsc_ps_gcc13_O2
                             (s2n_kssg_kem_kex_gcc13_O2 conn kg ccurve cpkey
                               skem ckg ckem cpkdata cpksz hcurve) j x
                            ==> s2n_shsc_ps_gcc13_O2
                                 (s2n_kssg_kem_kex_gcc13_O2 conn kg ccurve
                                   cpkey skem ckg ckem cpkdata cpksz hcurve)
                                 (SUC j) x)`;;

let S2N_SHSC_TLS13_GCALLBACKS_KEM_GCC13_O2 =
  assume_spec S2N_SHSC_TLS13_GCALLBACKS_KEM_GCC13_O2_STMT;;
