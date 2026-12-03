(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_compute_ecc_shared_secret(conn, shared_key) in the image: the   *)
(* (EC)DHE shared secret of a TLS 1.3 connection (RFC 8446, 7.4.2), the      *)
(* input of HKDF-Extract for the handshake secret (7.1), into the struct     *)
(* s2n_blob at shared_key (whose 24 bytes are blob at the start), for the    *)
(* struct s2n_connection at conn, from the two struct s2n_ecc_evp_params of  *)
(* its kex_params: the server's (the curve scurve and the key spkey, at      *)
(* s2n_ecdhe_server_curve and s2n_ecdhe_server_pkey) and the client's        *)
(* (ccurve and cpkey). The local side's key pair is that of the connection's *)
(* mode (the 32-bit mode at s2n_connection__mode, 1 for S2N_CLIENT): for a   *)
(* server it is spkey, a key pair (g,k) generated for its key_share, and the *)
(* peer's key is cpkey, the public key pp of g parsed from the client's      *)
(* key_share; for a client the other way round (own and peer below).         *)
(*                                                                           *)
(* For a NULL conn the error S2N_ERR_NULL is reported; then the curve        *)
(* preferences of the connection's security policy are obtained with         *)
(* s2n_connection_get_ecc_preferences (as in                                 *)
(* s2n_server_key_share_send_check_ecdhe_spec.ml); S2N_ERR_NULL is reported  *)
(* if they or one of the curves are NULL and S2N_ERR_SAFETY if the curves    *)
(* differ. Otherwise s2n_ecc_evp_compute_shared_secret_from_params is called *)
(* with the local and the peer's parameters (see its spec: its NULL checks   *)
(* of the keys, and the secret dh g k pp computed into the blob by           *)
(* s2n_ecc_evp_compute_shared_secret, which is not all zero for X25519, the  *)
(* group g = 948; after its failures the blob keeps its bytes blob or has    *)
(* its fields 0), and the result is that of the call;                        *)
(* otherwise it is -1, with nothing else changed. The function uses 48 bytes *)
(* of stack for its frame and, below it, the stack of the callees (sk + 256  *)
(* bytes). The connection does not contain the address 0, and it and the     *)
(* curve are apart from the stack and the thread-local block.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_ecdhe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_compute_shared_secret_from_params_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_compute_ecc_shared_secret";
   "s2n_connection_get_ecc_preferences";
   "s2n_ecc_evp_compute_shared_secret_from_params"; "s2n_connection__mode";
   "s2n_ecdhe_server_curve"; "s2n_ecdhe_server_pkey";
   "s2n_ecdhe_client_curve"; "s2n_ecdhe_client_pkey"; "S2N_ERR_NULL";
   "S2N_ERR_INVALID_ECC_PREFERENCES"; "S2N_ERR_SAFETY"];;

let S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn shared_key blob config override cpolicy prefs scurve spkey ccurve
   cpkey mode own peer iana g k pp fips m h cont pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk tga
   msf mmf gkf fcf kcf eff cxf dif spf dvf cff ka kl
   (kv:num->int64->kex_obj option) (ko:num->K)
   (dh:num->num->byte list->byte list) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_pkey_get1_ec_key_contract gkf ea el ev sk ka kl kv ko /\
     ec_key_check_contract fcf ea el ev sk ka kl kv ko /\
     ec_key_check_contract kcf ea el ev sk ka kl kv ko /\
     ec_key_free_contract eff ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract dif ea el ev sk ka kl kv ko /\
     evp_pkey_derive_set_peer_contract spf ea el ev sk ka kl kv ko /\
     evp_pkey_derive_contract dvf ea el ev sk ka kl kv ko dh /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     ~(shared_key = word 0) /\
     own = (if mode = word 1 then cpkey else spkey) /\
     peer = (if mode = word 1 then spkey else cpkey) /\
     (~(own = word 0) /\ ~(peer = word 0)
      ==> kv m own = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
          kv m peer = SOME(Kex_pkey(Evp_pkey_public g pp))) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 304)),sk + 304]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 304)),sk + 304))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (shared_key,24)) regions /\
     ALL (nonoverlapping (shared_key,24))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 304)),sk + 304] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
              [word 0,1; word_sub stackpointer (word(sk + 304)),sk + 304;
               tlsb,libs2n_tls_size] /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word(sk + 304)),
                               sk + 304) /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size)
                     (word_sub stackpointer (word(sk + 304)),sk + 304))) /\
          (~(scurve = word 0)
           ==> ALL (nonoverlapping (scurve,2))
                [word_sub stackpointer (word(sk + 304)),sk + 304;
                 tlsb,libs2n_tls_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_compute_ecc_shared_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = shared_key /\
               read (memory :> bytes(shared_key,24)) s = blob /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes64(word_add
                                     (if override = word 0 then cpolicy
                                      else override)
                                     (word
                                      s2n_security_policy__ecc_preferences)))
                                    s = prefs)) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_curve))) s = scurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_pkey))) s = spkey /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_curve))) s = ccurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_pkey))) s = cpkey /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    (~(scurve = word 0)
                     ==> read (memory :> bytes16 scurve) s = iana)) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_get1_EC_KEY))) s = gkf /\
               read (memory :> bytes64(word(pc + got_EC_KEY_check_fips))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EC_KEY_check_key))) s =
               kcf /\
               read (memory :> bytes64(word(pc + got_EC_KEY_free))) s = eff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cxf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_derive_init))) s = dif /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_derive_set_peer))) s = spf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_derive))) s =
               dvf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if conn = word 0 \/ config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  read (memory :> bytes(shared_key,24)) s = blob
                else if override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ECC_PREFERENCES /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  read (memory :> bytes(shared_key,24)) s = blob
                else if prefs = word 0 \/ scurve = word 0 \/ ccurve = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  read (memory :> bytes(shared_key,24)) s = blob
                else if ~(scurve = ccurve) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  read (memory :> bytes(shared_key,24)) s = blob
                else if own = word 0 \/ peer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  read (memory :> bytes(shared_key,24)) s = blob
                else
                  ?m' h'.
                    read (memory :> bytes(ka,kl)) s = m' /\
                    evp_kex_frame kv ko m (word 0) m' /\
                    heap_repr h' s /\
                    (if read X0 s = word 0 then
                       LENGTH(dh g k pp) < 2 EXP 32 /\
                       (g = 948 ==> ~ALL (\b:byte. b = word 0) (dh g k pp)) /\
                       ?p. read (memory :> bytes64 shared_key) s = p /\
                           read (memory :> bytes32
                                  (word_add shared_key (word 8))) s =
                           word(LENGTH(dh g k pp)) /\
                           read (memory :> bytes32
                                  (word_add shared_key (word 12))) s =
                           word(LENGTH(dh g k pp)) /\
                           read (memory :> bytelist(p,LENGTH(dh g k pp))) s =
                           dh g k pp /\
                           (if LENGTH(dh g k pp) = 0
                            then p = word 0 /\ live h' = live h
                            else bit 0 (read (memory :> bytes8
                                               (word_add shared_key (word 16)))
                                             s) /\
                                 live h' = CONS (p,LENGTH(dh g k pp)) (live h))
                     else
                       read X0 s = word 0xffffffff /\ live h' = live h /\
                       (read (memory :> bytes(shared_key,24)) s = blob \/
                        read (memory :> bytes64 shared_key) s = word 0 /\
                        read (memory :> bytes32
                               (word_add shared_key (word 8))) s =
                        word 0 /\
                        read (memory :> bytes32
                               (word_add shared_key (word 12))) s =
                        word 0 /\
                        read (memory :> bytes8
                               (word_add shared_key (word 16))) s =
                        word 0))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(shared_key,24);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 304)),
                                      sk + 304)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
