(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_wipe_keys(conn) in the image: for a NULL conn the error    *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise, for the struct  *)
(* s2n_connection at conn, it frees the keys of the connection in turn: the  *)
(* server's and then the client's public key of the handshake parameters     *)
(* (s2n_pkey_free and then s2n_pkey_zero_init: the AWS-LC key epk1, epk2 is  *)
(* freed and the 48 bytes of the struct s2n_pkey become 0), the X.509        *)
(* validator (s2n_x509_validator_wipe, whose result is ignored: the store    *)
(* context ctx and the chain ch are freed, the CRL lookup list crl with its  *)
(* memory v is released, and the fields become 0), the server's DH          *)
(* parameters (s2n_dh_params_free: the DH key dh is freed and its pointer    *)
(* becomes NULL), the key shares (s2n_connection_wipe_all_keyshares: the     *)
(* keys k1 to k4 are freed and the blobs b1 to b6 released), the KEM         *)
(* parameters (s2n_kem_free: the blobs kb1, kb2 and kb3 released), and the   *)
(* blobs of the client's certificate chain cc and of the certificate         *)
(* transparency response ct (s2n_free: zeroed and freed, their 24 bytes 0).  *)
(* A blob that is released and owns memory has its memory zeroed and its     *)
(* block freed; s2n_connection_wipe_all_keyshares and s2n_kem_free keep an   *)
(* empty blob as it is, and s2n_free makes the 24 bytes 0. The result is 0   *)
(* (-1 as soon as a callee other than s2n_x509_validator_wipe fails, which   *)
(* the statement excludes).                                                  *)
(*                                                                           *)
(* The statement assumes the preconditions of the callees (see their specs): *)
(* the six keys of AWS-LC NULL or keys, and different (s2n_evp_keys_freeable *)
(* of s2n_connection_wipe_all_keyshares_spec.ml), ctx and ch NULL or a store *)
(* context and a chain, dh NULL or a DH key, the CRL lookup list as          *)
(* s2n_array_free_spec.ml covers it, and the eleven blobs freeable and       *)
(* distinct (s2n_kem_free_spec.ml), none owning the CRL list's blocks. The   *)
(* decoders of AWS-LC's region (ka,kl) for keys (kv, ko), X.509 objects (xv, *)
(* xo) and DH keys (dhv, dho) are tied together as in                        *)
(* s2n_crypto_parameters_free_spec.ml: a call that keeps the other objects   *)
(* of one kind keeps the decoders of the other kinds. Afterwards the freed   *)
(* objects are gone and the others keep their values, and the allocator ends *)
(* with the live blocks of h other than those released (s2n_cwk_freed),      *)
(* which keep their contents cont. The connection, the thread-local block,   *)
(* the stack and (ka,kl) are apart from the owned regions (as in             *)
(* s2n_tls13_compute_shared_secret_spec.ml; s2n_connection_free, whose       *)
(* connection is a live block of the allocator, needs forms of the callees   *)
(* for structs inside a live block). The frame has the parameters of the key *)
(* exchange (592, 440 bytes), the public keys and the client's chain (1032,  *)
(* 120 bytes), the certificate transparency response and the fields of the   *)
(* validator that are written. The function uses 32 bytes of stack for its   *)
(* frame and, below it, the stack of its callees (at most sk + 176 bytes,    *)
(* for s2n_x509_validator_wipe); the frame is conditional on conn being      *)
(* NULL.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_zero_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_dh_params_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_all_keyshares_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_wipe_keys"; "s2n_pkey_free"; "s2n_pkey_zero_init";
   "s2n_x509_validator_wipe"; "s2n_dh_params_free";
   "s2n_connection_wipe_all_keyshares"; "s2n_kem_free"; "s2n_free";
   "s2n_connection_size"; "s2n_connection__kex_params";
   "s2n_connection__kex_params_size";
   "s2n_connection__kex_params__server_dh_params__dh";
   "s2n_connection__kex_params__kem_params";
   "s2n_connection__kex_params__kem_params__public_key";
   "s2n_connection__kex_params__kem_params__private_key";
   "s2n_connection__kex_params__kem_params__shared_secret";
   "s2n_connection__handshake_params__server_public_key__pkey";
   "s2n_connection__handshake_params__client_public_key__pkey";
   "s2n_connection__handshake_params__client_cert_chain";
   "s2n_connection__ct_response"; "s2n_connection__x509_validator";
   "s2n_connection__x509_validator__trust_store";
   "s2n_connection__x509_validator__store_ctx";
   "s2n_connection__x509_validator__skip_cert_validation";
   "s2n_connection__x509_validator__max_chain_depth";
   "s2n_connection__x509_validator__cert_chain_from_wire";
   "s2n_connection__x509_validator__state";
   "s2n_connection__x509_validator__crl_lookup_list";
   "s2n_wak_sekey"; "s2n_wak_cekey"; "s2n_wak_skkey"; "s2n_wak_ckkey";
   "s2n_wak_spub"; "s2n_wak_spriv"; "s2n_wak_sss"; "s2n_wak_cpub";
   "s2n_wak_cpriv"; "s2n_wak_css"; "s2n_array_size"; "s2n_array__mem";
   "got_EVP_PKEY_free"; "got_X509_STORE_CTX_free";
   "got_OPENSSL_sk_pop_free_ex"; "got_globdat_X509_free"; "got_DH_free";
   "got_free"; "got_memset"; "data_s2n_mem_free_cb"; "data_initialized";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"];;

let () = assert
 (map layout ["s2n_connection_size"; "s2n_connection__kex_params";
              "s2n_connection__kex_params_size";
              "s2n_connection__kex_params__server_dh_params__dh";
              "s2n_connection__kex_params__kem_params";
              "s2n_connection__kex_params__kem_params__public_key";
              "s2n_connection__kex_params__kem_params__private_key";
              "s2n_connection__kex_params__kem_params__shared_secret";
              "s2n_connection__handshake_params__server_public_key__pkey";
              "s2n_connection__handshake_params__client_public_key__pkey";
              "s2n_connection__handshake_params__client_cert_chain";
              "s2n_connection__ct_response";
              "s2n_connection__x509_validator"] =
  [4280; 592; 440; 592; 904; 912; 936; 960; 1032; 1080; 1128; 2680; 3592]);;

(* ------------------------------------------------------------------------- *)
(* Short names for the fields of the connection that the function reads or   *)
(* writes (offsets.ml has them with names too long for a line).              *)
(* ------------------------------------------------------------------------- *)

let s2n_cwk_field f = layout("s2n_connection__" ^ f);;

install_layout
 ["s2n_cwk_spkey", s2n_cwk_field "handshake_params__server_public_key__pkey";
  "s2n_cwk_cpkey", s2n_cwk_field "handshake_params__client_public_key__pkey";
  "s2n_cwk_dh", s2n_cwk_field "kex_params__server_dh_params__dh";
  "s2n_cwk_kpub", s2n_cwk_field "kex_params__kem_params__public_key";
  "s2n_cwk_kpriv", s2n_cwk_field "kex_params__kem_params__private_key";
  "s2n_cwk_kss", s2n_cwk_field "kex_params__kem_params__shared_secret";
  "s2n_cwk_cc", s2n_cwk_field "handshake_params__client_cert_chain";
  "s2n_cwk_ct", s2n_cwk_field "ct_response";
  "s2n_cwk_vts", s2n_cwk_field "x509_validator__trust_store";
  "s2n_cwk_vctx", s2n_cwk_field "x509_validator__store_ctx";
  "s2n_cwk_vskip", s2n_cwk_field "x509_validator__skip_cert_validation";
  "s2n_cwk_vdepth", s2n_cwk_field "x509_validator__max_chain_depth";
  "s2n_cwk_vch", s2n_cwk_field "x509_validator__cert_chain_from_wire";
  "s2n_cwk_vstate", s2n_cwk_field "x509_validator__state";
  "s2n_cwk_vcrl", s2n_cwk_field "x509_validator__crl_lookup_list"];;

let () = assert
 (map layout ["s2n_cwk_spkey"; "s2n_cwk_cpkey"; "s2n_cwk_dh"; "s2n_cwk_kpub";
              "s2n_cwk_kpriv"; "s2n_cwk_kss"; "s2n_cwk_cc"; "s2n_cwk_ct";
              "s2n_cwk_vts"; "s2n_cwk_vctx"; "s2n_cwk_vskip";
              "s2n_cwk_vdepth"; "s2n_cwk_vch"; "s2n_cwk_vstate";
              "s2n_cwk_vcrl"] =
  [1032; 1080; 592; 912; 936; 960; 1128; 2680; 3592; 3600; 3608; 3610;
   3616; 3624; 3632]);;

(* ------------------------------------------------------------------------- *)
(* The addresses of the blocks that the function releases: the CRL lookup    *)
(* list and its memory (if the list is not NULL), and those of the blobs bs. *)
(* ------------------------------------------------------------------------- *)

let s2n_cwk_freed = new_definition
 `s2n_cwk_freed (crl:int64) v (bs:num list) =
    APPEND (if crl = word 0 then [] else [crl; s2n_blobv_data v])
           (MAP s2n_blobv_data bs)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn epk1 epk2 ctx ch crl v dh k1 k2 k3 k4 b1 b2 b3 b4 b5 b6 kb1 kb2 kb3
   cc ct m h cont pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free ff sk tga msf pkf xcf xpf
   xff dff ka kl (kv:num->int64->kex_obj option) (ko:num->K)
   (xv:num->int64->x509_obj option) (xo:num->K) (dhv:num->int64->bool)
   (dho:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_pkey_free_contract pkf ea el ev sk ka kl kv ko /\
     x509_store_ctx_free_contract xcf ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract xpf ea el ev sk ka kl xv xo pc xff /\
     dh_free_contract dff ea el ev sk ka kl dhv dho /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2 /\ dhv m1 = dhv m2) /\
     (!m1 m2. xo m1 = xo m2 ==> kv m1 = kv m2 /\ dhv m1 = dhv m2) /\
     (!m1 m2. dho m1 = dho m2 ==> kv m1 = kv m2 /\ xv m1 = xv m2) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 208)),sk + 208]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 208)),sk + 208))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 208)),sk + 208] /\
          s2n_evp_keys_freeable kv m [epk1; epk2; k1; k2; k3; k4] /\
          (ctx = word 0 \/ xv m ctx = SOME X509_store_ctx) /\
          (ch = word 0 \/ ?n. xv m ch = SOME(X509_cert_stack n)) /\
          (dh = word 0 \/ dhv m dh) /\
          (~(crl = word 0)
           ==> MEM (crl,s2n_array_size) (live h) /\
               s2n_blob_freeable (live h) v /\ ~(s2n_blobv_data v = crl) /\
               ALL (\b. ~(s2n_blobv_data b = crl) /\
                        (s2n_blobv_data b = word 0 \/
                         ~(s2n_blobv_data b = s2n_blobv_data v)))
                   [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]) /\
          ALL (s2n_blob_freeable (live h))
              [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct] /\
          s2n_blobs_distinct [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_wipe_keys) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_cwk_spkey))) s = epk1 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_cwk_cpkey))) s = epk2 /\
                    read (memory :> bytes64(word_add conn (word s2n_cwk_vctx)))
                         s = ctx /\
                    read (memory :> bytes64(word_add conn (word s2n_cwk_vch)))
                         s = ch /\
                    read (memory :> bytes64(word_add conn (word s2n_cwk_vcrl)))
                         s = crl /\
                    (~(crl = word 0)
                     ==> read (memory :> bytes(word_add crl
                                (word s2n_array__mem),24)) s = v) /\
                    read (memory :> bytes64(word_add conn (word s2n_cwk_dh)))
                         s = dh /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_wak_sekey))) s = k1 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_wak_cekey))) s = k2 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_wak_skkey))) s = k3 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_wak_ckkey))) s = k4 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_spub),
                                          24)) s = b1 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_spriv),
                                          24)) s = b2 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_sss),
                                          24)) s = b3 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_cpub),
                                          24)) s = b4 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_cpriv),
                                          24)) s = b5 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_css),
                                          24)) s = b6 /\
                    read (memory :> bytes(word_add conn (word s2n_cwk_kpub),
                                          24)) s = kb1 /\
                    read (memory :> bytes(word_add conn (word s2n_cwk_kpriv),
                                          24)) s = kb2 /\
                    read (memory :> bytes(word_add conn (word s2n_cwk_kss),
                                          24)) s = kb3 /\
                    read (memory :> bytes(word_add conn (word s2n_cwk_cc),
                                          24)) s = cc /\
                    read (memory :> bytes(word_add conn (word s2n_cwk_ct),
                                          24)) s = ct) /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pkf /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               xcf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = xpf /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_DH_free))) s = dff /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,n). ~MEM q (s2n_cwk_freed crl v
                             [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]))
                           (live h)))
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (FILTER (\(q,n). ~MEM q (s2n_cwk_freed crl v
                                [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc;
                                 ct]))
                              (live h))
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(word_add conn (word s2n_cwk_spkey),48))
                       s = 0 /\
                  read (memory :> bytes(word_add conn (word s2n_cwk_cpkey),48))
                       s = 0 /\
                  read (memory :> bytes64(word_add conn (word s2n_cwk_vts)))
                       s = word 0 /\
                  read (memory :> bytes64(word_add conn (word s2n_cwk_vctx)))
                       s = word 0 /\
                  read (memory :> bytes8(word_add conn (word s2n_cwk_vskip)))
                       s = word 0 /\
                  read (memory :> bytes16(word_add conn (word s2n_cwk_vdepth)))
                       s = word 0 /\
                  read (memory :> bytes64(word_add conn (word s2n_cwk_vch)))
                       s = word 0 /\
                  read (memory :> bytes32(word_add conn (word s2n_cwk_vstate)))
                       s = word 0 /\
                  read (memory :> bytes64(word_add conn (word s2n_cwk_vcrl)))
                       s = word 0 /\
                  read (memory :> bytes64(word_add conn (word s2n_cwk_dh)))
                       s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_wak_sekey))) s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_wak_cekey))) s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_wak_skkey))) s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_wak_ckkey))) s = word 0 /\
                  read (memory :> bytes(word_add conn (word s2n_wak_spub),24))
                       s = (if s2n_blobv_data b1 = word 0 then b1 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_spriv),24))
                       s = (if s2n_blobv_data b2 = word 0 then b2 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_sss),24))
                       s = (if s2n_blobv_data b3 = word 0 then b3 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_cpub),24))
                       s = (if s2n_blobv_data b4 = word 0 then b4 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_cpriv),24))
                       s = (if s2n_blobv_data b5 = word 0 then b5 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_wak_css),24))
                       s = (if s2n_blobv_data b6 = word 0 then b6 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_cwk_kpub),24))
                       s = (if s2n_blobv_data kb1 = word 0 then kb1 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_cwk_kpriv),24))
                       s = (if s2n_blobv_data kb2 = word 0 then kb2 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_cwk_kss),24))
                       s = (if s2n_blobv_data kb3 = word 0 then kb3 else 0) /\
                  read (memory :> bytes(word_add conn (word s2n_cwk_cc),24))
                       s = 0 /\
                  read (memory :> bytes(word_add conn (word s2n_cwk_ct),24))
                       s = 0 /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        (!q. ~(q = word 0) /\
                             ~MEM q [epk1; epk2; k1; k2; k3; k4]
                             ==> kv m' q = kv m q) /\
                        ALL (\q. ~(q = word 0) ==> kv m' q = NONE)
                            [epk1; epk2; k1; k2; k3; k4] /\
                        (!q. ~(q = word 0) /\ ~MEM q [ctx; ch]
                             ==> xv m' q = xv m q) /\
                        (~(ctx = word 0) ==> xv m' ctx = NONE) /\
                        (~(ch = word 0) ==> xv m' ch = NONE) /\
                        (!q. ~(q = word 0) /\ ~(q = dh)
                             ==> (dhv m' q <=> dhv m q)) /\
                        (~(dh = word 0) ==> ~dhv m' dh)) /\
                  (?h'. heap_repr h' s /\
                        live h' =
                        FILTER (\(q,n). ~MEM q (s2n_cwk_freed crl v
                                 [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc;
                                  ct]))
                               (live h) /\
                        ALL (\blk. read (memory :> bytes blk) s = cont blk)
                            (live h'))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 208)),sk + 208)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                                    (word s2n_connection__kex_params),
                                   s2n_connection__kex_params_size);
                   memory :> bytes(word_add conn (word s2n_cwk_spkey),120);
                   memory :> bytes(word_add conn (word s2n_cwk_ct),24);
                   memory :> bytes(word_add conn (word s2n_cwk_vts),17);
                   memory :> bytes(word_add conn (word s2n_cwk_vdepth),2);
                   memory :> bytes(word_add conn (word s2n_cwk_vch),12);
                   memory :> bytes(word_add conn (word s2n_cwk_vcrl),8);
                   memory :> bytes(tlsb,libs2n_tls_size);
                   memory :> bytes(ka,kl);
                   memory :> bytes(word_sub stackpointer (word(sk + 208)),
                                   sk + 208)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
