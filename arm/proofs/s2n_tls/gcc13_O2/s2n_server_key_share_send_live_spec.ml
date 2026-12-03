(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send(conn, out) in the image (see                    *)
(* s2n_server_key_share_send_spec.ml) for a client's KEM public key (the     *)
(* pklen bytes at cpkdata, the data of the blob of the public key of the     *)
(* client's KEM parameters) that is a live block (cpkdata,val pklen) of the  *)
(* allocator in state h, as s2n_kem_recv_public_key leaves it, instead of    *)
(* apart from the owned regions of the allocator; the KEM share is made with *)
(* s2n_kem_send_ciphertext_live_spec.ml. The rest of the statement (all the  *)
(* cases, the other hypotheses and the frame) is that of                     *)
(* s2n_server_key_share_send_spec.ml.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_send_ciphertext_live_spec.ml";;

let S2N_SERVER_KEY_SHARE_SEND_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out curve kg sm htype mn hs12 config override cpolicy eprefs ccurve
   cpkey ciana cnid ccs cgk skem kprefs cnt groups g ids kgiana kgkem ckg ckem
   pklen cpkdata cpksz kgcurve kfirst enc knid ksslen kctlen pkb hcurve hnid
   hcs hgk bdata bsize rc wc hwm fl m h cont p h1 pc returnaddress
   stackpointer regions align (heap_repr:H->armstate->bool) live alloc free
   fm ff sk tga msf mmf cnf pif scf pgf cxf kif kgf pff cff gef osf nrf enf
   ka kl (kv:num->int64->kex_obj option) (ko:num->K)
   (pub:num->num->byte list) (kct:num->byte list->num->byte list)
   (kss:num->byte list->num->byte list) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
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
     alloc h (val ksslen) = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 352)),sk + 352]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 352)),sk + 352))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0) /\ ~(out = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          val htype < 256 /\ val mn < 32 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word_sub stackpointer (word(sk + 352)),sk + 352;
            tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (word_add conn (word 592),440)) regions /\
          ALL (nonoverlapping (word_add conn (word 592),440))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl] /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                (word_sub stackpointer (word(sk + 352)),sk + 352) /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size)
                     (word_sub stackpointer (word(sk + 352)),sk + 352))) /\
          val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
          ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (out,40)) regions /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 352)),sk + 352;
            tlsb,libs2n_tls_size; ea,el; ka,kl; bdata,val bsize;
            word_add conn (word 592),440] /\
          ALL (nonoverlapping (bdata,val bsize)) regions /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 352)),sk + 352;
            tlsb,libs2n_tls_size; ea,el; ka,kl;
            word_add conn (word 592),440] /\
          (~(curve = word 0)
           ==> val wc + 4 + val ccs <= val bsize /\ ~(ccs = word 0) /\
               ALL (nonoverlapping (curve,32))
                [word_sub stackpointer (word(sk + 352)),sk + 352;
                 tlsb,libs2n_tls_size; ka,kl; word_add conn (word 592),440;
                 out,40; bdata,val bsize] /\
               (~(cgk = word 0)
                ==> cgk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
                    cgk = word(pc + s2n_ecc_evp_generate_key_nist_curves))) /\
          ALL (nonoverlapping
                (word_add ckem (word s2n_kem__public_key_length),2))
           [word_sub stackpointer (word(sk + 352)),sk + 352;
            tlsb,libs2n_tls_size] /\
          (~(kg = word 0)
           ==> ~(kgkem = word 0) /\
               ALL (nonoverlapping (kg,s2n_kem_group_size))
                [word_sub stackpointer (word(sk + 352)),sk + 352;
                 tlsb,libs2n_tls_size; ka,kl; out,40; bdata,val bsize] /\
               (~(ckem = word 0)
                ==> ALL (nonoverlapping (ckem,48)) regions /\
                    ALL (nonoverlapping (ckem,48))
                     [word_sub stackpointer (word(sk + 352)),sk + 352;
                      tlsb,libs2n_tls_size; ka,kl;
                      word_add conn (word 592),440; out,40;
                      bdata,val bsize]) /\
               ~(ksslen = word 0) /\ ~(kctlen = word 0) /\
               (~(enc = word 0)
                ==> enc = word(pc + s2n_evp_kem_encapsulate)) /\
               MEM (cpkdata,val pklen) (live h) /\
               ALL (nonoverlapping (cpkdata,val pklen))
                [word_sub stackpointer (word(sk + 352)),sk + 352;
                 tlsb,libs2n_tls_size; ka,kl; word_add conn (word 592),440;
                 out,40; bdata,val bsize] /\
               (~(kprefs = word 0)
                ==> ALL (nonoverlapping (kprefs,32))
                     [word_sub stackpointer (word(sk + 352)),sk + 352;
                      tlsb,libs2n_tls_size] /\
                    (!j. j < val(cnt:byte)
                         ==> ALL (nonoverlapping
                                   (word_add groups (word(8 * j)),8))
                              [word_sub stackpointer (word(sk + 352)),sk + 352;
                               tlsb,libs2n_tls_size] /\
                             ALL (nonoverlapping
                                   (word_add (g j)
                                     (word s2n_kem_group__iana_id),2))
                              [word_sub stackpointer (word(sk + 352)),sk + 352;
                               tlsb,libs2n_tls_size])) /\
               (~(kgcurve = word(pc + data_s2n_ecc_curve_none))
                ==> val wc + 4 + val kctlen + val hcs <= val bsize /\
                    val kctlen + val hcs < 65536 /\ ~(hcs = word 0) /\
                    ~(hcurve = word 0) /\
                    ALL (nonoverlapping (hcurve,32)) regions /\
                    ALL (nonoverlapping (hcurve,32))
                     [word_sub stackpointer (word(sk + 352)),sk + 352;
                      tlsb,libs2n_tls_size; ka,kl;
                      word_add conn (word 592),440; out,40;
                      bdata,val bsize] /\
                    (~(hgk = word 0)
                     ==> hgk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
                         hgk =
                         word(pc + s2n_ecc_evp_generate_key_nist_curves))) /\
               (kgcurve = word(pc + data_s2n_ecc_curve_none)
                ==> val wc + 4 + val kctlen <= val bsize)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_key_share_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_curve))) s = curve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_pkey))) s = word 0 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_skg))) s = kg /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
                    sm /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
                    htype /\
                    read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
                    mn /\
                    read (memory :> bytes64(word_add conn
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
                                    s = eprefs /\
                              read (memory :> bytes64(word_add
                                     (if override = word 0 then cpolicy
                                      else override)
                                     (word
                                      s2n_security_policy__kem_preferences)))
                                    s = kprefs)) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_curve))) s = ccurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_pkey))) s = cpkey /\
                    (~(curve = word 0)
                     ==> read (memory :> bytes16 curve) s = ciana /\
                         read (memory :> bytes32(word_add curve (word 4))) s =
                         cnid /\
                         read (memory :> bytes8(word_add curve (word 16))) s =
                         ccs /\
                         read (memory :> bytes64(word_add curve (word 24))) s =
                         cgk) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_skem))) s = skem /\
                    (~(kg = word 0)
                     ==> read (memory :> bytes16(word_add kg
                                (word s2n_kem_group__iana_id))) s = kgiana /\
                         read (memory :> bytes64(word_add kg
                                (word s2n_kem_group__curve))) s = kgcurve /\
                         read (memory :> bytes64(word_add kg
                                (word s2n_kem_group__kem))) s = kgkem /\
                         read (memory :> bytes8(word_add kg
                                (word s2n_kem_group__send_kem_first))) s =
                         kfirst) /\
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
                           (word s2n_kss_hpe_pkey))) s = word 0 /\
                    (~(hcurve = word 0)
                     ==> read (memory :> bytes32(word_add hcurve (word 4))) s =
                         hnid /\
                         read (memory :> bytes8(word_add hcurve (word 16))) s =
                         hcs /\
                         read (memory :> bytes64
                                (word_add hcurve (word 24))) s = hgk)) /\
               read (memory :> bytes16(word_add ckem
                      (word s2n_kem__public_key_length))) s = pklen /\
               (~(ckem = word 0)
                ==> read (memory :> bytes64(word_add ckem
                           (word s2n_kem__encapsulate))) s = enc /\
                    read (memory :> bytes32(word_add ckem
                           (word s2n_kem__kem_nid))) s = knid /\
                    read (memory :> bytes16(word_add ckem
                           (word s2n_kem__shared_secret_key_length))) s =
                    ksslen /\
                    read (memory :> bytes16(word_add ckem
                           (word s2n_kem__ciphertext_length))) s = kctlen /\
                    read (memory :> bytelist(cpkdata,val pklen)) s = pkb) /\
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
               (~(out = word 0)
                ==> read (memory :> bytes64 out) s = bdata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    bsize /\
                    read (memory :> bytes32(word_add out (word 24))) s = rc /\
                    read (memory :> bytes32(word_add out (word 28))) s = wc /\
                    read (memory :> bytes32(word_add out (word 32))) s = hwm /\
                    read (memory :> bytes8(word_add out (word 36))) s = fl) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s =
               word(pc + data_s2n_ecc_curve_none) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if conn = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s
                else if (curve = word 0 <=> kg = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_SUPPORTED_GROUP_STATE /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s
                else if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                         (val mn) = HELLO_RETRY_MSG then
                  read X0 s = word 0 /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s /\
                  read (memory :> bytelist
                         (word_add bdata (word(val wc)),2)) s =
                  tls_key_share_hello_retry_request
                   (if curve = word 0 then kgiana else ciana) /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word(val wc + 2) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 2))
                else if ~(curve = word 0) then
                  heap_repr h s /\
                  ?pk m'. read (memory :> bytes(ka,kl)) s = m' /\
                          evp_kex_frame kv ko m pk m' /\
                          (if read X0 s = word 0
                           then read (memory :> bytes64(word_add conn
                                        (word s2n_ecdhe_server_pkey))) s =
                                pk /\
                                ~(pk = word 0) /\ kv m pk = NONE /\
                                ?k. kv m' pk =
                                    SOME(Kex_pkey
                                          (Evp_pkey_pair (val cnid) k)) /\
                                    LENGTH(pub (val cnid) k) = val ccs /\
                                    read (memory :> bytelist
                                           (word_add bdata (word(val wc)),
                                            4 + val ccs)) s =
                                    tls_key_share_server
                                     (ciana,pub (val cnid) k) /\
                                    read (memory :> bytes32
                                           (word_add out (word 28))) s =
                                    word(val wc + 4 + val ccs) /\
                                    read (memory :> bytes32
                                           (word_add out (word 32))) s =
                                    word(MAX (val hwm) (val wc + 4 + val ccs))
                           else read X0 s = word 0xffffffff)
                else
                  ?h' pk m'.
                    heap_repr h' s /\
                    read (memory :> bytes(ka,kl)) s = m' /\
                    evp_kex_frame kv ko m pk m' /\
                    (if read X0 s = word 0
                     then h' = h1 /\ ~(p = word 0) /\
                          live h1 = CONS (p,val ksslen) (live h) /\
                          read (memory :> bytes64(word_add conn (word 832)))
                               s = p /\
                          read (memory :> bytes32(word_add conn (word 840)))
                               s = word_zx ksslen /\
                          read (memory :> bytes32(word_add conn (word 844)))
                               s = word_zx ksslen /\
                          bit 0 (read (memory :> bytes8
                                        (word_add conn (word 848))) s) /\
                          ?x k.
                            LENGTH(kct (val knid) pkb x) = val kctlen /\
                            LENGTH(kss (val knid) pkb x) = val ksslen /\
                            read (memory :> bytelist(p,val ksslen)) s =
                            kss (val knid) pkb x /\
                            (kgcurve = word(pc + data_s2n_ecc_curve_none)
                             ==> pk = word 0) /\
                            (~(kgcurve = word(pc + data_s2n_ecc_curve_none))
                             ==> read (memory :> bytes64(word_add conn
                                        (word s2n_kss_hpe_pkey))) s = pk /\
                                 ~(pk = word 0) /\ kv m pk = NONE /\
                                 kv m' pk =
                                 SOME(Kex_pkey(Evp_pkey_pair (val hnid) k)) /\
                                 LENGTH(pub (val hnid) k) = val hcs) /\
                            read (memory :> bytelist
                                   (word_add bdata (word(val wc)),
                                    4 + LENGTH(s2n_kss_ke_gcc13_O2
                                     (kgcurve =
                                      word(pc + data_s2n_ecc_curve_none))
                                     (bit 0 kfirst) (kct (val knid) pkb x)
                                     (pub (val hnid) k)))) s =
                            tls_key_share_server
                             (kgiana,
                              s2n_kss_ke_gcc13_O2
                               (kgcurve = word(pc + data_s2n_ecc_curve_none))
                               (bit 0 kfirst) (kct (val knid) pkb x)
                               (pub (val hnid) k)) /\
                            read (memory :> bytes32(word_add out (word 28)))
                                 s =
                            word(val wc + 4 +
                                 LENGTH(s2n_kss_ke_gcc13_O2
                                  (kgcurve =
                                   word(pc + data_s2n_ecc_curve_none))
                                  (bit 0 kfirst) (kct (val knid) pkb x)
                                  (pub (val hnid) k))) /\
                            read (memory :> bytes32(word_add out (word 32)))
                                 s =
                            word(MAX (val hwm)
                                  (val wc + 4 +
                                   LENGTH(s2n_kss_ke_gcc13_O2
                                    (kgcurve =
                                     word(pc + data_s2n_ecc_curve_none))
                                    (bit 0 kfirst) (kct (val knid) pkb x)
                                    (pub (val hnid) k))))
                     else read X0 s = word 0xffffffff /\
                          (h' = h \/
                           h' = h1 /\
                           live h1 = (if p = word 0 then live h
                                      else CONS (p,val ksslen) (live h))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                                       (word s2n_ecdhe_server_pkey),8);
                      memory :> bytes(word_add conn (word s2n_kss_hpe_pkey),8);
                      memory :> bytes(word_add conn (word 832),24);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 352)),
                                      sk + 352)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_SERVER_KEY_SHARE_SEND_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
