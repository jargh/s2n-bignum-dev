(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send(conn, out) in the image: the data of the        *)
(* key_share extension of the server (RFC 8446, 4.2.8) for the struct        *)
(* s2n_connection at conn, written to the struct s2n_stuffer at out (data    *)
(* bdata, size bsize, read cursor rc, write cursor wc, high water mark hwm   *)
(* and flags byte fl), for the group already chosen in the connection:       *)
(* either an ECDHE curve (kex_params.server_ecc_evp_params, the struct       *)
(* s2n_ecc_evp_params at conn + 600: the curve at 0 and the key at 8) or a   *)
(* KEM group (the kem_group kg of kex_params.server_kem_group_params, a      *)
(* struct s2n_kem_group: its IANA identifier kgiana at 8, its curve kgcurve  *)
(* at 16, its KEM kgkem at 24 and its send_kem_first flag in bit 0 of the    *)
(* byte kfirst at 32).                                                       *)
(*                                                                           *)
(* If conn or out is NULL the error S2N_ERR_NULL is reported, and if both or *)
(* neither of the curve and kg are set the error                             *)
(* S2N_ERR_INVALID_SUPPORTED_GROUP_STATE; the result is then -1. If the      *)
(* current message is a HelloRetryRequest (s2n_is_hello_retry_message, as in *)
(* its statement, with the state machine sm, the handshake type htype, the   *)
(* message number mn and the TLS 1.2 table hs12), only the group is written: *)
(* the 2 bytes tls_key_share_hello_retry_request of common/tls13.ml          *)
(* (KeyShareHelloRetryRequest) of the curve's identifier ciana or of kgiana, *)
(* and the result is 0. Otherwise:                                           *)
(*                                                                           *)
(*  - for a curve: s2n_server_key_share_send_check_ecdhe checks the          *)
(*    connection (the result is -1 if that fails, with config, override,     *)
(*    cpolicy, the curve preferences eprefs, the client's curve ccurve and   *)
(*    key cpkey as in its statement), and s2n_ecdhe_parameters_send writes   *)
(*    the KeyShareEntry of the server's new key pair (as in its statement,   *)
(*    with the curve's NID cnid, share size ccs and generation function cgk; *)
(*    the server's key pointer is NULL on entry): on success (0) the 4 + ccs *)
(*    bytes after the write cursor are                                       *)
(*    tls_key_share_server (ciana,pub (val cnid) k), KeyShareServerHello,    *)
(*    for the new key pair of the private key k;                             *)
(*  - for a KEM group: s2n_server_key_share_send_check_pq checks the         *)
(*    connection (the result is -1 if that fails, with the KEM preferences   *)
(*    kprefs, the client's group ckg, KEM ckem and public key as in its      *)
(*    statement), then the 2 bytes of kgiana are written, 2 bytes are        *)
(*    reserved for the length (s2n_stuffer_reserve_uint16), the key_exchange *)
(*    is written and its length filled in (s2n_stuffer_write_vector_size).   *)
(*    The key_exchange is the KEM ciphertext for the client's public key     *)
(*    (s2n_kem_send_ciphertext with the client's KEM parameters at           *)
(*    conn + 776, whose shared secret goes into a new block p of the         *)
(*    allocator) if kgcurve is the curve none (the GOT slot                  *)
(*    got_s2n_ecc_curve_none holds its address, data_s2n_ecc_curve_none),    *)
(*    and otherwise the ciphertext and the public value of a new key pair of *)
(*    the server's hybrid curve hcurve                                       *)
(*    (s2n_server_key_share_send_hybrid_partial_ecc, with the parameters at  *)
(*    conn + 752), in the order that the flag says (the ciphertext first if  *)
(*    it is set), concatenated with no lengths of their own                  *)
(*    (s2n_kss_ke_gcc13_O2 below). On success (0) the bytes after the write  *)
(*    cursor are tls_key_share_server (kgiana,ke), for the key_exchange ke   *)
(*    of the randomness x of the encapsulation and the private key k.        *)
(*                                                                           *)
(* On success the write cursor advances over the bytes written and the high  *)
(* water mark becomes the larger of itself and the new cursor; on any other  *)
(* result the result is -1 (with the error of the step that failed, which    *)
(* the statement does not specify after the checks). In every case the live  *)
(* blocks of the allocator keep their contents, its state is h, or h1 after  *)
(* the allocation of the KEM's secret (alloc h (val ksslen) = (p,h1)), and   *)
(* AWS-LC's objects other than the new key pk (at conn + 608 or conn + 760)  *)
(* keep their values.                                                        *)
(*                                                                           *)
(* The statement has the hypotheses of the callees' statements: the          *)
(* contracts of AWS-LC (key agreement and KEM) and of the allocator, the     *)
(* encapsulation function of the KEM is s2n_evp_kem_encapsulate, the         *)
(* generation functions are those of X25519 or the NIST curves, the server's *)
(* key pointers are NULL; the bytes written fit after the write cursor (the  *)
(* stuffer's data pointer is not NULL and its data do not wrap around), the  *)
(* KEM group has a KEM, and the structures, the stuffer and its data are     *)
(* apart from what the callees write (and, as in                             *)
(* s2n_kem_send_ciphertext_spec.ml, from the owned regions of the            *)
(* allocator). It uses 64 bytes of stack for its frame and sk + 288 below    *)
(* it for its callees.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kem_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_vector_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pq_is_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_ecdhe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_pq_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecdhe_parameters_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_send_ciphertext_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_hybrid_partial_ecc_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The key_exchange of a KEM group: the ciphertext ct alone for a pure KEM   *)
(* group, and otherwise ct and the ECDHE public value ecc in the order of    *)
(* the group's flag (ct first if it is set).                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_kss_ke_gcc13_O2 = new_definition
 `s2n_kss_ke_gcc13_O2 (pure:bool) (kemfirst:bool) (ct:byte list)
                      (ecc:byte list) =
    if pure then ct else if kemfirst then APPEND ct ecc else APPEND ecc ct`;;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_key_share_send"; "s2n_is_hello_retry_message";
   "s2n_stuffer_write_uint16"; "s2n_stuffer_reserve_uint16";
   "s2n_stuffer_write_vector_size"; "s2n_pq_is_enabled";
   "s2n_server_key_share_send_check_ecdhe";
   "s2n_server_key_share_send_check_pq"; "s2n_ecdhe_parameters_send";
   "s2n_kem_send_ciphertext"; "s2n_server_key_share_send_hybrid_partial_ecc";
   "got_s2n_ecc_curve_none"; "data_s2n_ecc_curve_none";
   "s2n_kem_group__curve"; "s2n_kem_group__send_kem_first";
   "data_tls13_handshakes"; "data_handshakes"; "HELLO_RETRY_MSG";
   "S2N_ERR_NULL"; "S2N_ERR_INVALID_SUPPORTED_GROUP_STATE"];;

let () = assert (layout "s2n_kem_group__curve" = 16 &&
                 layout "s2n_kem_group__send_kem_first" = 32 &&
                 layout "s2n_ecdhe_server_curve" = 600 &&
                 layout "s2n_ecdhe_server_pkey" = 608);;

let S2N_SERVER_KEY_SHARE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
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
               ALL (nonoverlapping (cpkdata,val pklen)) regions /\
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

let S2N_SERVER_KEY_SHARE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
