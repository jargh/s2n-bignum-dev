(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_compute_pq_shared_secret(conn, shared_secret) in the image: the *)
(* shared secret of a TLS 1.3 connection that negotiated a KEM group (a      *)
(* hybrid group of an ECDHE curve and a KEM, or a pure KEM group), into the  *)
(* struct s2n_blob at shared_secret (whose 24 bytes are blob at the start),  *)
(* for the struct s2n_connection at conn. The group is the struct            *)
(* s2n_kem_group kg of the server's KEM group parameters (at                 *)
(* s2n_kss_pq_skg): its curve at 16 (for a pure KEM group the curve none,    *)
(* whose address the GOT slot got_s2n_ecc_curve_none holds), its KEM kem at  *)
(* 24 (a struct s2n_kem with the 16-bit length ksl of its shared secret at   *)
(* 18) and its send_kem_first flag (bit 0 of the byte kfirst at 32). The     *)
(* KEM's shared secret kss is the blob of the shared secret in the client's  *)
(* KEM parameters (data kssd and 32-bit size kssz, at s2n_pqss_ckss and      *)
(* s2n_pqss_ckss_sz), which s2n_kem_encapsulate filled. The ECDHE secret     *)
(* comes from the struct s2n_ecc_evp_params of the two KEM group parameters  *)
(* (the server's at s2n_kss_hpe_ecc and the client's at s2n_pqss_cecc: the   *)
(* curves spcurve and cpcurve, with the IANA values spiana and cpiana, and   *)
(* the keys spk and cpk), the local side's chosen by the connection's mode   *)
(* (the 32-bit mode at s2n_connection__mode, 1 for S2N_CLIENT) as in         *)
(* s2n_tls13_compute_ecc_shared_secret_spec.ml (pcurve, own, qcurve and peer *)
(* below): it is dh g k pp, for the key pair (g,k) at own and the public key *)
(* pp at peer. The shared secret of the group is the concatenation of the    *)
(* two secrets in the group's order, the KEM's first if the flag is set, and *)
(* the KEM's secret alone for a pure KEM group (s2n_pqss_secret_gcc13_O2     *)
(* below; this is the input of HKDF-Extract for the handshake secret, RFC    *)
(* 8446 7.1, in the hybrid key exchange of TLS 1.3).                         *)
(*                                                                           *)
(* For a NULL conn the error S2N_ERR_NULL is reported; then S2N_ERR_SAFETY   *)
(* if the curve or the key of the connection's ECDHE parameters (scurve and  *)
(* spkey, at s2n_ecdhe_server_curve and s2n_ecdhe_server_pkey) is set, and   *)
(* S2N_ERR_NULL if kssd, kg or kem is NULL; the result is then -1 and        *)
(* nothing else changes. Otherwise, unless the group is a pure KEM group,    *)
(* s2n_ecc_evp_compute_shared_secret_from_params computes the ECDHE secret   *)
(* into a blob on the stack (see its spec); then S2N_ERR_SAFETY is reported  *)
(* if kssz is not ksl, and otherwise the blob at shared_secret gets the sum  *)
(* of the two sizes with s2n_alloc, and the two secrets are written into it  *)
(* with a stuffer (s2n_stuffer_init and s2n_stuffer_write); the blob of the  *)
(* ECDHE secret is released with s2n_free_or_wipe on every path after the    *)
(* checks. The result is then 0, with the shared secret in the blob as in    *)
(* s2n_ecc_evp_compute_shared_secret_spec.ml (its length fits 32 bits, in a  *)
(* new block of the allocator unless it is empty; and for a hybrid group     *)
(* whose ECDHE key pair is of X25519, the group g = 948, the ECDHE secret is *)
(* not all zero, the check of RFC 8446, 7.4.2, which AWS-LC's derivation     *)
(* does), or -1 (with the error of the step that failed, which the statement *)
(* does not specify after the checks), when the blob keeps its bytes blob or *)
(* has its fields 0. AWS-LC's objects keep their values (evp_kex_frame at    *)
(* NULL), and the allocator ends with the live blocks of h, and the block of *)
(* the secret in front of them on success.                                   *)
(*                                                                           *)
(* The statement assumes that shared_secret is not NULL (the function        *)
(* reports S2N_ERR_NULL for it), that the KEM's secret is the live block     *)
(* (kssd,val kssz) of the allocator, with the contents kss, that the shared  *)
(* secret's length fits 32 bits, and that the structures read are apart from *)
(* what the function and its callees write (the connection's key exchange    *)
(* parameters and the group also from the owned regions, and the mode from   *)
(* the stack). The allocator and AWS-LC are as in                            *)
(* s2n_ecc_evp_compute_shared_secret_spec.ml. The function uses 128 bytes of *)
(* stack for its frame and, below it, the stack of its callees (at most sk + *)
(* 256 bytes, for s2n_ecc_evp_compute_shared_secret_from_params).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_ecdhe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_pq_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_hybrid_partial_ecc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_compute_shared_secret_from_params_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_or_wipe_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the client's KEM group parameters that no other spec names  *)
(* (offsets.ml has them, with names too long for a line): the blob of the    *)
(* KEM's shared secret (its data and its size) and the ECDHE parameters      *)
(* (the curve and the key).                                                  *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_pqss_ckss",
  layout("s2n_connection__kex_params__client_kem_group_params__kem_params" ^
         "__shared_secret__data");
  "s2n_pqss_ckss_sz",
  layout("s2n_connection__kex_params__client_kem_group_params__kem_params" ^
         "__shared_secret__size");
  "s2n_pqss_cecc",
  layout("s2n_connection__kex_params__client_kem_group_params__ecc_params" ^
         "__negotiated_curve");
  "s2n_pqss_cecc_pkey",
  layout("s2n_connection__kex_params__client_kem_group_params__ecc_params" ^
         "__evp_pkey")];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_compute_pq_shared_secret";
   "s2n_ecc_evp_compute_shared_secret_from_params"; "s2n_alloc";
   "s2n_stuffer_init"; "s2n_stuffer_write"; "s2n_free_or_wipe";
   "s2n_calculate_stacktrace"; "s2n_connection__mode";
   "s2n_connection__kex_params"; "s2n_connection__kex_params_size";
   "s2n_ecdhe_server_curve"; "s2n_ecdhe_server_pkey"; "s2n_kss_pq_skg";
   "s2n_kss_hpe_ecc"; "s2n_kss_hpe_pkey"; "s2n_kem_group__curve";
   "s2n_kem_group__kem"; "s2n_kem_group__send_kem_first";
   "s2n_kem_group_size"; "s2n_kem__shared_secret_key_length";
   "got_s2n_ecc_curve_none"; "data_s2n_ecc_curve_none"; "got_malloc";
   "got_free"; "got_memset"; "got_memmove"; "got_EVP_PKEY_get1_EC_KEY";
   "got_EC_KEY_check_fips"; "got_EC_KEY_check_key"; "got_EC_KEY_free";
   "got_EVP_PKEY_CTX_new"; "got_EVP_PKEY_derive_init";
   "got_EVP_PKEY_derive_set_peer"; "got_EVP_PKEY_derive";
   "got_EVP_PKEY_CTX_free"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized"; "data_s2n_fips_mode_enabled";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

let () = assert (layout "s2n_pqss_ckss" = 832 &&
                 layout "s2n_pqss_ckss_sz" = 840 &&
                 layout "s2n_pqss_cecc" = 856 &&
                 layout "s2n_pqss_cecc_pkey" = 864 &&
                 layout "s2n_kss_pq_skg" = 664 &&
                 layout "s2n_kss_hpe_ecc" = 752 &&
                 layout "s2n_kss_hpe_pkey" = 760 &&
                 layout "s2n_ecdhe_server_curve" = 600 &&
                 layout "s2n_ecdhe_server_pkey" = 608 &&
                 layout "s2n_connection__kex_params" = 592 &&
                 layout "s2n_connection__kex_params_size" = 440 &&
                 layout "s2n_kem_group__curve" = 16 &&
                 layout "s2n_kem_group__kem" = 24 &&
                 layout "s2n_kem_group__send_kem_first" = 32 &&
                 layout "s2n_kem__shared_secret_key_length" = 18);;

(* ------------------------------------------------------------------------- *)
(* The shared secret of a KEM group: the KEM's secret kss alone for a pure   *)
(* KEM group, and otherwise kss and the ECDHE secret ecc in the order of the *)
(* group's flag (kss first if it is set).                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_pqss_secret_gcc13_O2 = new_definition
 `s2n_pqss_secret_gcc13_O2 (pure:bool) (kemfirst:bool) (kss:byte list)
                           (ecc:byte list) =
    if pure then kss
    else if kemfirst then APPEND kss ecc else APPEND ecc kss`;;

let S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn shared_secret blob scurve spkey kssd kssz kss kg kem curve kfirst ksl
   mode spcurve spk cpcurve cpk spiana cpiana pcurve own qcurve peer piana
   qiana g k pp fips m h cont pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf gkf fcf
   kcf eff cxf dif spf dvf cff ka kl (kv:num->int64->kex_obj option)
   (ko:num->K) (dh:num->num->byte list->byte list) tlsb ea el ev.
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
     ~(shared_secret = word 0) /\
     pcurve = (if mode = word 1 then cpcurve else spcurve) /\
     own = (if mode = word 1 then cpk else spk) /\
     qcurve = (if mode = word 1 then spcurve else cpcurve) /\
     peer = (if mode = word 1 then spk else cpk) /\
     piana = (if mode = word 1 then cpiana else spiana) /\
     qiana = (if mode = word 1 then spiana else cpiana) /\
     (~(own = word 0) /\ ~(peer = word 0)
      ==> kv m own = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
          kv m peer = SOME(Kex_pkey(Evp_pkey_public g pp))) /\
     (~(curve = word(pc + data_s2n_ecc_curve_none))
      ==> LENGTH(dh g k pp) + val kssz < 2 EXP 32) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 384)),sk + 384]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 384)),sk + 384))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (shared_secret,24)) regions /\
     ALL (nonoverlapping (shared_secret,24))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 384)),sk + 384] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn (word s2n_connection__kex_params),
                               s2n_connection__kex_params_size)) regions /\
          ALL (nonoverlapping (word_add conn (word s2n_connection__kex_params),
                               s2n_connection__kex_params_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl; shared_secret,24;
            word_sub stackpointer (word(sk + 384)),sk + 384] /\
          nonoverlapping (word_add conn (word s2n_connection__mode),4)
           (word_sub stackpointer (word(sk + 384)),sk + 384) /\
          (~(kssd = word 0) ==> MEM (kssd,val kssz) (live h)) /\
          (~(kg = word 0)
           ==> ALL (nonoverlapping (kg,s2n_kem_group_size)) regions /\
               ALL (nonoverlapping (kg,s2n_kem_group_size))
                [tlsb,libs2n_tls_size; ka,kl; shared_secret,24;
                 word_sub stackpointer (word(sk + 384)),sk + 384] /\
               (~(kem = word 0)
                ==> ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     regions /\
                    ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     [tlsb,libs2n_tls_size; ka,kl; shared_secret,24;
                      word_sub stackpointer (word(sk + 384)),sk + 384])) /\
          (~(spcurve = word 0)
           ==> nonoverlapping (spcurve,2)
                (word_sub stackpointer (word(sk + 384)),sk + 384)) /\
          (~(cpcurve = word 0)
           ==> nonoverlapping (cpcurve,2)
                (word_sub stackpointer (word(sk + 384)),sk + 384)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_compute_pq_shared_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = shared_secret /\
               read (memory :> bytes(shared_secret,24)) s = blob /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_curve))) s = scurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_pkey))) s = spkey /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_pqss_ckss))) s = kssd /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_pqss_ckss_sz))) s = kssz /\
                    (~(kssd = word 0)
                     ==> read (memory :> bytelist(kssd,val kssz)) s = kss) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_skg))) s = kg /\
                    (~(kg = word 0)
                     ==> read (memory :> bytes64(word_add kg
                                (word s2n_kem_group__kem))) s = kem /\
                         read (memory :> bytes64(word_add kg
                                (word s2n_kem_group__curve))) s = curve /\
                         read (memory :> bytes8(word_add kg
                                (word s2n_kem_group__send_kem_first))) s =
                         kfirst /\
                         (~(kem = word 0)
                          ==> read (memory :> bytes16(word_add kem
                                     (word s2n_kem__shared_secret_key_length)))
                                   s = ksl)) /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_hpe_ecc))) s = spcurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_hpe_pkey))) s = spk /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_pqss_cecc))) s = cpcurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_pqss_cecc_pkey))) s = cpk /\
                    (~(spcurve = word 0)
                     ==> read (memory :> bytes16 spcurve) s = spiana) /\
                    (~(cpcurve = word 0)
                     ==> read (memory :> bytes16 cpcurve) s = cpiana)) /\
               read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s =
               word(pc + data_s2n_ecc_curve_none) /\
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
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  read (memory :> bytes(shared_secret,24)) s = blob
                else if ~(scurve = word 0) \/ ~(spkey = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  read (memory :> bytes(shared_secret,24)) s = blob
                else if kssd = word 0 \/ kg = word 0 \/ kem = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  read (memory :> bytes(shared_secret,24)) s = blob
                else
                  ?m' h'.
                    read (memory :> bytes(ka,kl)) s = m' /\
                    evp_kex_frame kv ko m (word 0) m' /\
                    heap_repr h' s /\
                    (if read X0 s = word 0 then
                       kssz = word_zx ksl /\
                       LENGTH(s2n_pqss_secret_gcc13_O2
                               (curve = word(pc + data_s2n_ecc_curve_none))
                               (bit 0 kfirst) kss (dh g k pp)) < 2 EXP 32 /\
                       (~(curve = word(pc + data_s2n_ecc_curve_none)) /\
                        g = 948
                        ==> ~ALL (\b:byte. b = word 0) (dh g k pp)) /\
                       ?p. read (memory :> bytes64 shared_secret) s = p /\
                           read (memory :> bytes32
                                  (word_add shared_secret (word 8))) s =
                           word(LENGTH(s2n_pqss_secret_gcc13_O2
                                (curve = word(pc + data_s2n_ecc_curve_none))
                                (bit 0 kfirst) kss (dh g k pp))) /\
                           read (memory :> bytes32
                                  (word_add shared_secret (word 12))) s =
                           word(LENGTH(s2n_pqss_secret_gcc13_O2
                                (curve = word(pc + data_s2n_ecc_curve_none))
                                (bit 0 kfirst) kss (dh g k pp))) /\
                           read (memory :> bytelist
                                  (p,LENGTH(s2n_pqss_secret_gcc13_O2
                                   (curve = word(pc + data_s2n_ecc_curve_none))
                                   (bit 0 kfirst) kss (dh g k pp)))) s =
                           s2n_pqss_secret_gcc13_O2
                            (curve = word(pc + data_s2n_ecc_curve_none))
                            (bit 0 kfirst) kss (dh g k pp) /\
                           (if LENGTH(s2n_pqss_secret_gcc13_O2
                                (curve = word(pc + data_s2n_ecc_curve_none))
                                (bit 0 kfirst) kss (dh g k pp)) = 0
                            then p = word 0 /\ live h' = live h
                            else bit 0 (read (memory :> bytes8
                                               (word_add shared_secret
                                                 (word 16))) s) /\
                                 live h' =
                                 CONS (p,LENGTH(s2n_pqss_secret_gcc13_O2
                                   (curve = word(pc + data_s2n_ecc_curve_none))
                                   (bit 0 kfirst) kss (dh g k pp)))
                                  (live h))
                     else
                       read X0 s = word 0xffffffff /\ live h' = live h /\
                       (read (memory :> bytes(shared_secret,24)) s = blob \/
                        read (memory :> bytes64 shared_secret) s = word 0 /\
                        read (memory :> bytes32
                               (word_add shared_secret (word 8))) s =
                        word 0 /\
                        read (memory :> bytes32
                               (word_add shared_secret (word 12))) s =
                        word 0 /\
                        read (memory :> bytes8
                               (word_add shared_secret (word 16))) s =
                        word 0))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(shared_secret,24);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 384)),
                                      sk + 384)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
