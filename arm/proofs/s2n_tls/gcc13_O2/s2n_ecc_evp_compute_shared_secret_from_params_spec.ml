(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_evp_compute_shared_secret_from_params(priv, pub, shared_key) in   *)
(* the image: the shared secret of the struct s2n_ecc_evp_params at priv     *)
(* (the curve pcurve at 0 and the key own at 8, a key pair (g,k)) with that  *)
(* at pub (the curve qcurve and the key peer, a public key pp of g), into    *)
(* the struct s2n_blob at shared_key, whose 24 bytes are blob at the start.  *)
(* If one of the curves or keys is NULL the error S2N_ERR_NULL is reported;  *)
(* if the IANA values of the two curves (the 16-bit field iana_id at offset  *)
(* 0 of the struct s2n_ecc_named_curve, piana and qiana) differ, the error   *)
(* S2N_ERR_ECDHE_UNSUPPORTED_CURVE is reported; the result is then -1 and    *)
(* nothing else changes. Otherwise the result is that of                     *)
(* s2n_ecc_evp_compute_shared_secret(own, peer, qiana, shared_key) (a tail   *)
(* of the code; see s2n_ecc_evp_compute_shared_secret_spec.ml for its        *)
(* outcomes, with the allocator and AWS-LC as there: on failure the blob     *)
(* keeps its bytes blob or its fields are 0, and on success the secret of    *)
(* X25519 is not all zero). The function uses 16 bytes of stack for its      *)
(* frame and, below it, the stack of the callee (sk + 240 bytes).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_compute_shared_secret_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecc_evp_compute_shared_secret_from_params";
   "s2n_ecc_evp_compute_shared_secret"; "S2N_ERR_NULL";
   "S2N_ERR_ECDHE_UNSUPPORTED_CURVE"];;

let S2N_ECC_EVP_COMPUTE_SHARED_SECRET_FROM_PARAMS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!priv pub shared_key blob pcurve own qcurve peer piana qiana g k pp fips
   m h cont pc returnaddress stackpointer regions align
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
     ~(priv = word 0) /\ ~(pub = word 0) /\ ~(shared_key = word 0) /\
     (~(own = word 0) /\ ~(peer = word 0)
      ==> kv m own = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
          kv m peer = SOME(Kex_pkey(Evp_pkey_public g pp))) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 256)),sk + 256]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 256)),sk + 256))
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
       word_sub stackpointer (word(sk + 256)),sk + 256] /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
      [priv,16; pub,16] /\
     (~(pcurve = word 0)
      ==> nonoverlapping (pcurve,2) (word_sub stackpointer (word 16),16)) /\
     (~(qcurve = word 0)
      ==> nonoverlapping (qcurve,2) (word_sub stackpointer (word 16),16))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_ecc_evp_compute_shared_secret_from_params) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = priv /\ read X1 s = pub /\ read X2 s = shared_key /\
               read (memory :> bytes(shared_key,24)) s = blob /\
               read (memory :> bytes64 priv) s = pcurve /\
               read (memory :> bytes64(word_add priv (word 8))) s = own /\
               read (memory :> bytes64 pub) s = qcurve /\
               read (memory :> bytes64(word_add pub (word 8))) s = peer /\
               (~(pcurve = word 0)
                ==> read (memory :> bytes16 pcurve) s = piana) /\
               (~(qcurve = word 0)
                ==> read (memory :> bytes16 qcurve) s = qiana) /\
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
               (if pcurve = word 0 \/ own = word 0 \/ qcurve = word 0 \/
                   peer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s /\
                  read (memory :> bytes(shared_key,24)) s = blob
                else if ~(qiana = piana) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ECDHE_UNSUPPORTED_CURVE /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s /\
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
                      memory :> bytes(word_sub stackpointer (word(sk + 256)),
                                      sk + 256)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_ECC_EVP_COMPUTE_SHARED_SECRET_FROM_PARAMS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_EVP_COMPUTE_SHARED_SECRET_FROM_PARAMS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
