(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_evp_compute_shared_secret(own, peer, iana, shared_key) in the     *)
(* image: the (EC)DHE shared secret of the key pair (g,k) at own with the    *)
(* peer's public key pp at peer, for the group with the 16-bit IANA          *)
(* NamedGroup value iana, into the struct s2n_blob at shared_key (data,      *)
(* size, allocated and flags as in s2n_alloc_spec.ml), whose 24 bytes are    *)
(* blob at the start. In TLS 1.3 this is the (EC)DHE input of the key        *)
(* schedule (RFC 8446, 7.4.1 and 7.4.2): with the abstract key agreement of  *)
(* crypto_kex_contracts.ml, the secret is dh g k pp.                         *)
(*                                                                           *)
(* If peer or own is NULL the error S2N_ERR_NULL is reported and nothing     *)
(* else changes. Otherwise, unless iana is 29 or 30 (X25519 or X448), the    *)
(* peer's EC key is checked with AWS-LC's EVP_PKEY_get1_EC_KEY and           *)
(* EC_KEY_check_key (or EC_KEY_check_fips in FIPS mode, the byte fips at     *)
(* data_s2n_fips_mode_enabled, through s2n_is_in_fips_mode), and released    *)
(* (EC_KEY_free); then a context for own (EVP_PKEY_CTX_new), initialized for *)
(* derivation with the peer (EVP_PKEY_derive_init and                        *)
(* EVP_PKEY_derive_set_peer), gives the length of the secret                 *)
(* (EVP_PKEY_derive with no output), the blob gets that many bytes with      *)
(* s2n_alloc, and the secret is written into them (EVP_PKEY_derive again);   *)
(* if that fails, the blob is freed with s2n_free. The context is freed on   *)
(* every path where it was made. An AWS-LC failure is reported               *)
(* (S2N_ERR_ECDHE_UNSUPPORTED_CURVE, S2N_ERR_ECDHE_INVALID_PUBLIC_KEY,       *)
(* ..._FIPS or S2N_ERR_ECDHE_SHARED_SECRET), and a failure of s2n_alloc      *)
(* leaves its own error; the result is then -1 (the statement does not say   *)
(* which error is reported), and the blob either keeps its 24 bytes blob (a  *)
(* failure before s2n_alloc) or has its data pointer, size, allocated size   *)
(* and flags byte 0 (a failure of s2n_alloc, or of the second derivation,    *)
(* after which s2n_free zeroes it), so that a caller can release it with     *)
(* s2n_free_or_wipe. Otherwise the result is 0: the length of the secret     *)
(* fits 32 bits, the blob's size and allocated size are that length and its  *)
(* data are the secret, in a new block of the allocator (with the growable   *)
(* flag) unless the length is 0 (data NULL), and for X25519 (the group g =   *)
(* 948) the secret is not all zero (RFC 8446, 7.4.2: the function does no    *)
(* such check itself, AWS-LC's derivation does it; see the contract of       *)
(* EVP_PKEY_derive). No object of AWS-LC changes (evp_kex_frame at NULL).    *)
(*                                                                           *)
(* The allocator is as in s2n_alloc_spec.ml: the live blocks of h keep their *)
(* contents cont, and the final state h' of the allocator has the live       *)
(* blocks of h, and in front of them the block of the secret if the result   *)
(* is 0 and the length is not 0. AWS-LC's region (ka,kl), like the stack,    *)
(* the blob and the thread-local block, is apart from the owned regions; the *)
(* AWS-LC functions and the allocator use at most sk bytes of stack. The     *)
(* function uses 64 bytes of stack for its frame and, below it, the stack of *)
(* s2n_alloc (sk + 176 bytes), s2n_free (sk + 80) or AWS-LC (sk).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_in_fips_mode_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecc_evp_compute_shared_secret"; "s2n_alloc"; "s2n_free";
   "s2n_is_in_fips_mode"; "got_EVP_PKEY_get1_EC_KEY"; "got_EC_KEY_check_fips";
   "got_EC_KEY_check_key"; "got_EC_KEY_free"; "got_EVP_PKEY_CTX_new";
   "got_EVP_PKEY_derive_init"; "got_EVP_PKEY_derive_set_peer";
   "got_EVP_PKEY_derive"; "got_EVP_PKEY_CTX_free"; "got_malloc"; "got_free";
   "got_memset"; "got_memmove"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized"; "data_s2n_fips_mode_enabled";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"];;

let S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!own peer iana shared_key blob g k pp fips m h cont pc returnaddress
   stackpointer regions align (heap_repr:H->armstate->bool) live alloc free
   fm ff sk tga msf mmf gkf fcf kcf eff cxf dif spf dvf cff ka kl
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
     (~(own = word 0) /\ ~(peer = word 0)
      ==> kv m own = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
          kv m peer = SOME(Kex_pkey(Evp_pkey_public g pp))) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 240)),sk + 240]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 240)),sk + 240))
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
       word_sub stackpointer (word(sk + 240)),sk + 240]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_compute_shared_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = own /\ read X1 s = peer /\
               read (W2 :> bottom_16) s = iana /\ read X3 s = shared_key /\
               read (memory :> bytes(shared_key,24)) s = blob /\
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
               (if peer = word 0 \/ own = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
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
                      memory :> bytes(word_sub stackpointer (word(sk + 240)),
                                      sk + 240)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
