(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_crypto_parameters_free(pp) in the image, for the pointer p at pp to a *)
(* struct s2n_crypto_parameters (952 bytes; see                              *)
(* s2n_crypto_parameters_wipe_spec.ml: the session keys at 8 and 24, with    *)
(* the cipher contexts cc1, cc2 and the AEAD contexts ac1, ac2, and the HMAC *)
(* states at 40 and 472): for a NULL pp or a NULL p the result is 0 and      *)
(* nothing changes. Otherwise the two HMAC states are freed with             *)
(* s2n_hmac_free (see s2n_hmac_free_spec.ml: their eight AWS-LC digest       *)
(* contexts are freed and the pointers to them become NULL), the two session *)
(* keys with s2n_session_key_free (see s2n_session_key_free_spec.ml: their   *)
(* contexts are freed and become NULL), and the struct itself with           *)
(* s2n_free_object(pp, 952) (see s2n_free_object_spec.ml: its 952 bytes are  *)
(* zeroed, its block is freed and p at pp becomes NULL); the result is 0     *)
(* (-1 as soon as a callee fails, which the statement excludes).             *)
(*                                                                           *)
(* The statement covers the structs that s2n_crypto_parameters_new makes: p  *)
(* is the live block (p,952) of the allocator, the hash states of the two    *)
(* HMAC states have the implementation s2n_evp_hash and eight different      *)
(* contexts of AWS-LC (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), each *)
(* context of a key is NULL or a context of AWS-LC, and the keys do not      *)
(* share contexts; s2n-tls is initialized (the byte at data_initialized is   *)
(* 1). On success the allocator ends in the state h' (the block freed), the  *)
(* live blocks of h' keep their contents cont, pp becomes NULL, and among    *)
(* the objects of AWS-LC the four contexts of the keys are gone (in the AEAD *)
(* decoders of crypto_aead_contracts.ml), the relations of the digest        *)
(* contexts other than the eight are kept, and the other AEAD and cipher     *)
(* objects are unchanged. The digest decoders (mdr, ko) and the AEAD         *)
(* decoders (aeadv, blkv, cipv, ko') are tied together as in                 *)
(* s2n_tls13_key_schedule_set_key_spec.ml. The pointer at pp, the            *)
(* thread-local block, the stack and AWS-LC's region (ka,kl) are apart from  *)
(* the owned regions. The function uses 32 bytes of stack for its frame and, *)
(* below it, the stack of s2n_hmac_free (sk + 96 bytes), of                  *)
(* s2n_session_key_free (sk + 32) or of s2n_free_object (sk + 112), which    *)
(* must not contain the address 0; the frame is conditional on pp or p being *)
(* NULL.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_object_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_crypto_parameters_free"; "s2n_hmac_free"; "s2n_session_key_free";
   "s2n_free_object"; "s2n_crypto_parameters_size";
   "s2n_crypto_parameters__client_key"; "s2n_crypto_parameters__server_key";
   "s2n_crypto_parameters__client_record_mac";
   "s2n_crypto_parameters__server_record_mac"; "got_EVP_MD_CTX_free";
   "got_EVP_CIPHER_CTX_free"; "got_EVP_AEAD_CTX_free"; "got_free";
   "got_memset"; "data_s2n_evp_hash"; "s2n_hash__free";
   "s2n_evp_hash_free"; "data_s2n_mem_free_cb"; "data_initialized";
   "libs2n_data"; "libs2n_data_size"];;

let () = assert
 (map layout ["s2n_crypto_parameters_size";
              "s2n_crypto_parameters__client_key";
              "s2n_crypto_parameters__server_key";
              "s2n_crypto_parameters__client_record_mac";
              "s2n_crypto_parameters__server_record_mac"] =
  [952; 8; 24; 40; 472]);;

let S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pp p cc1 ac1 cc2 ac2 ictx1 ikctx1 octx1 okctx1 ictx2 ikctx2 octx2 okctx2
   m h cont h' pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free ff sk tga msf fcf cff aff ka
   kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko':num->L) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ko' /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ko' /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     h' = (if ~(pp = word 0) /\ ~(p = word 0) then free h p else h) /\
     (~(pp = word 0) /\ ~(p = word 0)
      ==> MEM (p,952) (live h) /\
          PAIRWISE (\x y. ~(x = y))
           [ictx1; ikctx1; octx1; okctx1; ictx2; ikctx2; octx2; okctx2] /\
          (~(cc1 = word 0) ==> ~(cipv m cc1 = NONE) /\ ~(cc1 = cc2)) /\
          (~(ac1 = word 0)
           ==> ~(aeadv m ac1 = NONE) /\ ~(blkv m ac1 = NONE) /\
               ~(ac1 = ac2)) /\
          (~(cc2 = word 0) ==> ~(cipv m cc2 = NONE)) /\
          (~(ac2 = word 0)
           ==> ~(aeadv m ac2 = NONE) /\ ~(blkv m ac2 = NONE))) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(pp = word 0)
      ==> ALL (nonoverlapping (pp,8)) regions /\
          ALL (nonoverlapping (pp,8))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 144)),sk + 144;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_crypto_parameters_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pp /\
               (~(pp = word 0) ==> read (memory :> bytes64 pp) s = p) /\
               (~(pp = word 0) /\ ~(p = word 0)
                ==> read (memory :> bytes64(word_add p (word 8))) s = cc1 /\
                    read (memory :> bytes64(word_add p (word 16))) s = ac1 /\
                    read (memory :> bytes64(word_add p (word 24))) s = cc2 /\
                    read (memory :> bytes64(word_add p (word 32))) s = ac2 /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p (word 40))
                      ictx1 ikctx1 octx1 okctx1 s /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p (word 472))
                      ictx2 ikctx2 octx2 okctx2 s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h'))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h') /\
               read X0 s = word 0 /\
               (if pp = word 0 \/ p = word 0 then
                  read (memory :> bytes(ka,kl)) s = m
                else
                  read (memory :> bytes64 pp) s = word 0 /\
                  live h' = FILTER (\(q,n). ~(q = p)) (live h) /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (!q a bs.
                          ~MEM q [ictx1; ikctx1; octx1; okctx1;
                                  ictx2; ikctx2; octx2; okctx2] /\
                          mdr m q a bs
                          ==> mdr m' q a bs) /\
                       (!x. ~(x = ac1) /\ ~(x = ac2)
                            ==> aeadv m' x = aeadv m x /\
                                blkv m' x = blkv m x) /\
                       (!x. ~(x = cc1) /\ ~(x = cc2)
                            ==> cipv m' x = cipv m x) /\
                       (~(cc1 = word 0) ==> cipv m' cc1 = NONE) /\
                       (~(cc2 = word 0) ==> cipv m' cc2 = NONE) /\
                       (~(ac1 = word 0)
                        ==> aeadv m' ac1 = NONE /\ blkv m' ac1 = NONE) /\
                       (~(ac2 = word 0)
                        ==> aeadv m' ac2 = NONE /\ blkv m' ac2 = NONE)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if pp = word 0 \/ p = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(pp,8);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(ka,kl);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 144)),sk + 144)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
