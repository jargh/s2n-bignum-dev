(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kem_encapsulate(params, ciphertext) in the image (see                 *)
(* s2n_kem_encapsulate_spec.ml) for a public key that is a live block of the *)
(* allocator, as s2n_kem_recv_public_key leaves the public key of a client:  *)
(* the statement there has the pklen bytes of the key at pkdata apart from   *)
(* the owned regions of the allocator, which such a key is not; here         *)
(* (pkdata,val pklen) is one of the live blocks of h instead (whose contents *)
(* cont the live blocks keep, also across the allocation of the block of the *)
(* secret). The outcomes, the other hypotheses and the frame are those of    *)
(* s2n_kem_encapsulate_spec.ml.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_encapsulate_spec.ml";;

let S2N_KEM_ENCAPSULATE_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params ciphertext kem enc pkdata pksz ctdata ctsize nid pklen sslen ctlen
   pkb m h cont p h1 pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf nrf
   cxf enf cff pff ka kl (kv:num->int64->kex_obj option) (ko:num->K)
   (kct:num->byte list->num->byte list)
   (kss:num->byte list->num->byte list) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_pkey_kem_new_raw_public_key_contract nrf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_encapsulate_contract enf ea el ev sk ka kl kv ko kct kss /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     alloc h (val sslen) = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 224)),sk + 224]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 224)),sk + 224))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,80)) regions /\
          ALL (nonoverlapping (params,80))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 224)),sk + 224] /\
          (~(kem = word 0)
           ==> ~(sslen = word 0) /\
               (~(enc = word 0)
                ==> enc = word(pc + s2n_evp_kem_encapsulate)) /\
               ALL (nonoverlapping (kem,48)) regions /\
               ALL (nonoverlapping (kem,48))
                [tlsb,libs2n_tls_size; ka,kl;
                 word_sub stackpointer (word(sk + 224)),sk + 224;
                 params,80] /\
               (~(ciphertext = word 0)
                ==> ALL (nonoverlapping (ciphertext,16)) regions /\
                    ALL (nonoverlapping (ciphertext,16))
                     [tlsb,libs2n_tls_size; ka,kl;
                      word_sub stackpointer (word(sk + 224)),sk + 224;
                      params,80] /\
                    MEM (pkdata,val pklen) (live h) /\
                    ALL (nonoverlapping (pkdata,val pklen))
                     [tlsb,libs2n_tls_size; ka,kl;
                      word_sub stackpointer (word(sk + 224)),sk + 224;
                      word_add params (word 56),24] /\
                    ALL (nonoverlapping (ctdata,val ctlen)) regions /\
                    ALL (nonoverlapping (ctdata,val ctlen))
                     [word pc,libs2n_size;
                      word(pc + libs2n_data),libs2n_data_size; ea,el;
                      tlsb,libs2n_tls_size; ka,kl;
                      word_sub stackpointer (word(sk + 224)),sk + 224;
                      params,80; kem,48; ciphertext,16])))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_encapsulate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\ read X1 s = ciphertext /\
               (~(params = word 0)
                ==> read (memory :> bytes64 params) s = kem /\
                    read (memory :> bytes64(word_add params (word 8))) s =
                    pkdata /\
                    read (memory :> bytes32(word_add params (word 16))) s =
                    pksz /\
                    (~(kem = word 0)
                     ==> read (memory :> bytes64(word_add kem
                                (word s2n_kem__encapsulate))) s = enc /\
                         read (memory :> bytes32(word_add kem
                                (word s2n_kem__kem_nid))) s = nid /\
                         read (memory :> bytes16(word_add kem
                                (word s2n_kem__public_key_length))) s =
                         pklen /\
                         read (memory :> bytes16(word_add kem
                                (word s2n_kem__shared_secret_key_length))) s =
                         sslen /\
                         read (memory :> bytes16(word_add kem
                                (word s2n_kem__ciphertext_length))) s =
                         ctlen /\
                         read (memory :> bytelist(pkdata,val pklen)) s =
                         pkb)) /\
               (~(ciphertext = word 0)
                ==> read (memory :> bytes64 ciphertext) s = ctdata /\
                    read (memory :> bytes32(word_add ciphertext (word 8))) s =
                    ctsize) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_kem_new_raw_public_key))) s =
               nrf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cxf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_encapsulate))) s = enf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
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
               (if params = word 0 \/ kem = word 0 \/ enc = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s
                else if ~(pksz = word_zx pklen) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s
                else if pkdata = word 0 \/ ciphertext = word 0 \/
                        ctdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s
                else if ~(ctsize = word_zx ctlen) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h1 s /\ live h1 = live h
                else
                  heap_repr h1 s /\ live h1 = CONS (p,val sslen) (live h) /\
                  read (memory :> bytes64(word_add params (word 56))) s = p /\
                  read (memory :> bytes32(word_add params (word 64))) s =
                  word_zx sslen /\
                  read (memory :> bytes32(word_add params (word 68))) s =
                  word_zx sslen /\
                  bit 0 (read (memory :> bytes8
                                (word_add params (word 72))) s) /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m (word 0) m' /\
                       (if read X0 s = word 0
                        then ?x. LENGTH(kct (val nid) pkb x) = val ctlen /\
                                 LENGTH(kss (val nid) pkb x) = val sslen /\
                                 read (memory :> bytelist(ctdata,val ctlen))
                                      s =
                                 kct (val nid) pkb x /\
                                 read (memory :> bytelist(p,val sslen)) s =
                                 kss (val nid) pkb x
                        else read X0 s = word 0xffffffff /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_PQ_CRYPTO)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add params (word 56),24);
                      memory :> bytes(ctdata,val ctlen);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 224)),
                                      sk + 224)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_KEM_ENCAPSULATE_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEM_ENCAPSULATE_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
