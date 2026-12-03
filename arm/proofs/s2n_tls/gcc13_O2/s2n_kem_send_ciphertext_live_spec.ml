(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kem_send_ciphertext(out, params) in the image (see                    *)
(* s2n_kem_send_ciphertext_spec.ml) for a public key of the KEM parameters   *)
(* that is a live block (pkdata,val pklen) of the allocator in state h,      *)
(* instead of apart from the owned regions of the allocator, with            *)
(* s2n_kem_encapsulate_live_spec.ml for the encapsulation. The rest of the   *)
(* statement is that of s2n_kem_send_ciphertext_spec.ml.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_send_ciphertext_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_encapsulate_live_spec.ml";;

let S2N_KEM_SEND_CIPHERTEXT_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!out params kem enc pkdata pksz bdata bsize wc hwm fl nid pklen sslen
   ctlen pkb m h cont p h1 pc returnaddress stackpointer regions align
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
       word_sub stackpointer (word(sk + 288)),sk + 288]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 288)),sk + 288))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(out = word 0)
      ==> val wc <= val bsize /\
          (val bsize < val wc + val ctlen ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (out,40)) regions /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 288)),sk + 288;
            bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize)) regions /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 288)),sk + 288]) /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,80)) regions /\
          ALL (nonoverlapping (params,80))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 288)),sk + 288; out,40;
            bdata,val bsize] /\
          (~(kem = word 0)
           ==> ~(sslen = word 0) /\ ~(ctlen = word 0) /\
               (~(enc = word 0)
                ==> enc = word(pc + s2n_evp_kem_encapsulate)) /\
               ALL (nonoverlapping (kem,48)) regions /\
               ALL (nonoverlapping (kem,48))
                [tlsb,libs2n_tls_size; ka,kl;
                 word_sub stackpointer (word(sk + 288)),sk + 288;
                 params,80; out,40; bdata,val bsize] /\
               MEM (pkdata,val pklen) (live h) /\
               ALL (nonoverlapping (pkdata,val pklen))
                [tlsb,libs2n_tls_size; ka,kl;
                 word_sub stackpointer (word(sk + 288)),sk + 288;
                 word_add params (word 56),24; out,40]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_send_ciphertext) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = out /\ read X1 s = params /\
               (~(out = word 0)
                ==> read (memory :> bytes64 out) s = bdata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    bsize /\
                    read (memory :> bytes32(word_add out (word 28))) s = wc /\
                    read (memory :> bytes32(word_add out (word 32))) s = hwm /\
                    read (memory :> bytes8(word_add out (word 36))) s = fl) /\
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
               (if out = word 0 \/ params = word 0 \/ kem = word 0 \/
                   pkdata = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s
                else if val bsize < val wc + val ctlen \/ bdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s
                else
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word(val wc + val ctlen) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + val ctlen)) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  word_or fl (word 4) /\
                  (if enc = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL /\
                     read (memory :> bytes(ka,kl)) s = m /\
                     heap_repr h s
                   else if ~(pksz = word_zx pklen) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_SAFETY /\
                     read (memory :> bytes(ka,kl)) s = m /\
                     heap_repr h s
                   else if p = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_ALLOC /\
                     read (memory :> bytes(ka,kl)) s = m /\
                     heap_repr h1 s /\ live h1 = live h
                   else
                     heap_repr h1 s /\ live h1 = CONS (p,val sslen) (live h) /\
                     read (memory :> bytes64(word_add params (word 56))) s =
                     p /\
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
                                    read (memory :> bytelist
                                           (word_add bdata (word(val wc)),
                                            val ctlen)) s =
                                    kct (val nid) pkb x /\
                                    read (memory :> bytelist(p,val sslen)) s =
                                    kss (val nid) pkb x
                           else read X0 s = word 0xffffffff /\
                                read (memory :> bytes32
                                       (word_add tlsb (word tls_s2n_errno)))
                                     s =
                                word S2N_ERR_PQ_CRYPTO))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add params (word 56),24);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val ctlen);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 288)),
                                      sk + 288)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_KEM_SEND_CIPHERTEXT_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_KEM_SEND_CIPHERTEXT_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
