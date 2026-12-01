(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_prf_free(conn) in the image, for a connection conn whose PRF working  *)
(* space ps is at s2n_connection__prf_space (offset 1608; see                *)
(* s2n_prf_new_spec.ml): for a NULL conn the error S2N_ERR_NULL is reported  *)
(* and the result is -1; for a NULL ps the result is 0 and nothing changes.  *)
(* Otherwise the HMAC state p_hash at ps (offset 0) is freed with            *)
(* s2n_hmac_free (see s2n_hmac_free_spec.ml: its four AWS-LC digest          *)
(* contexts are freed) and then the working space itself with                *)
(* s2n_free_object(&conn->prf_space, 560) (see s2n_free_object_spec.ml: its  *)
(* 560 bytes are zeroed, its block is freed and the pointer becomes NULL);   *)
(* the result is 0 (-1 if a callee fails, which the statement excludes).     *)
(*                                                                           *)
(* The statement covers the working spaces that s2n_prf_new makes: ps is    *)
(* the live block (ps,560) of the allocator and its hash states have the     *)
(* implementation s2n_evp_hash and four AWS-LC contexts                      *)
(* (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), and s2n-tls is          *)
(* initialized (the byte at data_initialized is 1). The allocator ends in    *)
(* the state h' (the block freed, if there is one), and the live blocks of   *)
(* h' keep their contents cont; only the four contexts of AWS-LC's objects   *)
(* changed (s2n_hmac_frame). The connection's pointer field, the             *)
(* thread-local block, the stack and AWS-LC's region (ka,kl) are apart from  *)
(* the owned regions (the last a modelling assumption). The function uses 32 *)
(* bytes of stack for its frame and, below it, the stack of s2n_hmac_free    *)
(* (sk + 96 bytes) or of s2n_free_object (sk + 112 bytes), which must not    *)
(* contain the address 0.                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_object_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_prf_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_prf_free"; "s2n_hmac_free"; "s2n_free_object";
   "s2n_connection__prf_space"; "s2n_prf_working_space_size";
   "got_EVP_MD_CTX_free"; "got_free"; "got_memset"; "data_s2n_evp_hash";
   "data_s2n_mem_free_cb"; "data_initialized"; "libs2n_data";
   "libs2n_data_size"; "S2N_ERR_NULL"];;

let S2N_PRF_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ps ictx ikctx octx okctx m h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf
   fcf ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el
   ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     h' = (if ~(conn = word 0) /\ ~(ps = word 0) then free h ps else h) /\
     (~(conn = word 0) /\ ~(ps = word 0)
      ==> MEM (ps,s2n_prf_working_space_size) (live h)) /\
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
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn
                                (word s2n_connection__prf_space),8))
              regions /\
          ALL (nonoverlapping (word_add conn
                                (word s2n_connection__prf_space),8))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 144)),sk + 144;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_prf_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__prf_space))) s = ps) /\
               (~(conn = word 0) /\ ~(ps = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m ps ictx ikctx octx okctx
                      s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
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
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ps = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__prf_space))) s = word 0 /\
                  live h' = FILTER (\(q,n). ~(q = ps)) (live h) /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else if ps = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(word_add conn
                                             (word s2n_connection__prf_space),
                                            8);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(ka,kl);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 144)),sk + 144)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PRF_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PRF_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
