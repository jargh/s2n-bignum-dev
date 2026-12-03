(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extract_early_secret(psk) in the image: the Early Secret of the TLS   *)
(* 1.3 key schedule (RFC 8446, 7.1) of an external pre-shared key,           *)
(* HKDF-Extract(0, PSK), into the early secret of the struct s2n_psk at psk. *)
(* For the HMAC algorithm alg of the key (at s2n_psk__hmac_alg) and the      *)
(* length hl of its digests (from s2n_hmac_digest_size), it resizes the blob *)
(* of the early secret (at s2n_psk__early_secret: data edata, size esize,    *)
(* allocated eall, the byte eg of its growable flag) to hl bytes with        *)
(* s2n_realloc (-1 if that fails), and calls s2n_extract_secret(alg, zeros,  *)
(* secret, early secret) with a blob in its frame of the hl zero bytes that  *)
(* the library keeps at data_zero_value_bytes and the blob of the key's      *)
(* secret (at s2n_psk__secret: kdata, ksize, the bytes kb); the result is 0  *)
(* if that returns 0 and -1 otherwise (for a NULL psk the error is           *)
(* S2N_ERR_NULL, which the statement excludes).                              *)
(*                                                                           *)
(* So, with the statements of s2n_realloc_spec.ml and                        *)
(* s2n_extract_secret_spec.ml: if the block was too small and the allocation *)
(* of a new one (alloc h hl = (p,h1), p NULL) fails, the error is            *)
(* S2N_ERR_ALLOC and the blob is unchanged; otherwise the blob's data is     *)
(* edata (if hl <= eall, in place) or the new block p, and on success its    *)
(* size is hl and its hl bytes are tls_hkdf_extract (s2n_hmac_hash_gcc13_O2  *)
(* H alg) (s2n_hmac_block_gcc13_O2 alg) (REPLICATE hl (word 0)) kb,          *)
(* HKDF-Extract(0, PSK) with the salt of hl zero bytes. The allocator ends   *)
(* in the state of s2n_exes_heap_gcc13_O2 below (h in place; h1 or free      *)
(* h1 edata with the new block in front of the other live blocks), whose     *)
(* other live blocks keep their contents. Every relation of a context of     *)
(* AWS-LC that held before still holds.                                      *)
(*                                                                           *)
(* The statement is for the PRFs of TLS 1.3, alg 4 or 5, and assumes that    *)
(* psk is not NULL, that the blob of the early secret is growable or empty   *)
(* and owns its block (as s2n_realloc_spec.ml requires), that the 48 bytes   *)
(* at data_zero_value_bytes are 0, the assumptions of the callees, and that  *)
(* the key, its secret and the stack are apart from the library, the         *)
(* thread-local block, AWS-LC's region and the owned regions. The function   *)
(* uses 80 bytes of stack for its frame, and its callees 848 + sk below it.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_early_secret_for_schedule_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extract_early_secret"; "s2n_hmac_digest_size_fn"; "s2n_realloc";
   "s2n_extract_secret"; "data_zero_value_bytes"; "s2n_psk_size";
   "s2n_psk__secret"; "s2n_psk__hmac_alg"; "s2n_psk__early_secret";
   "S2N_ERR_ALLOC"];;

(* ------------------------------------------------------------------------- *)
(* The state of the allocator after the resize of the early secret to n      *)
(* bytes: h in place, otherwise (the allocation alloc h n = (p,h1)           *)
(* succeeded) h1, or free h1 edata if the blob had a block.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_exes_heap_gcc13_O2 = new_definition
 `s2n_exes_heap_gcc13_O2 (free:H->int64->H) h h1 (edata:int64) (eall:int32) n =
    if n <= val eall then h
    else if edata = word 0 then h1 else free h1 edata`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTRACT_EARLY_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!psk alg kdata ksize kb edata esize eall eg h cont p h1 fips mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga nwf
   fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     (val alg = 4 \/ val alg = 5) /\
     HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
     ~bit 0 fips /\ ~(psk = word 0) /\
     alloc h (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) = (p,h1) /\
     (bit 0 eg \/ edata = word 0 /\ esize = word 0 /\ eall = word 0) /\
     (bit 0 eg
      ==> (edata = word 0 ==> esize = word 0 /\ eall = word 0) /\
          (~(edata = word 0)
           ==> MEM (edata,val eall) (live h) /\
               ~(eall = word 0) /\ val esize <= val eall)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 928)),sk + 928;
       psk,s2n_psk_size; kdata,val ksize]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 928)),sk + 928))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          psk,s2n_psk_size; kdata,val ksize] /\
     ALL (nonoverlapping (psk,s2n_psk_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (kdata,val ksize))
         [tlsb,libs2n_tls_size; ka,kl; psk,s2n_psk_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extract_early_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = psk /\
               read (memory :> bytes32(word_add psk
                      (word s2n_psk__hmac_alg))) s = alg /\
               read (memory :> bytes64(word_add psk
                      (word s2n_psk__secret))) s = kdata /\
               read (memory :> bytes32(word_add psk
                      (word(s2n_psk__secret + 8)))) s = ksize /\
               read (memory :> bytelist(kdata,val ksize)) s = kb /\
               read (memory :> bytes64(word_add psk
                      (word s2n_psk__early_secret))) s = edata /\
               read (memory :> bytes32(word_add psk
                      (word(s2n_psk__early_secret + 8)))) s = esize /\
               read (memory :> bytes32(word_add psk
                      (word(s2n_psk__early_secret + 12)))) s = eall /\
               read (memory :> bytes8(word_add psk
                      (word(s2n_psk__early_secret + 16)))) s = eg /\
               read (memory :> bytes(word(pc + data_zero_value_bytes),48)) s =
               0 /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,m). ~(q = edata)) (live h)))
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m (word 0) m') /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,m). ~(q = edata)) (live h)) /\
               (if val eall < EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 /\
                   p = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64(word_add psk
                         (word s2n_psk__early_secret))) s = edata /\
                  read (memory :> bytes32(word_add psk
                         (word(s2n_psk__early_secret + 8)))) s = esize
                else
                  heap_repr (s2n_exes_heap_gcc13_O2 free h h1 edata eall
                               (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                            s /\
                  live (s2n_exes_heap_gcc13_O2 free h h1 edata eall
                          (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) =
                  (if EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= val eall
                   then live h
                   else CONS (p,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                             (FILTER (\(q,m). ~(q = edata)) (live h))) /\
                  read (memory :> bytes64(word_add psk
                         (word s2n_psk__early_secret))) s =
                  (if EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= val eall
                   then edata else p) /\
                  (read X0 s = word 0 /\
                   read (memory :> bytes32(word_add psk
                          (word(s2n_psk__early_secret + 8)))) s =
                   word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                   read (memory :> bytelist
                          ((if EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <=
                               val eall
                            then edata else p),
                           EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                   tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                     (s2n_hmac_block_gcc13_O2 (val alg))
                     (REPLICATE (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                        (word 0)) kb \/
                   read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 928)),
                                      sk + 928);
                      memory :> bytes(word_add psk
                                 (word s2n_psk__early_secret),24);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTRACT_EARLY_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTRACT_EARLY_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
