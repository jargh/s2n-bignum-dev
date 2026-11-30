(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kem_encapsulate(params, ciphertext) in the image: the encapsulation   *)
(* for the public key of the struct s2n_kem_params at params (80 bytes: the  *)
(* KEM kem at 0, the blob of the public key at 8, with its data pkdata at 8  *)
(* and its 32-bit size pksz at 16, and the blob of the shared secret at 56), *)
(* with the ciphertext written to the struct s2n_blob at ciphertext (its     *)
(* data ctdata at 0 and its 32-bit size ctsize at 8) and the shared secret   *)
(* in a new block of the allocator. In TLS 1.3 with a KEM group this is the  *)
(* server's encapsulation for the client's key share (RFC 8446, 4.2.8; the   *)
(* KEM's ciphertext is the server's key_exchange).                           *)
(*                                                                           *)
(* The struct s2n_kem at kem (as in s2n_evp_kem_encapsulate_spec.ml: the NID *)
(* nid at 8 and the 16-bit lengths pklen, sslen and ctlen at 14, 18 and 20)  *)
(* has its encapsulation function enc at 32. The error S2N_ERR_NULL is       *)
(* reported if params, kem or enc is NULL, S2N_ERR_SAFETY if pksz is not     *)
(* pklen, S2N_ERR_NULL if pkdata, ciphertext or ctdata is NULL, and          *)
(* S2N_ERR_SAFETY if ctsize is not ctlen; nothing else changes then.         *)
(* Otherwise the blob of the shared secret gets sslen bytes with s2n_alloc   *)
(* (as in s2n_alloc_spec.ml, with alloc h (val sslen) = (p,h1)): if that     *)
(* fails (p is NULL) its error is left and the result is -1. Otherwise enc   *)
(* is called through the pointer, with kem, ctdata, the new block p and      *)
(* pkdata: for both KEMs of the library (s2n_mlkem_768 and s2n_mlkem_1024)   *)
(* enc is s2n_evp_kem_encapsulate (the RELATIVE relocations of their slots   *)
(* at 32), which the statement assumes for a nonzero enc, with the theorem   *)
(* of s2n_evp_kem_encapsulate_spec.ml. If it fails the error                 *)
(* S2N_ERR_PQ_CRYPTO is reported and the result is -1; otherwise the result  *)
(* is 0 and, for some randomness x, the ctlen bytes at ctdata are the        *)
(* ciphertext kct (val nid) pkb x and the sslen bytes of the new block the   *)
(* secret kss (val nid) pkb x, with pkb the public key (the pklen bytes at   *)
(* pkdata). In both cases the blob of the secret is the growable blob of the *)
(* new block, of size sslen, and the allocator is in state h1 with that      *)
(* block in front of the live blocks of h; no object of AWS-LC changes.      *)
(*                                                                           *)
(* The statement assumes that sslen is not 0 (it is 32 for ML-KEM), and,     *)
(* like s2n_tls13_write_cert_verify_signature_spec.ml for its stuffer, that  *)
(* the structs, the public key and the ciphertext buffer are apart from the  *)
(* owned regions of the allocator (as well as from AWS-LC's region, the      *)
(* thread-local block and the stack), and the buffer apart from the structs. *)
(* The live blocks of h keep their contents cont. The function uses 48       *)
(* bytes of stack for its frame and, below it, the stack of s2n_alloc        *)
(* (sk + 176 bytes) or of s2n_evp_kem_encapsulate (sk + 80).                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kem_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_kem_encapsulate_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the struct s2n_kem_params, which offsets.ml has only inside *)
(* the struct s2n_connection (the differences of those offsets).             *)
(* ------------------------------------------------------------------------- *)

let s2n_kem_params_field f =
  layout("s2n_connection__kex_params__server_kem_group_params__kem_params" ^
         f) -
  layout "s2n_connection__kex_params__server_kem_group_params__kem_params";;

install_layout
 ["s2n_kem_params_size",
  layout("s2n_connection__kex_params__server_kem_group_params__kem_params" ^
         "_size");
  "s2n_kem_params__kem",s2n_kem_params_field "__kem";
  "s2n_kem_params__public_key",s2n_kem_params_field "__public_key";
  "s2n_kem_params__shared_secret",s2n_kem_params_field "__shared_secret"];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_kem_encapsulate"; "s2n_alloc"; "s2n_evp_kem_encapsulate";
   "s2n_kem__encapsulate"; "got_malloc"; "got_free"; "got_memset";
   "got_memmove"; "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb";
   "data_initialized"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY"; "S2N_ERR_ALLOC";
   "S2N_ERR_PQ_CRYPTO"];;

let () = assert (layout "s2n_kem_params_size" = 80 &&
                 layout "s2n_kem_params__kem" = 0 &&
                 layout "s2n_kem_params__public_key" = 8 &&
                 layout "s2n_kem_params__shared_secret" = 56 &&
                 layout "s2n_kem__encapsulate" = 32);;

let S2N_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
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
                    ALL (nonoverlapping (pkdata,val pklen)) regions /\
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

let S2N_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
