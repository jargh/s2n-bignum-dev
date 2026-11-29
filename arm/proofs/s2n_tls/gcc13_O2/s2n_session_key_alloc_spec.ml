(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_session_key_alloc(key) in the image, for the struct s2n_session_key   *)
(* at key (16 bytes: the cipher context, a pointer at                        *)
(* s2n_session_key__evp_cipher_ctx, offset 0, and the AEAD context, a        *)
(* pointer at s2n_session_key__evp_aead_ctx, offset 8), with cc and ac the   *)
(* two pointers at the start:                                                *)
(*                                                                           *)
(*  - if cc is not NULL the error S2N_ERR_SAFETY is reported and the result  *)
(*    is -1;                                                                 *)
(*  - otherwise EVP_CIPHER_CTX_new is called through the PLT and its result  *)
(*    c is stored at offset 0; if c is NULL the error S2N_ERR_NULL is        *)
(*    reported and the result is -1;                                         *)
(*  - if ac is not NULL the error S2N_ERR_SAFETY is reported and the result  *)
(*    is -1 (c stays in the key);                                            *)
(*  - otherwise OPENSSL_malloc(584) (the size of EVP_AEAD_CTX) is called and *)
(*    its result p is stored at offset 8; if p is NULL, EVP_CIPHER_CTX_free  *)
(*    frees c, offset 0 becomes NULL and the result is -1, with no error     *)
(*    report (s2n_errno is not set);                                         *)
(*  - otherwise EVP_AEAD_CTX_zero makes p an AEAD context with no algorithm  *)
(*    and the result is 0.                                                   *)
(*                                                                           *)
(* The AWS-LC functions are abstract (crypto_aead_contracts.ml, whose        *)
(* contracts are hypotheses): c is a new cipher context, p a new block of    *)
(* 584 bytes holding an AEAD context with no algorithm, and the objects of   *)
(* AWS-LC change only there (on the paths where c is freed again, not at    *)
(* all). The code reads the fields without checking that key is not NULL,    *)
(* so the statement assumes that. The function uses 32 bytes of stack for    *)
(* its frame, and the AWS-LC functions sk bytes below it.                    *)
(*                                                                           *)
(* The layout of struct s2n_session_key, which offsets.ml does not have, is  *)
(* installed here (from gen_offsets.py with the structure added); the        *)
(* specifications of the other functions on session keys use it.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_session_key.                                     *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_session_key_size",16;
  "s2n_session_key__evp_cipher_ctx",0;
  "s2n_session_key__evp_cipher_ctx_size",8;
  "s2n_session_key__evp_aead_ctx",8;
  "s2n_session_key__evp_aead_ctx_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_session_key_alloc"; "got_EVP_CIPHER_CTX_new"; "got_OPENSSL_malloc";
   "got_EVP_AEAD_CTX_zero"; "got_EVP_CIPHER_CTX_free"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;

let () = assert (layout "s2n_session_key__evp_cipher_ctx" = 0 &&
                 layout "s2n_session_key__evp_aead_ctx" = 8 &&
                 layout "s2n_session_key_size" = 16);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SESSION_KEY_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key cc ac e0 m pc returnaddress stackpointer tga cnf mlf zf cff sk ka kl
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_cipher_ctx_new_contract cnf ea el ev sk ka kl aeadv blkv cipv ko /\
     openssl_malloc_contract mlf ea el ev sk ka kl aeadv blkv cipv ko /\
     evp_aead_ctx_zero_contract zf ea el ev sk ka kl aeadv blkv cipv ko /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (key,16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 32)),sk + 32;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ~(key = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_session_key_alloc) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key /\
               read (memory :> bytes64 key) s = cc /\
               read (memory :> bytes64(word_add key (word 8))) s = ac /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
               e0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_new))) s =
               cnf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_malloc))) s =
               mlf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_zero))) s =
               zf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    (if ~(cc = word 0) then
                       read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_SAFETY /\
                       read (memory :> bytes64 key) s = cc /\
                       read (memory :> bytes64(word_add key (word 8))) s =
                       ac /\
                       m' = m
                     else if ~(ac = word 0) then
                       (read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL /\
                        read (memory :> bytes64 key) s = word 0 /\
                        read (memory :> bytes64(word_add key (word 8))) s =
                        ac /\
                        aead_frame aeadv blkv cipv ko m {} {} {} m') \/
                       (?c. ~(c = word 0) /\
                            read X0 s = word 0xffffffff /\
                            read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                            word S2N_ERR_SAFETY /\
                            read (memory :> bytes64 key) s = c /\
                            read (memory :> bytes64(word_add key (word 8))) s =
                            ac /\
                            cipv m c = NONE /\ ~(cipv m' c = NONE) /\
                            aead_frame aeadv blkv cipv ko m {} {} {c} m')
                     else
                       (read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL /\
                        read (memory :> bytes64 key) s = word 0 /\
                        read (memory :> bytes64(word_add key (word 8))) s =
                        word 0 /\
                        aead_frame aeadv blkv cipv ko m {} {} {} m') \/
                       (read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s = e0 /\
                        read (memory :> bytes64 key) s = word 0 /\
                        read (memory :> bytes64(word_add key (word 8))) s =
                        word 0 /\
                        aead_frame aeadv blkv cipv ko m {} {} {} m') \/
                       (?c p. ~(c = word 0) /\ ~(p = word 0) /\
                              read X0 s = word 0 /\
                              read (memory :> bytes64 key) s = c /\
                              read (memory :> bytes64(word_add key (word 8)))
                                   s = p /\
                              cipv m c = NONE /\ ~(cipv m' c = NONE) /\
                              blkv m p = NONE /\ blkv m' p = SOME 584 /\
                              aeadv m' p = SOME(0,[]) /\
                              aead_frame aeadv blkv cipv ko m {p} {p} {c} m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32);
                      memory :> bytes(key,16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SESSION_KEY_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SESSION_KEY_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
