(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_aead_cipher_aes_gcm_encrypt(key, iv, aad, in, out) in the image, the  *)
(* encrypt function of the AES-GCM ciphers of s2n-tls, for the struct        *)
(* s2n_session_key at key (see s2n_session_key_alloc_spec.ml, with the AEAD  *)
(* context actx at offset 8) and the structs s2n_blob at iv, aad, in and out *)
(* (data pointers ivdata, aaddata, idata and odata at offset 0, 32-bit sizes *)
(* ivsize, aadsize, isize and osize at offset 8):                            *)
(*                                                                           *)
(*  - if any of key, iv, aad, in and out is NULL the error S2N_ERR_NULL is   *)
(*    reported and the result is -1;                                         *)
(*  - if isize is below 16, or above osize, or ivsize is not 12, the error   *)
(*    S2N_ERR_SAFETY is reported and the result is -1;                       *)
(*  - otherwise the plaintext pt is the first isize - 16 bytes at idata (the *)
(*    last 16 bytes of in are the room for the tag) and EVP_AEAD_CTX_seal is *)
(*    called through the PLT with the context actx, the output odata of at   *)
(*    most osize bytes, the nonce ivb (the 12 bytes at ivdata), the input pt *)
(*    and the additional data adb (the aadsize bytes at aaddata), for which  *)
(*    the contract of crypto_aead_contracts.ml is a hypothesis. If it        *)
(*    returns 1 and its output has isize bytes, the result is 0 and the      *)
(*    isize bytes at odata are SEAL a k ivb adb pt, for the session key      *)
(*    representing (a,k) (actx is an AEAD context with the algorithm a,      *)
(*    not 0, and the key k); otherwise the error S2N_ERR_ENCRYPT is reported *)
(*    and the result is -1. In both cases actx is still a context and the    *)
(*    other objects of AWS-LC are unchanged.                                 *)
(*                                                                           *)
(* The output may be the input itself (odata = idata, as the record layer    *)
(* encrypts in place) or disjoint from it. On the path of the call the       *)
(* statement assumes that actx holds an algorithm (a is not 0), as the       *)
(* contract of EVP_AEAD_CTX_seal does (the AWS-LC build of the image fails   *)
(* with SIGSEGV on a context with none). The function uses 64 bytes of stack *)
(* for its frame (in which it passes the additional data to                  *)
(* EVP_AEAD_CTX_seal and receives the length of its output), and             *)
(* EVP_AEAD_CTX_seal sk bytes below it; it writes the output and AWS-LC's    *)
(* region only on the path of the call.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_aead_cipher_aes_gcm_encrypt"; "got_EVP_AEAD_CTX_seal";
   "s2n_session_key__evp_aead_ctx"; "s2n_blob__data"; "s2n_blob__size";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"; "S2N_ERR_ENCRYPT"];;

let () = assert (layout "s2n_blob__data" = 0 && layout "s2n_blob__size" = 8 &&
                 layout "s2n_session_key__evp_aead_ctx" = 8);;

let S2N_AEAD_CIPHER_AES_GCM_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key iv aad inb outb actx ivdata ivsize aaddata aadsize idata isize
   odata osize a k ivb adb pt m pc returnaddress stackpointer tga slf sk
   ka kl (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_aead_ctx_seal_contract slf ea el ev sk ka kl aeadv blkv cipv ko
                                SEAL /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 64)),sk + 64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(key = word 0) /\ ~(iv = word 0) /\ ~(aad = word 0) /\
      ~(inb = word 0) /\ ~(outb = word 0)
      ==> ALL (nonoverlapping (word_sub stackpointer (word(sk + 64)),sk + 64))
              [key,16; iv,24; aad,24; inb,24; outb,24]) /\
     (~(key = word 0) /\ ~(iv = word 0) /\ ~(aad = word 0) /\
      ~(inb = word 0) /\ ~(outb = word 0) /\
      16 <= val isize /\ val isize <= val osize /\ ivsize = word 12
      ==> aeadv m actx = SOME(a,k) /\ ~(a = 0) /\
          ALL (nonoverlapping (odata,val osize))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               word_sub stackpointer (word(sk + 64)),sk + 64;
               tlsb,libs2n_tls_size; ea,el; ka,kl; ivdata,12;
               aaddata,val aadsize] /\
          (odata = idata \/
           nonoverlapping (odata,val osize) (idata,val isize - 16)) /\
          ALL (nonoverlapping (word_sub stackpointer (word(sk + 64)),sk + 64))
              [ivdata,12; aaddata,val aadsize; idata,val isize - 16] /\
          ALL (nonoverlapping (ka,kl))
              [ivdata,12; aaddata,val aadsize; idata,val isize - 16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_aead_cipher_aes_gcm_encrypt) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [key; iv; aad; inb; outb] s /\
               read (memory :> bytes64(word_add key (word 8))) s = actx /\
               read (memory :> bytes64 iv) s = ivdata /\
               read (memory :> bytes32(word_add iv (word 8))) s = ivsize /\
               read (memory :> bytes64 aad) s = aaddata /\
               read (memory :> bytes32(word_add aad (word 8))) s = aadsize /\
               read (memory :> bytes64 inb) s = idata /\
               read (memory :> bytes32(word_add inb (word 8))) s = isize /\
               read (memory :> bytes64 outb) s = odata /\
               read (memory :> bytes32(word_add outb (word 8))) s = osize /\
               read (memory :> bytelist(ivdata,12)) s = ivb /\
               read (memory :> bytelist(aaddata,val aadsize)) s = adb /\
               read (memory :> bytelist(idata,val isize - 16)) s = pt /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if key = word 0 \/ iv = word 0 \/ aad = word 0 \/
                   inb = word 0 \/ outb = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val isize < 16 \/ val osize < val isize \/
                        ~(ivsize = word 12) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       ~(aeadv m' actx = NONE) /\
                       aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
                       (read X0 s = word 0 /\ aeadv m' actx = SOME(a,k) /\
                        LENGTH(SEAL a k ivb adb pt) = val isize /\
                        read (memory :> bytelist(odata,val isize)) s =
                        SEAL a k ivb adb pt \/
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_ENCRYPT)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if key = word 0 \/ iv = word 0 \/ aad = word 0 \/
               inb = word 0 \/ outb = word 0 \/
               val isize < 16 \/ val osize < val isize \/ ~(ivsize = word 12)
            then MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word(sk + 64)),
                                   sk + 64);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word(sk + 64)),
                                   sk + 64);
                   memory :> bytes(odata,val osize);
                   memory :> bytes(ka,kl);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_AEAD_CIPHER_AES_GCM_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_AEAD_CIPHER_AES_GCM_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
