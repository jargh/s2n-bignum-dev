(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_crypto_parameters_wipe(params) in the image, for the struct           *)
(* s2n_crypto_parameters at params (952 bytes: the cipher suite pointer cs   *)
(* at 0, the session keys client_key and server_key at 8 and 24, with the    *)
(* cipher contexts cc1, cc2 and the AEAD contexts ac1, ac2 as their two      *)
(* pointers, the HMAC states client_record_mac and server_record_mac at 40   *)
(* and 472, and the implicit IVs and sequence numbers in the 48 bytes at     *)
(* 904): for a NULL params the error S2N_ERR_NULL is reported and the result *)
(* is -1. Otherwise:                                                         *)
(*                                                                           *)
(*  - the two HMAC states are copied (memcpy, 432 bytes each) into the       *)
(*    frame, and s2n_hmac_init(copy, S2N_HMAC_NONE, NULL, 0) resets each     *)
(*    copy to the algorithm 0 with the empty key and no message, with the    *)
(*    same four AWS-LC digest contexts (see s2n_hmac_init_spec.ml; it        *)
(*    cannot fail for the algorithm 0, and the code would return -1 at once  *)
(*    if it did);                                                            *)
(*  - the four key pointers are kept in registers; if cs, its record         *)
(*    algorithm ra (at s2n_cipher_suite__record_alg), the cipher ci of ra    *)
(*    (at s2n_record_algorithm__cipher) and its destroy_key function dk (at  *)
(*    s2n_cipher__destroy_key, installed below) are all non-NULL, dk is      *)
(*    called on the client key and then, read again through the same         *)
(*    pointers, on the server key; the result would be -1 at once if one     *)
(*    returned nonzero;                                                      *)
(*  - the 952 bytes are zeroed (memset), the two reset HMAC states are       *)
(*    copied back (memcpy), the cipher suite becomes s2n_null_cipher_suite   *)
(*    (read from the GOT) and the four key pointers are restored; the result *)
(*    is 0.                                                                  *)
(*                                                                           *)
(* So on success the HMAC states are the HMACs of the empty key under the    *)
(* algorithm 0 with no message (s2n_hmac_state_gcc13_O2 of                   *)
(* s2n_hmac_new_spec.ml), with their old contexts and a zero xor_pad, the    *)
(* IVs and sequence numbers are zero, the keys keep their contexts, and      *)
(* among the objects of AWS-LC only the eight digest contexts of the HMAC    *)
(* states and the four contexts of the keys changed (the key contexts are    *)
(* still contexts). The statement says nothing of the digest_pad of the      *)
(* HMAC states, which s2n_hmac_init leaves as it is.                         *)
(*                                                                           *)
(* The destroy_key functions differ between ciphers (for the null cipher, at *)
(* the cipher suite that the function installs, it only returns 0; the AEAD  *)
(* and CBC ciphers clean up the AEAD or the cipher context of the key with   *)
(* EVP_AEAD_CTX_cleanup or EVP_CIPHER_CTX_cleanup), so the call through dk   *)
(* has a contract as a hypothesis, s2n_cpw_destroy_key_contract_gcc13_O2     *)
(* below: for a session key whose two contexts are contexts of AWS-LC, the   *)
(* function returns 0, the two contexts stay contexts and the other AEAD     *)
(* and cipher objects of AWS-LC are unchanged (in the AEAD decoders of       *)
(* crypto_aead_contracts.ml), using sk + 32 bytes of stack and the GOT slots *)
(* of __tls_get_addr and of the two cleanup functions, which the contract    *)
(* fixes. The objects of AWS-LC are described both by the digest decoders    *)
(* (mdr, ko) and by the AEAD decoders (aeadv, blkv, cipv, ko'), tied         *)
(* together as in s2n_tls13_key_schedule_set_key_spec.ml. The pointers read  *)
(* from the cipher suite, the record algorithm and the cipher are apart from *)
(* the memory that the calls before the reads write. The function uses 960   *)
(* bytes of stack for its frame and, below it, the stack of s2n_hmac_init    *)
(* (sk + 208 bytes) or of dk (sk + 32 bytes); the frame is conditional on    *)
(* params being NULL.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_secure_cipher_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The field of struct s2n_cipher with the destroy_key function (from        *)
(* gen_offsets.py with the structure added).                                 *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_cipher__destroy_key",88; "s2n_cipher__destroy_key_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_crypto_parameters_wipe"; "s2n_hmac_init"; "s2n_crypto_parameters_size";
   "s2n_crypto_parameters__cipher_suite"; "s2n_crypto_parameters__client_key";
   "s2n_crypto_parameters__server_key";
   "s2n_crypto_parameters__client_record_mac";
   "s2n_crypto_parameters__server_record_mac";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm__cipher";
   "s2n_cipher__destroy_key"; "s2n_hmac_state__xor_pad";
   "s2n_evp_hash_init"; "s2n_evp_hash_update"; "s2n_evp_hash_digest";
   "s2n_evp_hash_copy"; "data_s2n_evp_hash"; "s2n_hash__init";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_hash__copy";
   "data_s2n_evp_mds"; "data_s2n_null_cipher_suite";
   "got_s2n_null_cipher_suite"; "got_memcpy"; "got_memset"; "got_memmove";
   "got_EVP_DigestInit_ex"; "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate";
   "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "got_EVP_MD_CTX_copy_ex";
   "got_EVP_AEAD_CTX_cleanup"; "got_EVP_CIPHER_CTX_cleanup"; "libs2n_data";
   "libs2n_data_size"; "S2N_ERR_NULL"];;

let () = assert
 (map layout ["s2n_crypto_parameters_size";
              "s2n_crypto_parameters__cipher_suite";
              "s2n_crypto_parameters__client_key";
              "s2n_crypto_parameters__server_key";
              "s2n_crypto_parameters__client_record_mac";
              "s2n_crypto_parameters__server_record_mac";
              "s2n_crypto_parameters__client_implicit_iv";
              "s2n_cipher_suite__record_alg"; "s2n_record_algorithm__cipher";
              "s2n_hmac_state__xor_pad"] =
  [952; 0; 8; 24; 40; 472; 904; 48; 0; 240]);;

(* ------------------------------------------------------------------------- *)
(* The contract of a destroy_key function f, for the session key at key with *)
(* the cipher context cc and the AEAD context ac.                            *)
(* ------------------------------------------------------------------------- *)

let s2n_cpw_destroy_key_contract_gcc13_O2 = new_definition
 `s2n_cpw_destroy_key_contract_gcc13_O2 (f:int64) (pc:num) (tga:int64)
     (acf:int64) (ccf:int64) (sk:num) (ka:int64) (kl:num)
     (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option)
     (ko':num->L) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
    !key cc ac m stackpointer returnaddress.
      aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
      aligned 16 stackpointer /\
      ALL (nonoverlapping (ka,kl))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         ea,el] /\
      ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el; ka,kl; key,16] /\
      ALL (nonoverlapping (tlsb,libs2n_tls_size))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         ea,el; ka,kl] /\
      ALL (nonoverlapping (key,16))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el; ka,kl] /\
      ~(key = word 0) /\
      ~(cc = word 0) /\ ~(cipv m cc = NONE) /\
      ~(ac = word 0) /\ ~(aeadv m ac = NONE)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read PC s = f /\
                read X30 s = returnaddress /\
                read SP s = stackpointer /\
                read X0 s = key /\
                read (memory :> bytes64 key) s = cc /\
                read (memory :> bytes64(word_add key (word 8))) s = ac /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_cleanup)))
                     s = acf /\
                read (memory :> bytes64
                       (word(pc + got_EVP_CIPHER_CTX_cleanup))) s = ccf /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes(ea,el)) s = ev /\
                read (memory :> bytes(ka,kl)) s = m)
           (\s. read PC s = returnaddress /\
                read X0 s = word 0 /\
                ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     aead_frame aeadv blkv cipv ko' m {ac} {} {cc} m' /\
                     ~(cipv m' cc = NONE) /\ ~(aeadv m' ac = NONE))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [X18; X30] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                       sk + 32);
                       memory :> bytes(ka,kl);
                       memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params cs ra ci dk cc1 ac1 cc2 ac2 ictx1 ikctx1 octx1 okctx1 ictx2 ikctx2
   octx2 okctx2 mds (H:num->byte list->byte list) HL m pc returnaddress
   stackpointer tga mcf msf dif mdf duf szf fnf xff cpf mmf acf ccf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko':num->L) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memcpy_contract mcf ea el ev /\ memset_contract msf ea el ev /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1168)),sk + 1168))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(params = word 0)
      ==> ALL (nonoverlapping (params,952))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 1168)),sk + 1168;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          PAIRWISE (\p q. ~(p = q))
           [ictx1; ikctx1; octx1; okctx1; ictx2; ikctx2; octx2; okctx2] /\
          ~(cc1 = word 0) /\ ~(cipv m cc1 = NONE) /\
          ~(ac1 = word 0) /\ ~(aeadv m ac1 = NONE) /\
          ~(cc2 = word 0) /\ ~(cipv m cc2 = NONE) /\
          ~(ac2 = word 0) /\ ~(aeadv m ac2 = NONE) /\
          (~(cs = word 0)
           ==> ALL (nonoverlapping (word_add cs (word 48),8))
                [word_sub stackpointer (word(sk + 1168)),sk + 1168;
                 tlsb,libs2n_tls_size; ka,kl]) /\
          (~(cs = word 0) /\ ~(ra = word 0)
           ==> ALL (nonoverlapping (ra,8))
                [word_sub stackpointer (word(sk + 1168)),sk + 1168;
                 tlsb,libs2n_tls_size; ka,kl]) /\
          (~(cs = word 0) /\ ~(ra = word 0) /\ ~(ci = word 0)
           ==> ALL (nonoverlapping (word_add ci (word 88),8))
                [word_sub stackpointer (word(sk + 1168)),sk + 1168;
                 tlsb,libs2n_tls_size; ka,kl]) /\
          (~(cs = word 0) /\ ~(ra = word 0) /\ ~(ci = word 0) /\
           ~(dk = word 0)
           ==> s2n_cpw_destroy_key_contract_gcc13_O2 dk pc tga acf ccf sk ka
                 kl aeadv blkv cipv ko' tlsb ea el ev))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_crypto_parameters_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               (~(params = word 0)
                ==> read (memory :> bytes64 params) s = cs /\
                    read (memory :> bytes64(word_add params (word 8))) s =
                    cc1 /\
                    read (memory :> bytes64(word_add params (word 16))) s =
                    ac1 /\
                    read (memory :> bytes64(word_add params (word 24))) s =
                    cc2 /\
                    read (memory :> bytes64(word_add params (word 32))) s =
                    ac2 /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add params (word 40))
                      ictx1 ikctx1 octx1 okctx1 s /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m
                      (word_add params (word 472)) ictx2 ikctx2 octx2 okctx2
                      s /\
                    (~(cs = word 0)
                     ==> read (memory :> bytes64(word_add cs (word 48))) s =
                         ra) /\
                    (~(cs = word 0) /\ ~(ra = word 0)
                     ==> read (memory :> bytes64 ra) s = ci) /\
                    (~(cs = word 0) /\ ~(ra = word 0) /\ ~(ci = word 0)
                     ==> read (memory :> bytes64(word_add ci (word 88))) s =
                         dk)) /\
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
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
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
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_cleanup)))
                    s = acf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_cleanup)))
                    s = ccf /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher_suite)))
                    s = word(pc + data_s2n_null_cipher_suite) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if params = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 params) s =
                  word(pc + data_s2n_null_cipher_suite) /\
                  read (memory :> bytes64(word_add params (word 8))) s = cc1 /\
                  read (memory :> bytes64(word_add params (word 16))) s =
                  ac1 /\
                  read (memory :> bytes64(word_add params (word 24))) s =
                  cc2 /\
                  read (memory :> bytes64(word_add params (word 32))) s =
                  ac2 /\
                  read (memory :> bytes(word_add params (word 280),128)) s =
                  0 /\
                  read (memory :> bytes(word_add params (word 712),128)) s =
                  0 /\
                  read (memory :> bytes(word_add params (word 904),48)) s =
                  0 /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_state_gcc13_O2 pc mds mdr H m'
                         (word_add params (word 40)) ictx1 ikctx1 octx1 okctx1
                         0 [] [] s /\
                       s2n_hmac_state_gcc13_O2 pc mds mdr H m'
                         (word_add params (word 472)) ictx2 ikctx2 octx2
                         okctx2 0 [] [] s /\
                       (!q a bs.
                          ~MEM q [ictx1; ikctx1; octx1; okctx1;
                                  ictx2; ikctx2; octx2; okctx2] /\
                          mdr m q a bs
                          ==> mdr m' q a bs) /\
                       (!p. ~(p = ac1) /\ ~(p = ac2)
                            ==> aeadv m' p = aeadv m p) /\
                       blkv m' = blkv m /\
                       (!p. ~(p = cc1) /\ ~(p = cc2)
                            ==> cipv m' p = cipv m p) /\
                       ~(cipv m' cc1 = NONE) /\ ~(aeadv m' ac1 = NONE) /\
                       ~(cipv m' cc2 = NONE) /\ ~(aeadv m' ac2 = NONE)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if params = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 960),
                                            960)]
            else MAYCHANGE [memory :> bytes(params,952);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(ka,kl);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 1168)),sk + 1168)]))`;;

let S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
