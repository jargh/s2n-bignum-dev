(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extract_secret(hmac_alg, salt, ikm, output) in the image: the         *)
(* HKDF-Extract of RFC 5869, 2.2 (the Extract steps of the TLS 1.3 key       *)
(* schedule, RFC 8446, 7.1) with an HMAC state of its own, for the 32-bit    *)
(* HMAC algorithm alg and the structs s2n_blob at salt, key (ikm, the input  *)
(* keying material) and prk (output), with the ssize bytes sb at sdata, the  *)
(* ksize bytes kb at kdata and a buffer of psize bytes at pdata (as in       *)
(* s2n_hkdf_extract_spec.ml). It zeroes an HMAC state of 432 bytes in its    *)
(* frame (memset), sets it up with s2n_hmac_new, calls                       *)
(* s2n_hkdf_extract(hmac, alg, salt, ikm, output), frees the state with      *)
(* s2n_hmac_free on every path (ignoring its result), and returns 0 if       *)
(* s2n_hmac_new and s2n_hkdf_extract succeeded and -1 otherwise.             *)
(*                                                                           *)
(* So, outside FIPS mode (a precondition, as for s2n_hkdf_extract): the      *)
(* result is -1 for an algorithm above 8 or a buffer shorter than the length *)
(* hl of the digests of alg (EL alg s2n_hmac_digest_sizes_gcc13_O2); on      *)
(* success the size of output is hl and its hl bytes are                     *)
(* tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2  *)
(* alg) sb kb of common/tls13_hkdf.ml, HKDF-Extract(salt, IKM); and in every *)
(* case every relation of a context of AWS-LC that held before still holds   *)
(* (the contexts of the HMAC state are new, and freed at the end).           *)
(*                                                                           *)
(* The statement of s2n_hkdf_extract_spec.ml does not say what the HMAC      *)
(* state holds when the call fails, which s2n_hmac_free needs. So this file  *)
(* takes as a hypothesis (an assumed theorem, S2N_EXTRACT_SECRET_HKDF_GCC13_ *)
(* O2) that statement with the postcondition, for non-NULL pointers, that    *)
(* the four hash states of the HMAC state still have the implementation      *)
(* s2n_evp_hash and their contexts, each still a context of AWS-LC           *)
(* (s2n_hmac_ctxs_gcc13_O2), and that only those contexts changed            *)
(* (s2n_hmac_frame). This holds of the code, since the functions of AWS-LC   *)
(* leave their contexts contexts when they fail (crypto_contracts.ml) and    *)
(* the HMAC functions do not change the pointers to the implementations and  *)
(* the contexts, but the committed statements of the HMAC functions do not   *)
(* keep it on their failure paths; it is to be discharged when they do. The  *)
(* calls of s2n_hmac_new and s2n_hmac_free use the statements of             *)
(* s2n_tls13_keys_init_spec.ml and s2n_tls13_keys_free_spec.ml, which say    *)
(* what the hash states hold on every path.                                  *)
(*                                                                           *)
(* The statement assumes that the blobs are not NULL (the callers' are in    *)
(* their frames or the connection) and the memory read apart from the        *)
(* memory written. The function uses 496 bytes of stack for its frame, and   *)
(* its callees 352 + sk below it.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_extract_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extract_secret"; "s2n_hmac_new"; "s2n_hkdf_extract"; "s2n_hmac_free";
   "got_memset"; "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free";
   "data_s2n_fips_mode_enabled"; "s2n_hash__free"];;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_hkdf_extract with what the HMAC state keeps (see the *)
(* header), from that of s2n_hkdf_extract_spec.ml.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTRACT_SECRET_HKDF_GCC13_O2_STMT =
  let vs,body = strip_forall
    S2N_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let a,ens = dest_imp body in
  let ensc,args = strip_comb ens in
  let p = el 1 args and q = el 2 args and c = el 3 args in
  let sv,qb = dest_abs q in
  let extra =
   `~(st:int64 = word 0) /\ ~(salt:int64 = word 0) /\
    ~(key:int64 = word 0) /\ ~(prk:int64 = word 0)
    ==> ?m'. read (memory :> bytes(ka,kl)) s = m' /\
             s2n_hmac_frame (mdr:num->int64->num->byte list->bool)
               (ko:num->K) m [ictx; ikctx; octx; okctx] m' /\
             s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx okctx s` in
  list_mk_forall(vs,mk_imp(a,
    list_mk_comb(ensc,[el 0 args; p; mk_abs(sv,mk_conj(qb,extra)); c])));;

let S2N_EXTRACT_SECRET_HKDF_GCC13_O2 =
  assume_spec S2N_EXTRACT_SECRET_HKDF_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!alg salt key prk sdata ssize sb kdata ksize kb pdata psize fips mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga nwf
   fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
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
     ~(val alg = 7) /\ ~(val alg = 8) /\
     (~(val alg = 0) /\ val alg <= 6
      ==> HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2) /\
     ~bit 0 fips /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 848)),sk + 848))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(salt = word 0) /\ ~(key = word 0) /\ ~(prk = word 0) /\
     ALL (nonoverlapping (prk,12))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 848)),sk + 848;
        tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (salt,12))
       [word_sub stackpointer (word(sk + 848)),sk + 848;
        tlsb,libs2n_tls_size; ka,kl; word_add prk (word 8),4] /\
     ALL (nonoverlapping (key,12))
       [word_sub stackpointer (word(sk + 848)),sk + 848;
        tlsb,libs2n_tls_size; ka,kl; word_add prk (word 8),4] /\
     ALL (nonoverlapping (sdata,val ssize))
       [word_sub stackpointer (word(sk + 848)),sk + 848;
        tlsb,libs2n_tls_size; ka,kl; word_add prk (word 8),4; word 0,1] /\
     ALL (nonoverlapping (kdata,val ksize))
       [word_sub stackpointer (word(sk + 848)),sk + 848;
        tlsb,libs2n_tls_size; ka,kl; word_add prk (word 8),4] /\
     ALL (nonoverlapping (pdata,val psize))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 848)),sk + 848;
        tlsb,libs2n_tls_size; ea,el; ka,kl; prk,12; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extract_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = alg /\ read X1 s = salt /\ read X2 s = key /\
               read X3 s = prk /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64 salt) s = sdata /\
               read (memory :> bytes32(word_add salt (word 8))) s = ssize /\
               read (memory :> bytelist(sdata,val ssize)) s = sb /\
               read (memory :> bytes64 key) s = kdata /\
               read (memory :> bytes32(word_add key (word 8))) s = ksize /\
               read (memory :> bytelist(kdata,val ksize)) s = kb /\
               read (memory :> bytes64 prk) s = pdata /\
               read (memory :> bytes32(word_add prk (word 8))) s = psize /\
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m (word 0) m') /\
               (8 < val alg \/
                val psize < EL (val alg) s2n_hmac_digest_sizes_gcc13_O2
                ==> read X0 s = word 0xffffffff) /\
               (read X0 s = word 0 /\
                read (memory :> bytes32(word_add prk (word 8))) s =
                word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                read (memory :> bytelist
                       (pdata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                  (s2n_hmac_block_gcc13_O2 (val alg)) sb kb \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 848)),
                                      sk + 848);
                      memory :> bytes(word_add prk (word 8),4);
                      memory :> bytes(pdata,val psize);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
