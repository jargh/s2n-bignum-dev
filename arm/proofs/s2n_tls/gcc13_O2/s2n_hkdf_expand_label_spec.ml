(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hkdf_expand_label(hmac, alg, secret, label, context, output) in the   *)
(* image: HKDF-Expand-Label (RFC 8446, 7.1) through s2n's table of HKDF      *)
(* implementations, for the struct s2n_hmac_state at st, the 32-bit HMAC     *)
(* algorithm alg and the structs s2n_blob at secret, label, context and      *)
(* output (data pointer at 0 and 32-bit size at 8), where secret has the     *)
(* ssize bytes sb at sdata, label the lsize bytes lb at ldata, context the   *)
(* csize bytes cb at cdata, and output the buffer of osize bytes (the        *)
(* length L) at odata:                                                       *)
(*                                                                           *)
(*  - if label, context or output is NULL the error S2N_ERR_NULL is reported *)
(*    and the result is -1;                                                  *)
(*  - a buffer of 514 bytes in the frame is zeroed with memset; if lsize is  *)
(*    above 249 the error S2N_ERR_SAFETY is reported;                        *)
(*  - otherwise the HkdfLabel is written to the buffer with a stuffer over   *)
(*    it (s2n_blob_init, s2n_stuffer_init and the stuffer writes, see their  *)
(*    spec files): L in two bytes (the low 16 bits of osize), the byte       *)
(*    lsize + 6, the bytes of "tls13 " (a string in the image), lb, the low  *)
(*    byte of csize and cb; the result is -1 as soon as a write fails, which *)
(*    happens only if the bytes do not fit, for lsize + csize above 504      *)
(*    (S2N_ERR_STUFFER_IS_FULL); the blob of the stuffer then has the        *)
(*    10 + lsize + csize bytes written, which are tls_hkdf_label lb cb L of  *)
(*    common/tls13_hkdf.ml;                                                  *)
(*  - if st or secret is NULL the error S2N_ERR_NULL is reported (the checks *)
(*    of s2n_hkdf_expand, inlined);                                          *)
(*  - otherwise the implementation of HKDF-Expand is chosen by               *)
(*    s2n_is_in_fips_mode (see s2n_is_in_fips_mode_spec.ml): AWS-LC's HKDF   *)
(*    (s2n_libcrypto_hkdf_expand) if bit 0 of the byte fips is set, s2n's    *)
(*    own s2n_custom_hkdf_expand otherwise, with the HkdfLabel as the info,  *)
(*    and the result is -1 if the implementation's is negative and 0         *)
(*    otherwise.                                                             *)
(*                                                                           *)
(* The statement covers the case outside FIPS mode only (bit 0 of fips       *)
(* clear, a precondition), in which the result is that of                    *)
(* s2n_custom_hkdf_expand (see its spec file): on success the L bytes at     *)
(* odata are tls_hkdf_expand_label of common/tls13_hkdf.ml with the hash     *)
(* function and the block size of alg (s2n_hmac_hash_gcc13_O2 and            *)
(* s2n_hmac_block_gcc13_O2 of s2n_hmac_new_spec.ml) and HashLen hl, the      *)
(* length of the digests of alg (EL alg s2n_hmac_digest_sizes_gcc13_O2), and *)
(* the HMAC state is the HMAC of sb with no message; the libcrypto           *)
(* implementation is excluded by that precondition. In this build the table  *)
(* s2n_custom_hkdf_impl is not read: the compiler has resolved the two       *)
(* implementations to their addresses in the image, so no relocated          *)
(* pointers are needed. The preconditions about the blobs and the state are  *)
(* those for non-NULL pointers; the data of the label and the context do not *)
(* contain the address 0 (a blob invariant: no NULL data with a size). The   *)
(* function uses 672 bytes of stack for its frame, and its callees 400 + sk  *)
(* below it.                                                                 *)
(*                                                                           *)
(* On failure, for non-NULL pointers, the hash states of the HMAC state      *)
(* still have their implementations and contexts, each still a context of    *)
(* AWS-LC (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), with only those  *)
(* four contexts changed (s2n_hmac_frame), so that s2n_hmac_free can free    *)
(* them (as s2n_derive_secret does); for the errors of the length of the     *)
(* label and of the room for the HkdfLabel, which come before the tests of   *)
(* st and secret, this is stated when st and secret are not NULL.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_in_fips_mode_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_custom_hkdf_expand_spec.ml";;

(* The string "tls13 " of the image (6 bytes and a NUL), which has no        *)
(* symbol.                                                                   *)

install_layout ["rodata_string_tls13",0x9fbc0];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hkdf_expand_label"; "s2n_blob_init"; "s2n_stuffer_init";
   "s2n_stuffer_write_uint16"; "s2n_stuffer_write_uint8";
   "s2n_stuffer_write_bytes"; "s2n_stuffer_write"; "s2n_is_in_fips_mode";
   "s2n_custom_hkdf_expand"; "plt_memset"; "got_memset";
   "data_s2n_fips_mode_enabled"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY";
   "S2N_ERR_STUFFER_IS_FULL"; "S2N_ERR_HMAC_INVALID_ALGORITHM";
   "S2N_ERR_HKDF_OUTPUT_SIZE"];;

let S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st alg secret label context out sdata ssize sb ldata lsize lb cdata csize
   cb odata osize fips ictx ikctx octx okctx mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga dif
   mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     ~(val alg = 7) /\ ~(val alg = 8) /\
     (~(val alg = 0) /\ val alg <= 6
      ==> HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2) /\
     ~bit 0 fips /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1072)),sk + 1072))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(label = word 0) /\ ~(context = word 0) /\ ~(out = word 0)
      ==> ALL (nonoverlapping (label,12))
            [word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (context,12))
            [word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (out,12))
            [word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (ldata,val lsize))
            [word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size; word 0,1] /\
          ALL (nonoverlapping (cdata,val csize))
            [word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size; word 0,1]) /\
     (~(label = word 0) /\ ~(context = word 0) /\ ~(out = word 0) /\
      ~(st = word 0) /\ ~(secret = word 0)
      ==> ALL (nonoverlapping (st,432))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
          ALL (nonoverlapping (secret,12))
            [word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize] /\
          ALL (nonoverlapping (out,12))
            [ka,kl; st,432; odata,val osize] /\
          ALL (nonoverlapping (sdata,val ssize))
            [word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize;
             word 0,1] /\
          ALL (nonoverlapping (odata,val osize))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1072)),sk + 1072;
             tlsb,libs2n_tls_size; ea,el; ka,kl; st,432; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hkdf_expand_label) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read W1 s = alg /\ read X2 s = secret /\
               read X3 s = label /\ read X4 s = context /\ read X5 s = out /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               (~(label = word 0) /\ ~(context = word 0) /\ ~(out = word 0)
                ==> read (memory :> bytes64 label) s = ldata /\
                    read (memory :> bytes32(word_add label (word 8))) s =
                    lsize /\
                    read (memory :> bytelist(ldata,val lsize)) s = lb /\
                    read (memory :> bytes64 context) s = cdata /\
                    read (memory :> bytes32(word_add context (word 8))) s =
                    csize /\
                    read (memory :> bytelist(cdata,val csize)) s = cb /\
                    read (memory :> bytes64 out) s = odata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    osize) /\
               (~(label = word 0) /\ ~(context = word 0) /\ ~(out = word 0) /\
                ~(st = word 0) /\ ~(secret = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx
                      s /\
                    read (memory :> bytes64 secret) s = sdata /\
                    read (memory :> bytes32(word_add secret (word 8))) s =
                    ssize /\
                    read (memory :> bytelist(sdata,val ssize)) s = sb) /\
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
               (if label = word 0 \/ context = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if 249 < val lsize then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  (~(st = word 0) /\ ~(secret = word 0)
                   ==> ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                            s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx
                              octx okctx s /\
                            s2n_hmac_frame mdr ko m
                              [ictx; ikctx; octx; okctx] m')
                else if 504 < val lsize + val csize then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL /\
                  (~(st = word 0) /\ ~(secret = word 0)
                   ==> ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                            s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx
                              octx okctx s /\
                            s2n_hmac_frame mdr ko m
                              [ictx; ikctx; octx; okctx] m')
                else if st = word 0 \/ secret = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if 8 < val alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m'
                else if val alg = 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m'
                else if val osize = 0 \/
                        255 * EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <
                        val osize then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HKDF_OUTPUT_SIZE /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m'
                else
                  (read X0 s = word 0 /\
                   read (memory :> bytelist(odata,val osize)) s =
                   tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val alg))
                     (s2n_hmac_block_gcc13_O2 (val alg))
                     (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb lb cb
                     (val osize) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx
                          octx okctx (val alg) sb [] s /\
                        s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                          m') \/
                  (read X0 s = word 0xffffffff /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                          okctx s /\
                        s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                          m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1072)),
                                      sk + 1072);
                      memory :> bytes(odata,val osize);
                      memory :> bytes(st,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
