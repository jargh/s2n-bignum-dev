(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hkdf(hmac, alg, salt, key, info, output) in the image: HKDF (RFC      *)
(* 5869, 2) through s2n's table of HKDF implementations, for the struct      *)
(* s2n_hmac_state at st, the 32-bit HMAC algorithm alg and the structs       *)
(* s2n_blob at salt, key, info and output (as in s2n_custom_hkdf_spec.ml):   *)
(*                                                                           *)
(*  - if st, salt, key, info or output is NULL the error S2N_ERR_NULL is     *)
(*    reported and the result is -1;                                         *)
(*  - otherwise the implementation is chosen by s2n_is_in_fips_mode (see     *)
(*    s2n_is_in_fips_mode_spec.ml): AWS-LC's HKDF (s2n_libcrypto_hkdf) if    *)
(*    bit 0 of the byte fips is set, s2n's own s2n_custom_hkdf otherwise,    *)
(*    and the result is -1 if the implementation's is negative and 0         *)
(*    otherwise.                                                             *)
(*                                                                           *)
(* The statement covers the case outside FIPS mode only (bit 0 of fips       *)
(* clear, a precondition), in which the result is that of s2n_custom_hkdf    *)
(* (see its spec file: on success the L bytes at the output are              *)
(* HKDF-Expand(HKDF-Extract(salt, IKM), info, L), tls_hkdf_expand of         *)
(* tls_hkdf_extract of common/tls13_hkdf.ml, and the HMAC state is the HMAC  *)
(* of the pseudorandom key with no message); the libcrypto implementation is *)
(* excluded by that precondition. In this build the table                    *)
(* s2n_custom_hkdf_impl is not read: the compiler has resolved the two       *)
(* implementations to their addresses in the image, so no relocated          *)
(* pointers are needed. The preconditions about the state and the blobs, and *)
(* those of s2n_custom_hkdf, are those for non-NULL pointers. The function   *)
(* uses 64 bytes of stack for its frame, and s2n_custom_hkdf 576 + sk below  *)
(* it.                                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_in_fips_mode_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_custom_hkdf_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hkdf"; "s2n_is_in_fips_mode"; "s2n_custom_hkdf";
   "data_s2n_fips_mode_enabled"; "S2N_ERR_NULL";
   "S2N_ERR_HMAC_INVALID_ALGORITHM"];;

let S2N_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st alg salt key info out sdata ssize sb kdata ksize kb idata isize ib
   odata osize fips ictx ikctx octx okctx mds (H:num->byte list->byte list)
   HL m pc returnaddress stackpointer tga dif mdf duf szf fnf xff cpf mmf sk
   ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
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
     ~(val alg = 7) /\ ~(val alg = 8) /\
     (~(val alg = 0) /\ val alg <= 6
      ==> HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2) /\
     ~bit 0 fips /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 640)),sk + 640))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0) /\ ~(salt = word 0) /\ ~(key = word 0) /\
      ~(info = word 0) /\ ~(out = word 0)
      ==> ALL (nonoverlapping (st,432))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
          ALL (nonoverlapping (salt,12))
            [word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ka,kl; st,432] /\
          ALL (nonoverlapping (key,12))
            [word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ka,kl; st,432] /\
          ALL (nonoverlapping (info,12))
            [word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize] /\
          ALL (nonoverlapping (out,12))
            [word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize] /\
          ALL (nonoverlapping (sdata,val ssize))
            [word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ka,kl; st,432; word 0,1] /\
          ALL (nonoverlapping (kdata,val ksize))
            [word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ka,kl; st,432] /\
          ALL (nonoverlapping (idata,val isize))
            [word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize] /\
          ALL (nonoverlapping (odata,val osize))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 640)),sk + 640;
             tlsb,libs2n_tls_size; ea,el; ka,kl; st,432; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hkdf) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read W1 s = alg /\ read X2 s = salt /\
               read X3 s = key /\ read X4 s = info /\ read X5 s = out /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               (~(st = word 0) /\ ~(salt = word 0) /\ ~(key = word 0) /\
                ~(info = word 0) /\ ~(out = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx
                      s /\
                    read (memory :> bytes64 salt) s = sdata /\
                    read (memory :> bytes32(word_add salt (word 8))) s =
                    ssize /\
                    read (memory :> bytelist(sdata,val ssize)) s = sb /\
                    read (memory :> bytes64 key) s = kdata /\
                    read (memory :> bytes32(word_add key (word 8))) s =
                    ksize /\
                    read (memory :> bytelist(kdata,val ksize)) s = kb /\
                    read (memory :> bytes64 info) s = idata /\
                    read (memory :> bytes32(word_add info (word 8))) s =
                    isize /\
                    read (memory :> bytelist(idata,val isize)) s = ib /\
                    read (memory :> bytes64 out) s = odata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    osize) /\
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if st = word 0 \/ salt = word 0 \/ key = word 0 \/
                   info = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if 8 < val alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM
                else if val alg = 0 \/ val osize = 0 \/
                        255 * EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <
                        val osize then
                  read X0 s = word 0xffffffff
                else
                  (read X0 s = word 0 /\
                   read (memory :> bytelist(odata,val osize)) s =
                   tls_hkdf_expand (s2n_hmac_hash_gcc13_O2 H (val alg))
                     (s2n_hmac_block_gcc13_O2 (val alg))
                     (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                     (tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                        (s2n_hmac_block_gcc13_O2 (val alg)) sb kb)
                     ib (val osize) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx
                          octx okctx (val alg)
                          (tls_hkdf_extract
                             (s2n_hmac_hash_gcc13_O2 H (val alg))
                             (s2n_hmac_block_gcc13_O2 (val alg)) sb kb)
                          [] s /\
                        s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                          m') \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 640)),
                                      sk + 640);
                      memory :> bytes(odata,val osize);
                      memory :> bytes(st,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
