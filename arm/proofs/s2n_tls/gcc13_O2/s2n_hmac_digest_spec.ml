(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_digest(state, out, size) in the image, for the struct            *)
(* s2n_hmac_state at st that is the HMAC of key under the algorithm alg with *)
(* the message msg so far (s2n_hmac_state_gcc13_O2 of s2n_hmac_new_spec.ml,  *)
(* with the AWS-LC contexts ictx, ikctx, octx and okctx of its hash states), *)
(* and the output of size (32-bit) bytes at out:                             *)
(*                                                                           *)
(*  - s2n_hmac_state_validate (see s2n_hmac_state_validate_spec.ml) reports  *)
(*    the error S2N_ERR_NULL for a NULL st, and the result is then -1;       *)
(*  - otherwise s2n_hash_digest (see s2n_hash_digest_spec.ml) writes the     *)
(*    digest of the hash state inner (the inner pad followed by msg) into    *)
(*    digest_pad, digest_size bytes; s2n_hash_copy (see                      *)
(*    s2n_hash_copy_spec.ml) copies outer_just_key (the outer pad) into      *)
(*    outer; s2n_hash_update (see s2n_hash_update_spec.ml) absorbs the       *)
(*    digest_size bytes of digest_pad into outer; and s2n_hash_digest, a     *)
(*    tail call, writes the digest of outer, size bytes at out, which must   *)
(*    be s2n's length of the digests of alg                                  *)
(*    (s2n_hash_digest_sizes_gcc13_O2), or the error is S2N_ERR_SAFETY. For  *)
(*    an algorithm other than 0 the calls of AWS-LC may fail (with           *)
(*    S2N_ERR_HASH_DIGEST_FAILED, S2N_ERR_HASH_COPY_FAILED or                *)
(*    S2N_ERR_HASH_UPDATE_FAILED; result -1);                                *)
(*  - so on success the result is 0, the size bytes at out are              *)
(*    tls_hmac (s2n_hmac_hash_gcc13_O2 H alg) B key msg, the HMAC of RFC     *)
(*    2104 (common/tls13_hkdf.ml) with the hash function of alg and its      *)
(*    block size B (s2n_hmac_block_gcc13_O2), and the state still has the    *)
(*    key key (s2n_hmac_keyed_gcc13_O2; inner and outer are no longer ready, *)
(*    so s2n_hmac_reset is needed before the next message), with only the    *)
(*    contexts ictx and octx of AWS-LC changed (s2n_hmac_frame).             *)
(*                                                                           *)
(* On failure, for a non-NULL st, the hash states still have their           *)
(* implementations and contexts, each still a context of AWS-LC              *)
(* (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), with only ictx and octx *)
(* changed (s2n_hmac_frame), so that s2n_hmac_free can free them; the proof  *)
(* uses for the copy into outer the statement of s2n_hash_copy of            *)
(* s2n_hmac_reset_spec.ml (S2N_HMAC_RESET_HASH_COPY_GCC13_O2), by which a    *)
(* failed copy keeps the implementation of outer.                            *)
(*                                                                           *)
(* The lengths HL alg of the digests of the AWS-LC functions are assumed to  *)
(* be s2n's lengths (for alg other than 0, which has no digest). The         *)
(* statement has the relocated slots of the digest, copy and update          *)
(* functions in the table data_s2n_evp_hash and the contracts of the AWS-LC  *)
(* functions as preconditions. The function uses 64 bytes of stack for its   *)
(* frame, and its callees 96 + sk below it.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_state_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_reset_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_digest"; "s2n_hmac_state_validate"; "s2n_hash_digest";
   "s2n_hash_copy"; "s2n_hash_update"; "s2n_evp_hash_digest";
   "s2n_evp_hash_copy"; "s2n_evp_hash_update"; "data_s2n_evp_hash";
   "s2n_hash__digest"; "s2n_hash__copy"; "s2n_hash__update";
   "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "got_EVP_MD_CTX_copy_ex";
   "got_EVP_DigestUpdate"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY";
   "S2N_ERR_HASH_DIGEST_FAILED"; "S2N_ERR_HASH_COPY_FAILED";
   "S2N_ERR_HASH_UPDATE_FAILED"; "s2n_hmac_state__digest_size";
   "s2n_hmac_state__digest_pad"; "s2n_hmac_state__outer"];;

let S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st out size ictx ikctx octx okctx alg key msg mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga
   mdf szf fnf xff cpf duf sk ka kl (mdr:num->int64->num->byte list->bool)
   (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     (~(alg = 0) ==> HL alg = EL alg s2n_hash_digest_sizes_gcc13_O2) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 160)),sk + 160))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 160)),sk + 160;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
          ALL (nonoverlapping (out,val size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 160)),sk + 160; ea,el; ka,kl;
            st,432; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_digest) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = out /\ read W2 s = size /\
               (~(st = word 0)
                ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                      okctx alg key msg s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if st = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val size = EL alg s2n_hash_digest_sizes_gcc13_O2 then
                  (read X0 s = word 0 /\
                   read (memory :> bytelist(out,val size)) s =
                   tls_hmac (s2n_hmac_hash_gcc13_O2 H alg)
                            (s2n_hmac_block_gcc13_O2 alg) key msg /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_keyed_gcc13_O2 pc mds mdr H m' st ictx ikctx
                          octx okctx alg key s /\
                        s2n_hmac_frame mdr ko m [ictx; octx] m') \/
                  (~(alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   (read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_DIGEST_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_COPY_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_UPDATE_FAILED) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                          okctx s /\
                        s2n_hmac_frame mdr ko m [ictx; octx] m')
                else
                  read X0 s = word 0xffffffff /\
                  (read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_SAFETY \/
                   ~(alg = 0) /\
                   (read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_DIGEST_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_COPY_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_UPDATE_FAILED)) /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx; octx] m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 160)),
                                      sk + 160);
                      memory :> bytes(word_add st (word 28),12);
                      memory :> bytes(word_add st (word 128),24);
                      memory :> bytes(word_add st (word 368),64);
                      memory :> bytes(out,val size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
