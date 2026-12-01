(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_init(state, alg, key, klen) in the image, for the struct         *)
(* s2n_hmac_state at st whose hash states have the implementation            *)
(* s2n_evp_hash and the AWS-LC contexts ictx, ikctx, octx and okctx          *)
(* (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml, as after s2n_hmac_new),  *)
(* the 32-bit HMAC algorithm alg and the klen (32-bit) bytes kb of the key   *)
(* at key:                                                                   *)
(*                                                                           *)
(*  - for a NULL st the error S2N_ERR_NULL is reported and the result is -1; *)
(*  - otherwise alg is stored; s2n_hmac_hash_block_size,                     *)
(*    s2n_hmac_xor_pad_size, s2n_hmac_hash_alg and s2n_hash_digest_size (see *)
(*    their spec files) store the block size, the size of the pads and the   *)
(*    digest size of alg, or report S2N_ERR_HMAC_INVALID_ALGORITHM for an    *)
(*    alg above 8 (result -1), and currently_in_hash_block becomes 0; the    *)
(*    sizes are checked against the buffers (S2N_ERR_SAFETY, which cannot    *)
(*    happen); s2n_hash_init (see s2n_hash_init_spec.ml) sets up the four    *)
(*    hash states for the hash algorithm of alg (S2N_ERR_HASH_INVALID_       *)
(*    ALGORITHM if its AWS-LC object mds alg is NULL);                       *)
(*  - for the SSLv3 algorithms 7 and 8 the code then builds the pads of the  *)
(*    SSLv3 MAC (with memset); this case is excluded by the precondition;    *)
(*  - for the others, xor_pad (128 bytes) is zeroed and gets the padded key  *)
(*    K (tls_hmac_key of common/tls13_hkdf.ml with the hash function and the *)
(*    block size B of alg, s2n_hmac_new_spec.ml): the key copied with        *)
(*    s2n_ensure_memmove_trace if it has at most B bytes, or otherwise its   *)
(*    digest, which s2n_hash_update and s2n_hash_digest compute with the     *)
(*    hash state outer into digest_pad, copied likewise; the first B bytes   *)
(*    of xor_pad are XORed with 0x36 (the inner pad), absorbed by            *)
(*    inner_just_key with s2n_hash_update, XORed with 0x6a (giving the outer *)
(*    pad, K XOR 0x5c) and absorbed by outer_just_key; xor_pad is zeroed     *)
(*    again and s2n_hmac_reset (see s2n_hmac_reset_spec.ml) copies           *)
(*    inner_just_key into inner. The calls of AWS-LC may fail for an         *)
(*    algorithm other than 0 (S2N_ERR_HASH_INIT_FAILED,                      *)
(*    S2N_ERR_HASH_UPDATE_FAILED, S2N_ERR_HASH_DIGEST_FAILED or              *)
(*    S2N_ERR_HASH_COPY_FAILED; result -1);                                  *)
(*  - so on success the result is 0, the state is the HMAC of kb under alg   *)
(*    with no message (s2n_hmac_state_gcc13_O2), xor_pad is zero, and only   *)
(*    the four contexts of AWS-LC's objects changed (s2n_hmac_frame).        *)
(*                                                                           *)
(* On failure, for a non-NULL st, the hash states still have their           *)
(* implementations and contexts, each still a context of AWS-LC              *)
(* (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), with only those four    *)
(* contexts changed (s2n_hmac_frame), so that s2n_hmac_free can free them.   *)
(*                                                                           *)
(* The key must not be NULL if klen is not 0 (it is disjoint from the        *)
(* address 0), and the lengths HL alg of the digests of the AWS-LC functions *)
(* are assumed to be s2n's lengths (for alg from 1 to 6; the algorithm 0 has *)
(* no digest, and the hash of a key longer than B bytes is then the empty    *)
(* digest). The statement has the relocated slots of the init, update,       *)
(* digest and copy functions in the table data_s2n_evp_hash, the table       *)
(* data_s2n_evp_mds (as in s2n_hash_alg_to_evp_md_spec.ml) and the           *)
(* contracts of the AWS-LC functions and of memmove as preconditions. The    *)
(* function uses 96 bytes of stack for its frame, and its callees 112 + sk   *)
(* below it.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_block_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_xor_pad_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_alg_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_reset_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_init"; "s2n_hmac_hash_block_size"; "s2n_hmac_xor_pad_size";
   "s2n_hmac_hash_alg"; "s2n_hash_digest_size_fn"; "s2n_hash_init";
   "s2n_hash_update"; "s2n_hash_digest"; "s2n_ensure_memmove_trace";
   "s2n_hmac_reset"; "s2n_evp_hash_init"; "s2n_evp_hash_update";
   "s2n_evp_hash_digest"; "s2n_evp_hash_copy"; "data_s2n_evp_hash";
   "s2n_hash__init"; "s2n_hash__update"; "s2n_hash__digest";
   "s2n_hash__copy"; "data_s2n_evp_mds"; "got_EVP_DigestInit_ex";
   "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_size";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF";
   "got_EVP_MD_CTX_copy_ex"; "got_memmove"; "S2N_ERR_NULL";
   "S2N_ERR_HMAC_INVALID_ALGORITHM"; "S2N_ERR_HASH_INVALID_ALGORITHM";
   "S2N_ERR_HASH_INIT_FAILED"; "S2N_ERR_HASH_UPDATE_FAILED";
   "S2N_ERR_HASH_DIGEST_FAILED"; "S2N_ERR_HASH_COPY_FAILED";
   "s2n_hmac_state__xor_pad"; "s2n_hmac_state__digest_pad"];;

let S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st alg key klen kb ictx ikctx octx okctx mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga
   dif mdf duf szf fnf xff cpf mmf sk ka kl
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
     ~(val alg = 7) /\ ~(val alg = 8) /\
     (~(val alg = 0) /\ val alg <= 6
      ==> HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 208)),sk + 208))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 208)),sk + 208;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
          ALL (nonoverlapping (key,val klen))
           [word_sub stackpointer (word(sk + 208)),sk + 208;
            tlsb,libs2n_tls_size; ka,kl; st,432; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read W1 s = alg /\ read X2 s = key /\
               read W3 s = klen /\
               (~(st = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx
                      s) /\
               read (memory :> bytelist(key,val klen)) s = kb /\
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
               (if st = word 0 then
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
                else if ~(val alg = 0) /\ mds(val alg) = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_INVALID_ALGORITHM /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m'
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx
                          octx okctx (val alg) kb [] s /\
                        read (memory :> bytes(word_add st (word 240),128)) s =
                        0 /\
                        s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                          m') \/
                  (~(val alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   (read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_INIT_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_UPDATE_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_DIGEST_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_COPY_FAILED) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                          okctx s /\
                        s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                          m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 208)),
                                      sk + 208);
                      memory :> bytes(st,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
