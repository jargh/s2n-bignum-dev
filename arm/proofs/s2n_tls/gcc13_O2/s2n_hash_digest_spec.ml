(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_digest(state, out, size) in the image, for the struct            *)
(* s2n_hash_state at st that is consistent with (s2n_hash_state_gcc13_O2 of  *)
(* s2n_hash_new_spec.ml) the algorithm alg, the bytes bs and the flag ready, *)
(* with the AWS-LC context ctx, and the output of size (32-bit) bytes at     *)
(* out:                                                                      *)
(*                                                                           *)
(*  - if st is NULL, the error S2N_ERR_NULL is reported; if size is not 0    *)
(*    and out is NULL, the error S2N_ERR_PRECONDITION_VIOLATION; if the      *)
(*    state is not ready for input, the error S2N_ERR_HASH_NOT_READY; the    *)
(*    result is then -1;                                                     *)
(*  - otherwise the digest function of the implementation (s2n_evp_hash, so  *)
(*    s2n_evp_hash_digest; see s2n_evp_hash_digest_spec.ml) writes the       *)
(*    digest H alg bs: S2N_ERR_SAFETY if size is not s2n's length of the     *)
(*    digests of alg; for alg 0 nothing; for the XOF SHAKE256_64 (8) size    *)
(*    bytes, which are H 8 bs if size is HL 8; for the others the HL alg     *)
(*    bytes H alg bs if HL alg is at most size (S2N_ERR_HASH_DIGEST_FAILED   *)
(*    otherwise); the AWS-LC functions may fail with                         *)
(*    S2N_ERR_HASH_DIGEST_FAILED (result -1);                                *)
(*  - on success the flag is_ready_for_input is cleared, the number of bytes *)
(*    absorbed becomes 0 and the result is 0: the state is consistent with   *)
(*    (alg, no bytes, not ready), with the other objects of AWS-LC           *)
(*    unchanged.                                                             *)
(*                                                                           *)
(* The statement has the relocated slot of the digest function in the table  *)
(* data_s2n_evp_hash and the contracts of the AWS-LC functions as            *)
(* preconditions. The function uses 32 bytes of stack for its frame, and     *)
(* s2n_evp_hash_digest 64 + sk below it.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_digest_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_digest"; "s2n_evp_hash_digest"; "data_s2n_evp_hash";
   "s2n_hash__digest"; "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF"; "S2N_ERR_NULL";
   "S2N_ERR_PRECONDITION_VIOLATION"; "S2N_ERR_HASH_NOT_READY";
   "S2N_ERR_SAFETY"; "S2N_ERR_HASH_DIGEST_FAILED"];;

let S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st out size ctx alg ready bs mds (H:num->byte list->byte list) HL m
   pc returnaddress stackpointer tga mdf szf fnf xff sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 96)),sk + 96;
            tlsb,libs2n_tls_size; ea,el; ka,kl]) /\
     (~(size = word 0)
      ==> nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96)
                         (out,val size) /\
          ALL (nonoverlapping (out,val size))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el; ka,kl; st,56])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_digest) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = out /\ read W2 s = size /\
               (~(st = word 0)
                ==> s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs
                      s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if st = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if ~(size = word 0) /\ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_PRECONDITION_VIOLATION /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if ~ready then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_NOT_READY /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if ~(val size = EL alg s2n_hash_digest_sizes_gcc13_O2)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if alg = 0 then
                  read X0 s = word 0 /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx 0 F [] s /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if alg = 8 then
                  (read X0 s = word 0 /\
                   (val size = HL 8
                    ==> LENGTH(H 8 bs) = HL 8 /\
                        read (memory :> bytelist(out,val size)) s = H 8 bs) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx 8 F []
                          s /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_DIGEST_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')
                else if val size < HL alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_DIGEST_FAILED /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else
                  (read X0 s = word 0 /\
                   LENGTH(H alg bs) = HL alg /\
                   read (memory :> bytelist(out,HL alg)) s = H alg bs /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg F []
                          s /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_DIGEST_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(word_add st (word 12),12);
                      memory :> bytes(out,val size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
