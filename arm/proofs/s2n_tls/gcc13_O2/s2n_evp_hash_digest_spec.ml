(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_evp_hash_digest(state, out, size) in the image, the digest function   *)
(* of s2n_evp_hash (the implementation of the hash states that this build    *)
(* uses), for the struct s2n_hash_state at st (with the algorithm alg at     *)
(* s2n_hash_state__alg, offset 8, and the AWS-LC digest context ctx at       *)
(* s2n_hash_state__digest__high_level__evp__ctx, offset 32), the output at   *)
(* out and its 32-bit size:                                                  *)
(*                                                                           *)
(*  - s2n_hash_digest_size gives the length of the digests of alg in s2n's   *)
(*    own table (s2n_hash_digest_sizes_gcc13_O2 of                           *)
(*    s2n_hash_digest_size_spec.ml); if size is not that length the error    *)
(*    S2N_ERR_SAFETY is reported and the result is -1;                       *)
(*  - if alg is 0 (S2N_HASH_NONE), the result is 0 (and size is 0);          *)
(*  - otherwise EVP_MD_CTX_md(ctx) is called through the PLT; for the        *)
(*    context, consistent with the bytes bs under alg, it returns mds alg,   *)
(*    and if that is NULL the error S2N_ERR_NULL is reported and the result  *)
(*    is -1;                                                                 *)
(*  - for the XOF SHAKE256_64 (8), EVP_DigestFinalXOF(ctx, out, size) is     *)
(*    called: if it returns 1 the result is 0 and size bytes are written at  *)
(*    out, which are the digest H 8 bs if size is its length HL 8; otherwise *)
(*    the error S2N_ERR_HASH_DIGEST_FAILED is reported and the result is -1; *)
(*  - otherwise EVP_MD_CTX_size(ctx) gives the length HL alg of the digest:  *)
(*    if it is above size the error S2N_ERR_HASH_DIGEST_FAILED is reported   *)
(*    and the result is -1; otherwise EVP_DigestFinal_ex(ctx, out, &size) is *)
(*    called (with a copy of size in the frame): if it returns 1 the result  *)
(*    is 0 and the HL alg bytes at out are the digest H alg bs; otherwise    *)
(*    the error S2N_ERR_HASH_DIGEST_FAILED is reported and the result is -1. *)
(*                                                                           *)
(* After a digest the context still has the initial relation (it cannot      *)
(* absorb more bytes in AWS-LC), and the other objects of AWS-LC are         *)
(* unchanged. The contracts of the AWS-LC functions in crypto_contracts.ml   *)
(* are hypotheses. The function uses 48 bytes of stack for its frame, 16     *)
(* more for s2n_hash_digest_size, and the AWS-LC functions sk bytes below    *)
(* its frame.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_evp_hash_digest"; "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"; "S2N_ERR_HASH_DIGEST_FAILED"];;

let S2N_EVP_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st out size alg ctx bs mds (H:num->byte list->byte list) HL m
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
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 64)),sk + 64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (st,56) (word_sub stackpointer (word(sk + 64)),sk + 64) /\
     alg <= 8 /\ mdr m ctx 0 [] /\
     (~(alg = 0)
      ==> mdr m ctx alg bs /\
          nonoverlapping (word_sub stackpointer (word(sk + 64)),sk + 64)
                         (out,val size) /\
          ALL (nonoverlapping (out,val size))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_evp_hash_digest) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = out /\ read W2 s = size /\
               read (memory :> bytes32(word_add st (word 8))) s = word alg /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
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
               (if ~(val size = EL alg s2n_hash_digest_sizes_gcc13_O2) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if alg = 0 then
                  read X0 s = word 0 /\ read (memory :> bytes(ka,kl)) s = m
                else if mds alg = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if alg = 8 then
                  (read X0 s = word 0 /\
                   (val size = HL 8
                    ==> LENGTH(H 8 bs) = HL 8 /\
                        read (memory :> bytelist(out,val size)) s = H 8 bs) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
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
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_DIGEST_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 64)),
                                      sk + 64);
                      memory :> bytes(out,val size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EVP_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EVP_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
