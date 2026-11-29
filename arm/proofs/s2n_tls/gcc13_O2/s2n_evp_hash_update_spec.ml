(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_evp_hash_update(state, data, size) in the image, the update function  *)
(* of s2n_evp_hash (the implementation of the hash states that this build    *)
(* uses), for the struct s2n_hash_state at st (with the algorithm alg at     *)
(* s2n_hash_state__alg, offset 8, and the AWS-LC digest context ctx at       *)
(* s2n_hash_state__digest__high_level__evp__ctx, offset 32), the size bytes  *)
(* d at data and the 32-bit size:                                            *)
(*                                                                           *)
(*  - if alg is 0 (S2N_HASH_NONE), the result is 0;                          *)
(*  - otherwise EVP_MD_CTX_md(ctx) is called through the PLT; for the        *)
(*    context, consistent with the bytes bs under alg, it returns mds alg,   *)
(*    and if that is NULL the error S2N_ERR_NULL is reported and the result  *)
(*    is -1;                                                                 *)
(*  - otherwise EVP_DigestUpdate(ctx, data, size) is called: if it returns   *)
(*    1, the result is 0 and the context, which was consistent with bs, is   *)
(*    consistent with APPEND bs d, and is still a context (the other objects *)
(*    of AWS-LC are unchanged); otherwise the error                          *)
(*    S2N_ERR_HASH_UPDATE_FAILED is reported and the result is -1.           *)
(*                                                                           *)
(* The contracts of the two AWS-LC functions in crypto_contracts.ml are      *)
(* hypotheses. The function uses 48 bytes of stack for its frame, and the    *)
(* AWS-LC functions sk bytes below it.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_evp_hash_update"; "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate";
   "S2N_ERR_NULL"; "S2N_ERR_HASH_UPDATE_FAILED"];;

let S2N_EVP_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st data size d alg ctx bs mds m pc returnaddress stackpointer
   tga mdf duf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (st,56) (word_sub stackpointer (word(sk + 48)),sk + 48) /\
     alg <= 8 /\ mdr m ctx 0 [] /\
     (~(alg = 0)
      ==> mdr m ctx alg bs /\
          nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48)
                         (data,val size) /\
          nonoverlapping (data,val size) (ka,kl))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_evp_hash_update) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = data /\ read W2 s = size /\
               read (memory :> bytes32(word_add st (word 8))) s = word alg /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
               read (memory :> bytelist(data,val size)) s = d /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if alg = 0 then
                  read X0 s = word 0 /\ read (memory :> bytes(ka,kl)) s = m
                else if mds alg = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx alg (APPEND bs d) /\ mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_UPDATE_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EVP_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EVP_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
