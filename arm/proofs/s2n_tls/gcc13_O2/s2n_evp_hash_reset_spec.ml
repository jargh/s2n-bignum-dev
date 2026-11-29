(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_evp_hash_reset(state) in the image, the reset of s2n_evp_hash (the    *)
(* implementation of the hash states that this build uses), for the struct   *)
(* s2n_hash_state at st: EVP_MD_CTX_reset(ctx) is called through the PLT for *)
(* the AWS-LC digest context ctx of the state (the pointer at                *)
(* s2n_hash_state__digest__high_level__evp__ctx, offset 32), for which the   *)
(* contract of crypto_contracts.ml is a hypothesis. If it returns 1 the      *)
(* result is 0 (the context has the initial relation, the other objects of   *)
(* AWS-LC are unchanged); otherwise the error S2N_ERR_HASH_WIPE_FAILED is    *)
(* reported and the result is -1. The function uses 16 bytes of stack for    *)
(* its frame, and EVP_MD_CTX_reset sk bytes below it.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_evp_hash_reset"; "got_EVP_MD_CTX_reset"; "S2N_ERR_HASH_WIPE_FAILED"];;

let S2N_EVP_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st ctx m pc returnaddress stackpointer tga rsf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_reset_contract rsf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 16)),sk + 16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (st,56) (word_sub stackpointer (word(sk + 16)),sk + 16) /\
     mdr m ctx 0 []
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_evp_hash_reset) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ((read X0 s = word 0 /\
                 ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      mdr m' ctx 0 [] /\
                      evp_md_ctx_frame mdr ko m ctx m') \/
                (read X0 s = word 0xffffffff /\
                 read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                      s = word S2N_ERR_HASH_WIPE_FAILED /\
                 ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      mdr m' ctx 0 [] /\
                      evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 16)),
                                      sk + 16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EVP_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EVP_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
