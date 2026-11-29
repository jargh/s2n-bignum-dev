(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_evp_hash_free(state) in the image, the free function of s2n_evp_hash  *)
(* (the implementation of the hash states that this build uses), for the     *)
(* struct s2n_hash_state at st: EVP_MD_CTX_free(ctx) is called through the   *)
(* PLT for the AWS-LC digest context ctx of the state (the pointer at        *)
(* s2n_hash_state__digest__high_level__evp__ctx, offset 32, a context or     *)
(* NULL), with the contract of crypto_contracts.ml as a hypothesis; the      *)
(* pointer is then set to NULL and the result is 0. The context is gone (no  *)
(* relation holds there) and the other objects of AWS-LC are unchanged. The  *)
(* function uses 32 bytes of stack for its frame, and EVP_MD_CTX_free sk     *)
(* bytes below it.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_evp_hash_free"; "got_EVP_MD_CTX_free"];;

let S2N_EVP_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st ctx m pc returnaddress stackpointer fcf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (st,56))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 32)),sk + 32; ea,el; ka,kl] /\
     (ctx = word 0 \/ mdr m ctx 0 [])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_evp_hash_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64(word_add st (word 32))) s = word 0 /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    (~(ctx = word 0) ==> !a bs. ~mdr m' ctx a bs) /\
                    evp_md_ctx_frame mdr ko m ctx m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32);
                      memory :> bytes(word_add st (word 32),8);
                      memory :> bytes(ka,kl)])`;;

let S2N_EVP_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EVP_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
