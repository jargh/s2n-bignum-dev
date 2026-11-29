(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_free(state) in the image, for the struct s2n_hash_state at st,   *)
(* with impl its implementation (at s2n_hash_state__hash_impl) and ctx its   *)
(* AWS-LC digest context (at s2n_hash_state__digest__high_level__evp__ctx):  *)
(*                                                                           *)
(*  - if st is NULL the result is 0;                                         *)
(*  - if impl is NULL (a state that s2n_hash_new never set up) the error     *)
(*    S2N_ERR_NULL is reported and the result is -1;                         *)
(*  - otherwise impl is s2n_evp_hash and its free function s2n_evp_hash_free *)
(*    (see s2n_evp_hash_free_spec.ml) frees the context (a context or NULL)  *)
(*    with EVP_MD_CTX_free and sets the pointer to NULL; then the algorithm, *)
(*    the flag is_ready_for_input and the number of bytes absorbed become 0  *)
(*    and the result is 0. The context is gone (no relation holds there) and *)
(*    the other objects of AWS-LC are unchanged.                             *)
(*                                                                           *)
(* The statement has the relocated slot of the free function in the table    *)
(* data_s2n_evp_hash and the contract of EVP_MD_CTX_free as preconditions.   *)
(* The function uses 32 bytes of stack for its frame, and s2n_evp_hash_free  *)
(* 32 + sk below it.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_free"; "s2n_evp_hash_free"; "data_s2n_evp_hash";
   "s2n_hash__free"; "got_EVP_MD_CTX_free"; "S2N_ERR_NULL"];;

let S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st impl ctx m pc returnaddress stackpointer tga fcf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 64)),sk + 64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 64)),sk + 64;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          (impl = word 0 \/ impl = word(pc + data_s2n_evp_hash)) /\
          (ctx = word 0 \/ mdr m ctx 0 []))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               (~(st = word 0)
                ==> read (memory :> bytes64 st) s = impl /\
                    read (memory :> bytes64(word_add st (word 32))) s = ctx) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if st = word 0 then read X0 s = word 0
                else if impl = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add st (word 8))) s = word 0 /\
                  read (memory :> bytes8(word_add st (word 12))) s = word 0 /\
                  read (memory :> bytes64(word_add st (word 16))) s = word 0 /\
                  read (memory :> bytes64(word_add st (word 32))) s = word 0 /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (~(ctx = word 0) ==> !a bs. ~mdr m' ctx a bs) /\
                       evp_md_ctx_frame mdr ko m ctx m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 64)),
                                      sk + 64);
                      memory :> bytes(word_add st (word 8),32);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
