(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_free(state) in the image, for the struct s2n_hmac_state at st    *)
(* whose four hash states have the implementation s2n_evp_hash and the       *)
(* AWS-LC contexts ictx, ikctx, octx and okctx (s2n_hmac_ctxs_gcc13_O2 of    *)
(* s2n_hmac_new_spec.ml, as after s2n_hmac_new, s2n_hmac_init and the other  *)
(* HMAC functions):                                                          *)
(*                                                                           *)
(*  - for a NULL st the result is 0 at once;                                 *)
(*  - otherwise s2n_hash_free (see s2n_hash_free_spec.ml) frees each of the  *)
(*    four hash states in turn, which frees its context with EVP_MD_CTX_free *)
(*    and sets the pointer to the context, the algorithm, the flag           *)
(*    is_ready_for_input and the number of bytes absorbed to 0 (the result   *)
(*    would be -1 at once for a hash state with no implementation); the      *)
(*    result is 0, the pointers to the contexts are NULL, and only the four  *)
(*    contexts of AWS-LC's objects changed (s2n_hmac_frame; each is gone     *)
(*    after its own call, but the frames of AWS-LC do not say that a freed   *)
(*    context stays without relations over the later calls).                 *)
(*                                                                           *)
(* The statement has the relocated slot of the free function in the table    *)
(* data_s2n_evp_hash and the contract of EVP_MD_CTX_free as preconditions.   *)
(* The function uses 32 bytes of stack for its frame, and s2n_hash_free      *)
(* 64 + sk below it.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_free"; "s2n_hash_free"; "s2n_evp_hash_free";
   "data_s2n_evp_hash"; "s2n_hash__free"; "got_EVP_MD_CTX_free"];;

let S2N_HMAC_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st ictx ikctx octx okctx m pc returnaddress stackpointer tga fcf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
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
      ==> ALL (nonoverlapping (st,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 96)),sk + 96;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               (~(st = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx
                      s) /\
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
               read X0 s = word 0 /\
               (~(st = word 0)
                ==> read (memory :> bytes64(word_add st (word 48))) s =
                    word 0 /\
                    read (memory :> bytes64(word_add st (word 104))) s =
                    word 0 /\
                    read (memory :> bytes64(word_add st (word 160))) s =
                    word 0 /\
                    read (memory :> bytes64(word_add st (word 216))) s =
                    word 0 /\
                    ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                           m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(word_add st (word 24),200);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
