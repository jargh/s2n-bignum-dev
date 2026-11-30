(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_keys_free(keys) in the image frees the struct s2n_tls13_keys at *)
(* keys (see s2n_tls13_keys_init_spec.ml): if keys is NULL the error         *)
(* S2N_ERR_NULL is reported and the result is -1; otherwise it frees the     *)
(* HMAC state of the keys (at 160) with s2n_hmac_free and returns 0 if that  *)
(* succeeds and -1 otherwise.                                                *)
(*                                                                           *)
(* The statement is for keys whose four hash states have the implementations *)
(* i0, i1, i2, i3 and the contexts c0, c1, c2, c3 as s2n_tls13_keys_init     *)
(* leaves them on every outcome (s2n_tls13_keys_hstate_gcc13_O2: each        *)
(* implementation NULL or s2n_evp_hash, each context NULL or a context of    *)
(* AWS-LC, and the contexts that are not NULL different). s2n_hmac_free      *)
(* frees the four hash states in turn with s2n_hash_free (see                *)
(* s2n_hash_free_spec.ml), which frees the context (NULL or not) with        *)
(* EVP_MD_CTX_free and sets the pointer to it to NULL for a state with an    *)
(* implementation, and fails with S2N_ERR_NULL for a state without one,      *)
(* where s2n_hmac_free stops. So the result is 0 if the four states have     *)
(* implementations (after s2n_tls13_keys_init succeeded), and then the four  *)
(* pointers to the contexts are NULL, and -1 otherwise (with S2N_ERR_NULL);  *)
(* in every case only the four contexts of AWS-LC's objects change           *)
(* (s2n_hmac_frame of s2n_hmac_new_spec.ml).                                 *)
(*                                                                           *)
(* The statement of s2n_hmac_free_spec.ml is for hash states that all have   *)
(* implementations and contexts (as after s2n_hmac_new succeeded), so this   *)
(* file also has a statement of s2n_hmac_free for the hash states above,     *)
(* S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2 (proved in the proof file from the      *)
(* theorem of s2n_hash_free), for an HMAC state st with those hash states at *)
(* 16, 72, 128 and 184. Both statements have the relocated slot of the free  *)
(* function in the table data_s2n_evp_hash and the contract of               *)
(* EVP_MD_CTX_free as preconditions. The frame of s2n_tls13_keys_free is     *)
(* conditional (for NULL keys only the stack and the thread-local block are  *)
(* written). It uses 16 bytes of stack for its frame, s2n_hmac_free 32 below *)
(* it, and s2n_hash_free 64 + sk below that.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_keys_free"; "s2n_hmac_free"; "s2n_hash_free";
   "s2n_evp_hash_free"; "data_s2n_evp_hash"; "s2n_hash__free";
   "got_EVP_MD_CTX_free"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* s2n_hmac_free for hash states as s2n_tls13_keys_init leaves them.         *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2_STMT =
 `!st i0 i1 i2 i3 c0 c1 c2 c3 m pc returnaddress stackpointer tga fcf sk ka
   kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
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
                ==> s2n_tls13_keys_hstate_gcc13_O2 pc mdr m
                      (word_add st (word 16)) i0 c0 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m
                      (word_add st (word 72)) i1 c1 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m
                      (word_add st (word 128)) i2 c2 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m
                      (word_add st (word 184)) i3 c3 s /\
                    s2n_tls13_keys_distinct_gcc13_O2 [c0; c1; c2; c3]) /\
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
                else
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_frame mdr ko m [c0; c1; c2; c3] m') /\
                  (if ALL (\i. ~(i = word 0)) [i0; i1; i2; i3]
                   then read X0 s = word 0 /\
                        read (memory :> bytes64(word_add st (word 48))) s =
                        word 0 /\
                        read (memory :> bytes64(word_add st (word 104))) s =
                        word 0 /\
                        read (memory :> bytes64(word_add st (word 160))) s =
                        word 0 /\
                        read (memory :> bytes64(word_add st (word 216))) s =
                        word 0
                   else read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(word_add st (word 24),200);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2 =
  assume_spec S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!keys i0 i1 i2 i3 c0 c1 c2 c3 m pc returnaddress stackpointer tga fcf sk
   ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(keys = word 0)
      ==> ALL (nonoverlapping (keys,592))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 112)),sk + 112;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_keys_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = keys /\
               (~(keys = word 0)
                ==> s2n_tls13_keys_hstate_gcc13_O2 pc mdr m
                      (word_add keys (word 176)) i0 c0 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m
                      (word_add keys (word 232)) i1 c1 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m
                      (word_add keys (word 288)) i2 c2 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m
                      (word_add keys (word 344)) i3 c3 s /\
                    s2n_tls13_keys_distinct_gcc13_O2 [c0; c1; c2; c3]) /\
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
               (if keys = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_frame mdr ko m [c0; c1; c2; c3] m') /\
                  (if ALL (\i. ~(i = word 0)) [i0; i1; i2; i3]
                   then read X0 s = word 0 /\
                        read (memory :> bytes64(word_add keys (word 208))) s =
                        word 0 /\
                        read (memory :> bytes64(word_add keys (word 264))) s =
                        word 0 /\
                        read (memory :> bytes64(word_add keys (word 320))) s =
                        word 0 /\
                        read (memory :> bytes64(word_add keys (word 376))) s =
                        word 0
                   else read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           (if keys = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add keys (word 184),200);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
