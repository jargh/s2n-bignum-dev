(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_evp_hash_init(state, alg) in the image, the init function of          *)
(* s2n_evp_hash (the implementation of the hash states that this build       *)
(* uses), for the struct s2n_hash_state at st, with ctx its AWS-LC digest    *)
(* context (the pointer at s2n_hash_state__digest__high_level__evp__ctx,     *)
(* offset 32), and the 32-bit s2n_hash_algorithm alg:                        *)
(*                                                                           *)
(*  - if ctx is NULL, the error S2N_ERR_NULL is reported and the result is   *)
(*    -1;                                                                    *)
(*  - if alg is 0 (S2N_HASH_NONE), the result is 0;                          *)
(*  - otherwise the object md of the algorithm is taken from the table       *)
(*    data_s2n_evp_mds, as s2n_hash_alg_to_evp_md (inlined) does it (see     *)
(*    s2n_hash_alg_to_evp_md_spec.ml): for alg above 8 the error             *)
(*    S2N_ERR_SAFETY is reported and md is NULL; if md is NULL the error     *)
(*    S2N_ERR_HASH_INVALID_ALGORITHM is reported and the result is -1;       *)
(*  - otherwise EVP_DigestInit_ex(ctx, md, NULL) is called through the PLT   *)
(*    (with the contract of crypto_contracts.ml as a hypothesis): if it      *)
(*    returns 1 the result is 0 and the context is consistent with having    *)
(*    absorbed no bytes under alg, and is still a context (the other objects *)
(*    of AWS-LC are unchanged); otherwise the error S2N_ERR_HASH_INIT_FAILED *)
(*    is reported and the result is -1.                                      *)
(*                                                                           *)
(* The table has the contents s2n_evp_mds_gcc13_O2 mds of                    *)
(* s2n_hash_alg_to_evp_md_spec.ml. The function uses 16 bytes of stack for   *)
(* its frame, and EVP_DigestInit_ex sk bytes below it.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_alg_to_evp_md_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_evp_hash_init"; "got_EVP_DigestInit_ex"; "data_s2n_evp_mds";
   "S2N_ERR_NULL"; "S2N_ERR_HASH_INVALID_ALGORITHM";
   "S2N_ERR_HASH_INIT_FAILED"];;

let S2N_EVP_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st alg ctx mds m pc returnaddress stackpointer tga dif sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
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
     (~(ctx = word 0) ==> mdr m ctx 0 [])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_evp_hash_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read W1 s = alg /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if ctx = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if val alg = 0 then
                  read X0 s = word 0 /\ read (memory :> bytes(ka,kl)) s = m
                else if 8 < val alg \/ mds(val alg) = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_INVALID_ALGORITHM /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx (val alg) [] /\ mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_INIT_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 16)),
                                      sk + 16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EVP_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EVP_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
