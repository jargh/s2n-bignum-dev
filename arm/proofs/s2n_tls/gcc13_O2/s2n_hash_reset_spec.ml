(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_reset(state) in the image, for the struct s2n_hash_state at st   *)
(* that is consistent with (s2n_hash_state_gcc13_O2 of s2n_hash_new_spec.ml) *)
(* the algorithm alg, the bytes bs and the flag ready, with the AWS-LC       *)
(* context ctx:                                                              *)
(*                                                                           *)
(*  - if st is NULL the error S2N_ERR_NULL is reported and the result is -1; *)
(*  - otherwise the reset function of the implementation (s2n_evp_hash, so   *)
(*    s2n_evp_hash_reset; see s2n_evp_hash_reset_spec.ml) resets the context *)
(*    with EVP_MD_CTX_reset, or fails with S2N_ERR_HASH_WIPE_FAILED (result  *)
(*    -1); then s2n_hash_init(state, alg) (see s2n_hash_init_spec.ml) sets   *)
(*    the context up again for alg: if the object mds alg of a nonzero alg   *)
(*    is NULL the error S2N_ERR_HASH_INVALID_ALGORITHM is reported, and      *)
(*    EVP_DigestInit_ex may fail with S2N_ERR_HASH_INIT_FAILED (result -1);  *)
(*  - on success the result is 0 and the state is consistent with (alg, no   *)
(*    bytes, ready), with the other objects of AWS-LC unchanged.             *)
(*                                                                           *)
(* The statement has the relocated slots of the reset and init functions in  *)
(* the table data_s2n_evp_hash, the table data_s2n_evp_mds (as in            *)
(* s2n_hash_alg_to_evp_md_spec.ml) and the contracts of EVP_MD_CTX_reset and *)
(* EVP_DigestInit_ex as preconditions. The function uses 32 bytes of stack   *)
(* for its frame, and its callees 48 + sk below it.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_reset_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_reset"; "s2n_evp_hash_reset"; "s2n_evp_hash_init";
   "data_s2n_evp_hash"; "s2n_hash__reset"; "s2n_hash__init";
   "data_s2n_evp_mds"; "got_EVP_MD_CTX_reset"; "got_EVP_DigestInit_ex";
   "S2N_ERR_NULL"; "S2N_ERR_HASH_WIPE_FAILED";
   "S2N_ERR_HASH_INVALID_ALGORITHM"; "S2N_ERR_HASH_INIT_FAILED"];;

let S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st ctx alg ready bs mds m pc returnaddress stackpointer tga rsf dif sk
   ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_reset_contract rsf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 80)),sk + 80;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_reset) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               (~(st = word 0)
                ==> s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs
                      s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
               word(pc + s2n_evp_hash_reset) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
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
                else if ~(alg = 0) /\ mds alg = word 0 then
                  read X0 s = word 0xffffffff /\
                  (read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_WIPE_FAILED \/
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_INVALID_ALGORITHM) /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg T []
                          s /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (read X0 s = word 0xffffffff /\
                   (read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_WIPE_FAILED \/
                    ~(alg = 0) /\
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_INIT_FAILED) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80);
                      memory :> bytes(word_add st (word 8),16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
