(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_init(state, alg) in the image, for the struct s2n_hash_state at  *)
(* st and the 32-bit s2n_hash_algorithm alg:                                 *)
(*                                                                           *)
(*  - if st is NULL, the error S2N_ERR_NULL is reported and the result is    *)
(*    -1; if alg is above 8, the error S2N_ERR_HASH_INVALID_ALGORITHM is     *)
(*    reported and the result is -1;                                         *)
(*  - otherwise the init function of the implementation of the state is      *)
(*    called through its table (the implementation is s2n_evp_hash, so this  *)
(*    is s2n_evp_hash_init; see s2n_evp_hash_init_spec.ml): for alg 0 it     *)
(*    succeeds at once; if the object mds alg of the algorithm is NULL the   *)
(*    error S2N_ERR_HASH_INVALID_ALGORITHM is reported; otherwise            *)
(*    EVP_DigestInit_ex sets the algorithm of the AWS-LC context ctx of the  *)
(*    state, or fails with S2N_ERR_HASH_INIT_FAILED. On failure the result   *)
(*    is -1;                                                                 *)
(*  - on success the algorithm of the state becomes alg, the flag            *)
(*    is_ready_for_input is set, the number of bytes absorbed becomes 0, and *)
(*    the result is 0: the state is consistent with (alg, no bytes, ready)   *)
(*    (s2n_hash_state_gcc13_O2 of s2n_hash_new_spec.ml), with the other      *)
(*    objects of AWS-LC unchanged.                                           *)
(*                                                                           *)
(* The state must have the implementation s2n_evp_hash and an AWS-LC context *)
(* with the initial relation (as after s2n_hash_new); its other fields may   *)
(* be anything. The statement has the relocated slot of the init function in *)
(* the table data_s2n_evp_hash, the table data_s2n_evp_mds (as in            *)
(* s2n_hash_alg_to_evp_md_spec.ml) and the contract of EVP_DigestInit_ex as  *)
(* preconditions. The function uses 32 bytes of stack for its frame, and     *)
(* s2n_evp_hash_init 16 + sk below it.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_init"; "s2n_evp_hash_init"; "data_s2n_evp_hash";
   "s2n_hash__init"; "data_s2n_evp_mds"; "got_EVP_DigestInit_ex";
   "S2N_ERR_NULL"; "S2N_ERR_HASH_INVALID_ALGORITHM";
   "S2N_ERR_HASH_INIT_FAILED"];;

let S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st alg ctx mds m pc returnaddress stackpointer tga dif sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 48)),sk + 48;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          ~(ctx = word 0) /\ mdr m ctx 0 [])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read W1 s = alg /\
               (~(st = word 0)
                ==> read (memory :> bytes64 st) s =
                    word(pc + data_s2n_evp_hash) /\
                    read (memory :> bytes64(word_add st (word 32))) s = ctx) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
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
                else if 8 < val alg \/
                        ~(val alg = 0) /\ mds(val alg) = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_INVALID_ALGORITHM /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx (val alg)
                          T [] s /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (~(val alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_INIT_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(word_add st (word 8),16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
