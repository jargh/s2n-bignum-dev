(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_evp_hash_new(state) in the image, the alloc function of s2n_evp_hash  *)
(* (the implementation of the hash states that this build uses), for the     *)
(* struct s2n_hash_state at st: the AWS-LC digest context r that             *)
(* EVP_MD_CTX_new returns (called through the PLT, with the contract of      *)
(* crypto_contracts.ml as a hypothesis) is stored in the state as its        *)
(* context (the pointer at s2n_hash_state__digest__high_level__evp__ctx,     *)
(* offset 32). If r is NULL the error S2N_ERR_NULL is reported and the       *)
(* result is -1; otherwise the result is 0, r is a new context (no relation  *)
(* held there before) with the initial relation, and the other objects of    *)
(* AWS-LC are unchanged. The function uses 32 bytes of stack for its frame,  *)
(* and EVP_MD_CTX_new sk bytes below it.                                     *)
(*                                                                           *)
(* The layout of struct s2n_hash_state and of struct s2n_hash (the table of  *)
(* the functions of an implementation), which offsets.ml does not have, is   *)
(* installed here (from gen_offsets.py with the structures added and unions  *)
(* followed); the specifications of the other hash functions use it.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_hash_state (56 bytes: the implementation, the    *)
(* algorithm, the flag is_ready_for_input, the number of bytes absorbed and  *)
(* the union of the digest contexts) and of struct s2n_hash (seven function  *)
(* pointers).                                                                *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_hash_state_size",56;
  "s2n_hash_state__hash_impl",0;
  "s2n_hash_state__hash_impl_size",8;
  "s2n_hash_state__alg",8;
  "s2n_hash_state__alg_size",4;
  "s2n_hash_state__is_ready_for_input",12;
  "s2n_hash_state__is_ready_for_input_size",1;
  "s2n_hash_state__currently_in_hash",16;
  "s2n_hash_state__currently_in_hash_size",8;
  "s2n_hash_state__digest",24;
  "s2n_hash_state__digest_size",32;
  "s2n_hash_state__digest__high_level",24;
  "s2n_hash_state__digest__high_level_size",32;
  "s2n_hash_state__digest__high_level__evp",24;
  "s2n_hash_state__digest__high_level__evp_size",16;
  "s2n_hash_state__digest__high_level__evp__md",24;
  "s2n_hash_state__digest__high_level__evp__md_size",8;
  "s2n_hash_state__digest__high_level__evp__ctx",32;
  "s2n_hash_state__digest__high_level__evp__ctx_size",8;
  "s2n_hash_state__digest__high_level__evp_md5_secondary",40;
  "s2n_hash_state__digest__high_level__evp_md5_secondary_size",16;
  "s2n_hash_state__digest__high_level__evp_md5_secondary__md",40;
  "s2n_hash_state__digest__high_level__evp_md5_secondary__md_size",8;
  "s2n_hash_state__digest__high_level__evp_md5_secondary__ctx",48;
  "s2n_hash_state__digest__high_level__evp_md5_secondary__ctx_size",8;
  "s2n_hash_size",56;
  "s2n_hash__alloc",0;
  "s2n_hash__alloc_size",8;
  "s2n_hash__init",8;
  "s2n_hash__init_size",8;
  "s2n_hash__update",16;
  "s2n_hash__update_size",8;
  "s2n_hash__digest",24;
  "s2n_hash__digest_size",8;
  "s2n_hash__copy",32;
  "s2n_hash__copy_size",8;
  "s2n_hash__reset",40;
  "s2n_hash__reset_size",8;
  "s2n_hash__free",48;
  "s2n_hash__free_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_evp_hash_new"; "got_EVP_MD_CTX_new"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st m pc returnaddress stackpointer tga nwf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (st,56))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 32)),sk + 32;
          tlsb,libs2n_tls_size; ea,el; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_evp_hash_new) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?r m'. read (memory :> bytes64(word_add st (word 32))) s = r /\
                      read (memory :> bytes(ka,kl)) s = m' /\
                      (if r = word 0 then
                         read X0 s = word 0xffffffff /\
                         read (memory :> bytes32
                                (word_add tlsb (word tls_s2n_errno))) s =
                         word S2N_ERR_NULL /\
                         evp_md_ctx_frame mdr ko m r m'
                       else
                         read X0 s = word 0 /\
                         (!a bs. ~mdr m r a bs) /\ mdr m' r 0 [] /\
                         evp_md_ctx_frame mdr ko m r m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32);
                      memory :> bytes(word_add st (word 32),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EVP_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EVP_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
