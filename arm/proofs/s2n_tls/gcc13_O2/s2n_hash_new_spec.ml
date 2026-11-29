(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_new(state) in the image, for the struct s2n_hash_state at st: if *)
(* st is NULL the error S2N_ERR_NULL is reported and the result is -1.       *)
(* Otherwise the implementation of the state (the pointer at                 *)
(* s2n_hash_state__hash_impl) becomes s2n_evp_hash, the table                *)
(* data_s2n_evp_hash, the only implementation in this build, and the AWS-LC  *)
(* digest context r that EVP_MD_CTX_new returns (called through the PLT,     *)
(* with the contract of crypto_contracts.ml as a hypothesis, as              *)
(* s2n_evp_hash_new, inlined, does it) is stored as the context of the state *)
(* (at s2n_hash_state__digest__high_level__evp__ctx). If r is NULL the error *)
(* S2N_ERR_NULL is reported and the result is -1; otherwise the flag         *)
(* is_ready_for_input is cleared, the algorithm becomes 0 (S2N_HASH_NONE),   *)
(* the number of bytes absorbed (currently_in_hash) becomes 0, and the       *)
(* result is 0: the state is consistent with the algorithm 0, no bytes and   *)
(* not ready, with the new context r (s2n_hash_state_gcc13_O2 below), where  *)
(* no relation held before. The function uses 32 bytes of stack for its      *)
(* frame, and EVP_MD_CTX_new sk bytes below it.                              *)
(*                                                                           *)
(* The representation of a hash state, s2n_hash_state_gcc13_O2 pc mds mdr m  *)
(* st ctx alg ready bs s, for the AWS-LC region with contents m and its      *)
(* relation of digest contexts mdr (crypto_contracts.ml), says that in the   *)
(* state s the struct at st (56 bytes: the implementation at 0, the 32-bit   *)
(* algorithm at 8, the flag is_ready_for_input in the byte at 12, the 64-bit *)
(* number of bytes absorbed at 16, the union of the digest contexts at 24,   *)
(* with the AWS-LC context at 32) has the implementation s2n_evp_hash, the   *)
(* algorithm alg (at most 8), the flag ready, the number LENGTH bs and the   *)
(* context ctx, a context of AWS-LC (not NULL, with the initial relation),   *)
(* and that if the state is ready and has an algorithm (not 0) the context   *)
(* is consistent with having absorbed the bytes bs under that algorithm, and *)
(* the object mds alg of the algorithm is not NULL (as s2n_hash_init checks  *)
(* it); the state is then consistent with (alg, bs, ready). For the          *)
(* algorithm 0 the state absorbs bytes without a context (s2n_evp_hash       *)
(* ignores it).                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_new"; "data_s2n_evp_hash"; "got_EVP_MD_CTX_new";
   "S2N_ERR_NULL"; "s2n_hash_state__hash_impl"; "s2n_hash_state__alg";
   "s2n_hash_state__is_ready_for_input";
   "s2n_hash_state__currently_in_hash";
   "s2n_hash_state__digest__high_level__evp__ctx"];;

(* ------------------------------------------------------------------------- *)
(* The representation of a hash state (the offsets are those of the fields   *)
(* named above).                                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_hash_state_gcc13_O2 = new_definition
 `s2n_hash_state_gcc13_O2 (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (m:num) (st:int64)
     (ctx:int64) (alg:num) (ready:bool) (bs:byte list) (s:armstate) <=>
    read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
    read (memory :> bytes32(word_add st (word 8))) s = word alg /\
    read (memory :> bytes8(word_add st (word 12))) s =
    (if ready then word 1 else word 0) /\
    read (memory :> bytes64(word_add st (word 16))) s = word(LENGTH bs) /\
    read (memory :> bytes64(word_add st (word 32))) s = ctx /\
    alg <= 8 /\ LENGTH bs < 2 EXP 64 /\ ~(ctx = word 0) /\
    (if ready /\ ~(alg = 0)
     then mdr m ctx alg bs /\ ~(mds alg = word 0) /\ mdr m ctx 0 []
     else mdr m ctx 0 [])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st mds m pc returnaddress stackpointer tga nwf sk ka kl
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
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 32)),sk + 32;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_new) /\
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
               (if st = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_md_ctx_frame mdr ko m (word 0) m'
                else
                  read (memory :> bytes64 st) s =
                  word(pc + data_s2n_evp_hash) /\
                  ?r m'. read (memory :> bytes64(word_add st (word 32))) s =
                         r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         (if r = word 0 then
                            read X0 s = word 0xffffffff /\
                            read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                            word S2N_ERR_NULL /\
                            evp_md_ctx_frame mdr ko m r m'
                          else
                            read X0 s = word 0 /\ (!a bs. ~mdr m r a bs) /\
                            s2n_hash_state_gcc13_O2 pc mds mdr m' st r 0 F []
                              s /\
                            evp_md_ctx_frame mdr ko m r m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32);
                      memory :> bytes(st,40);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
