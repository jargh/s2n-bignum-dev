(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_copy_hash_state(conn, alg, copy) in the image copies the    *)
(* hash state of the 32-bit s2n_hash_algorithm alg in the handshake hashes   *)
(* hs (the pointer at s2n_connection__handshake__hashes) of the struct       *)
(* s2n_connection at conn into the struct s2n_hash_state at copy: it finds   *)
(* the state with s2n_handshake_get_hash_state_ptr (see                      *)
(* s2n_handshake_get_hash_state_ptr_spec.ml: the state is at                 *)
(* hs + 56 * (alg - 1), for alg from 1 to 7) and copies it with              *)
(* s2n_hash_copy (see s2n_hash_copy_spec.ml). If conn or hs is NULL the      *)
(* error S2N_ERR_NULL is reported, for another algorithm the error           *)
(* S2N_ERR_HASH_INVALID_ALGORITHM; the result is then -1. Otherwise, if the  *)
(* state is consistent with (alg, bs, ready) with the AWS-LC context fctx    *)
(* (s2n_hash_state_gcc13_O2 of s2n_hash_new_spec.ml), and copy has the       *)
(* context tctx (at s2n_hash_state__digest__high_level__evp__ctx), a         *)
(* different one with the initial relation, then either the result is 0 and  *)
(* copy is consistent with (alg, bs, ready) with its context tctx, the state *)
(* still is, and the other objects of AWS-LC are unchanged, or AWS-LC's copy *)
(* fails, with the error S2N_ERR_HASH_COPY_FAILED and the result -1; then    *)
(* both contexts are still contexts and the other contexts keep their        *)
(* relations (as in s2n_hash_copy_spec.ml). On the error paths before the    *)
(* copy AWS-LC's region does not change.                                     *)
(*                                                                           *)
(* The statement has the relocated slot of the copy function in the table    *)
(* data_s2n_evp_hash and the contract of EVP_MD_CTX_copy_ex as               *)
(* preconditions, and assumes that copy is not NULL (as for its callers, the *)
(* address of a hash state) and that the state does not wrap around the end  *)
(* of memory (it is not at NULL). The function uses 48 bytes of stack for    *)
(* its frame, and below it the 16 bytes of s2n_handshake_get_hash_state_ptr  *)
(* or the sk + 48 of s2n_hash_copy.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_get_hash_state_ptr_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_copy_hash_state"; "s2n_handshake_get_hash_state_ptr";
   "s2n_hash_copy"; "s2n_evp_hash_copy"; "data_s2n_evp_hash";
   "s2n_hash__copy"; "got_EVP_MD_CTX_copy_ex";
   "s2n_connection__handshake__hashes"; "S2N_ERR_NULL";
   "S2N_ERR_HASH_INVALID_ALGORITHM"; "S2N_ERR_HASH_COPY_FAILED"];;

let S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn alg copy hs fctx ready bs tctx mds m pc returnaddress stackpointer
   tga cpf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     ~(copy = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96)
           (word_add conn (word s2n_connection__handshake__hashes),8)) /\
     (~(conn = word 0) /\ ~(hs = word 0) /\ 1 <= val alg /\ val alg <= 7
      ==> ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
           [copy,56; word_add hs (word(56 * (val alg - 1))),56] /\
          ALL (nonoverlapping (copy,56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            tlsb,libs2n_tls_size; ea,el; ka,kl;
            word_add hs (word(56 * (val alg - 1))),56] /\
          ALL (nonoverlapping (word_add hs (word(56 * (val alg - 1))),56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          ~(word_add hs (word(56 * (val alg - 1))) = word 0) /\
          ~(tctx = word 0) /\ mdr m tctx 0 [] /\ ~(tctx = fctx))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_copy_hash_state) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = alg /\ read X2 s = copy /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__handshake__hashes))) s =
                    hs) /\
               (~(conn = word 0) /\ ~(hs = word 0) /\ 1 <= val alg /\
                val alg <= 7
                ==> read (memory :> bytes64(word_add copy (word 32))) s =
                    tctx /\
                    s2n_hash_state_gcc13_O2 pc mds mdr m
                      (word_add hs (word(56 * (val alg - 1)))) fctx (val alg)
                      ready bs s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ hs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else if val alg = 0 \/ 7 < val alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_INVALID_ALGORITHM /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' copy tctx
                          (val alg) ready bs s /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m'
                          (word_add hs (word(56 * (val alg - 1)))) fctx
                          (val alg) ready bs s /\
                        evp_md_ctx_frame mdr ko m tctx m') \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_COPY_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' tctx 0 [] /\ mdr m' fctx 0 [] /\
                        evp_md_ctx_frame mdr ko m tctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(copy,24);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
