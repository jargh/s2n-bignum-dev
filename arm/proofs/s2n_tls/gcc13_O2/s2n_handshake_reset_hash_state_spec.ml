(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_reset_hash_state(conn, alg) in the image resets the hash    *)
(* state of the 32-bit s2n_hash_algorithm alg in the handshake hashes hs     *)
(* (the pointer at s2n_connection__handshake__hashes) of the struct          *)
(* s2n_connection at conn: it finds the state with                           *)
(* s2n_handshake_get_hash_state_ptr (see                                     *)
(* s2n_handshake_get_hash_state_ptr_spec.ml: the state is at                 *)
(* hs + 56 * (alg - 1), for alg from 1 to 7), through a pointer in its       *)
(* frame that it first sets to NULL, and resets it with s2n_hash_reset (see  *)
(* s2n_hash_reset_spec.ml). If conn or hs is NULL the error S2N_ERR_NULL is  *)
(* reported, for another algorithm the error S2N_ERR_HASH_INVALID_ALGORITHM; *)
(* the result is then -1 and AWS-LC's region does not change. Otherwise, if  *)
(* the state is consistent with (a, bs, ready) with the AWS-LC context ctx   *)
(* (s2n_hash_state_gcc13_O2 of s2n_hash_new_spec.ml), the outcomes are those *)
(* of s2n_hash_reset: the result 0 and the state consistent with (a, no      *)
(* bytes, ready), or the result -1 with the context still a context with the *)
(* initial relation and one of the errors S2N_ERR_HASH_WIPE_FAILED (the      *)
(* reset of the context failed), S2N_ERR_HASH_INVALID_ALGORITHM (AWS-LC has  *)
(* no object for the algorithm a, which is not 0; not for a ready state) or  *)
(* S2N_ERR_HASH_INIT_FAILED (EVP_DigestInit_ex failed); in each case only    *)
(* the relations of ctx change in AWS-LC's region.                           *)
(*                                                                           *)
(* The statement has, as s2n_hash_reset_spec.ml, the relocated slots of the  *)
(* reset and init functions in the table data_s2n_evp_hash, the table        *)
(* data_s2n_evp_mds and the contracts of EVP_MD_CTX_reset and                *)
(* EVP_DigestInit_ex as preconditions, and it assumes that the state does    *)
(* not wrap around the end of memory (it is not at NULL). The function uses  *)
(* 32 bytes of stack for its frame, and below it the 16 bytes of             *)
(* s2n_handshake_get_hash_state_ptr or the sk + 80 of s2n_hash_reset.        *)
(*                                                                           *)
(* The proof file also has the lemma that the function meets the contract    *)
(* that s2n_server_hello_retry_recreate_transcript_spec.ml states for it     *)
(* (S2N_HANDSHAKE_RESET_HASH_STATE_SHRRT_CONTRACT_GCC13_O2): for the         *)
(* handshake hashes as in s2n_handshake_hashes_new_spec.ml, the state of alg *)
(* starts again from no bytes, and the other states are unchanged.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_reset_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_get_hash_state_ptr_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_reset_hash_state"; "s2n_handshake_get_hash_state_ptr";
   "s2n_hash_reset"; "s2n_evp_hash_reset"; "s2n_evp_hash_init";
   "data_s2n_evp_hash"; "s2n_hash__reset"; "s2n_hash__init";
   "data_s2n_evp_mds"; "got_EVP_MD_CTX_reset"; "got_EVP_DigestInit_ex";
   "s2n_connection__handshake__hashes"; "S2N_ERR_NULL";
   "S2N_ERR_HASH_INVALID_ALGORITHM"; "S2N_ERR_HASH_WIPE_FAILED";
   "S2N_ERR_HASH_INIT_FAILED"];;

let S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn alg hs ctx a ready bs mds m pc returnaddress stackpointer tga rsf
   dif sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea
   el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_reset_contract rsf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112)
           (word_add conn (word s2n_connection__handshake__hashes),8)) /\
     (~(conn = word 0) /\ ~(hs = word 0) /\ 1 <= val alg /\ val alg <= 7
      ==> ALL (nonoverlapping (word_add hs (word(56 * (val alg - 1))),56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 112)),sk + 112;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          ~(word_add hs (word(56 * (val alg - 1))) = word 0))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_reset_hash_state) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = alg /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__handshake__hashes))) s =
                    hs) /\
               (~(conn = word 0) /\ ~(hs = word 0) /\ 1 <= val alg /\
                val alg <= 7
                ==> s2n_hash_state_gcc13_O2 pc mds mdr m
                      (word_add hs (word(56 * (val alg - 1)))) ctx a ready bs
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
                else if ~(a = 0) /\ mds a = word 0 then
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
                        s2n_hash_state_gcc13_O2 pc mds mdr m'
                          (word_add hs (word(56 * (val alg - 1)))) ctx a T []
                          s /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (read X0 s = word 0xffffffff /\
                   (read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_WIPE_FAILED \/
                    ~(a = 0) /\
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_INIT_FAILED) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           (if conn = word 0 \/ hs = word 0 \/ val alg = 0 \/ 7 < val alg
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add hs
                                             (word(56 * (val alg - 1) + 8)),
                                            16);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
