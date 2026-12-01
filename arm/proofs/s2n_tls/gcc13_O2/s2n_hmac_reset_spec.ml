(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_reset(state) in the image, for the struct s2n_hmac_state at st   *)
(* that has the key key under the algorithm alg (s2n_hmac_keyed_gcc13_O2 of  *)
(* s2n_hmac_new_spec.ml, with the AWS-LC contexts ictx, ikctx, octx and      *)
(* okctx of its hash states):                                                *)
(*                                                                           *)
(*  - s2n_hmac_state_validate (see s2n_hmac_state_validate_spec.ml) reports  *)
(*    the error S2N_ERR_NULL for a NULL st, and the result is then -1 (for a *)
(*    hash_block_size of 0 the code reports S2N_ERR_PRECONDITION_VIOLATION,  *)
(*    which cannot happen for a state with a key);                           *)
(*  - otherwise s2n_hash_copy (see s2n_hash_copy_spec.ml) copies the hash    *)
(*    state inner_just_key into inner (the context ikctx into ictx with      *)
(*    EVP_MD_CTX_copy_ex, for an algorithm other than 0), or fails with      *)
(*    S2N_ERR_HASH_COPY_FAILED (result -1); then                             *)
(*    s2n_hash_get_currently_in_hash_total (see                              *)
(*    s2n_hash_get_currently_in_hash_total_spec.ml) gives the number of      *)
(*    bytes that inner has absorbed (the inner pad, B bytes), and            *)
(*    currently_in_hash_block becomes it modulo hash_block_size (0);         *)
(*  - so on success the result is 0 and the state is the HMAC of key under   *)
(*    alg with no message (s2n_hmac_state_gcc13_O2 with the message []),     *)
(*    with only the context ictx of AWS-LC changed (s2n_hmac_frame).         *)
(*                                                                           *)
(* On failure, for a non-NULL st, the hash states still have their           *)
(* implementations and contexts, each still a context of AWS-LC              *)
(* (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), with only ictx changed  *)
(* (s2n_hmac_frame), so that s2n_hmac_free can free them: a failed copy      *)
(* stores nothing into inner. The statement of s2n_hash_copy_spec.ml does    *)
(* not say that, so this file also has a statement of s2n_hash_copy that     *)
(* keeps the implementation of to when the copy fails,                       *)
(* S2N_HMAC_RESET_HASH_COPY_GCC13_O2 (proved in the proof file, as in        *)
(* s2n_hash_copy_proof.ml, from the theorem of s2n_evp_hash_copy), which     *)
(* s2n_hmac_digest_spec.ml uses as well.                                     *)
(*                                                                           *)
(* The statement has the relocated slot of the copy function in the table    *)
(* data_s2n_evp_hash and the contract of EVP_MD_CTX_copy_ex as               *)
(* preconditions. The function uses 64 bytes of stack for its frame, and its *)
(* callees 48 + sk below it.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_state_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_get_currently_in_hash_total_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_reset"; "s2n_hmac_state_validate"; "s2n_hash_copy";
   "s2n_hash_get_currently_in_hash_total"; "s2n_evp_hash_copy";
   "data_s2n_evp_hash"; "s2n_hash__copy"; "got_EVP_MD_CTX_copy_ex";
   "S2N_ERR_NULL"; "S2N_ERR_HASH_COPY_FAILED";
   "s2n_hmac_state__currently_in_hash_block"; "s2n_hmac_state__inner"];;

(* ------------------------------------------------------------------------- *)
(* s2n_hash_copy as in s2n_hash_copy_spec.ml, with the implementation ti of  *)
(* to (its first 8 bytes) kept when the copy fails.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_HASH_COPY_GCC13_O2_STMT =
 `!to from ti tctx fctx alg ready bs mds m pc returnaddress stackpointer
   tga cpf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(to = word 0) /\ ~(from = word 0)
      ==> ALL (nonoverlapping (to,56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 48)),sk + 48;
            tlsb,libs2n_tls_size; ea,el; ka,kl; from,56] /\
          ALL (nonoverlapping (from,56))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 48)),sk + 48;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          ~(tctx = word 0) /\ mdr m tctx 0 [] /\ ~(tctx = fctx))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_copy) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = to /\ read X1 s = from /\
               (~(to = word 0) /\ ~(from = word 0)
                ==> read (memory :> bytes64 to) s = ti /\
                    read (memory :> bytes64(word_add to (word 32))) s =
                    tctx /\
                    s2n_hash_state_gcc13_O2 pc mds mdr m from fctx alg ready
                      bs s) /\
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
               (if to = word 0 \/ from = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_md_ctx_frame mdr ko m tctx m'
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' to tctx alg
                          ready bs s /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' from fctx alg
                          ready bs s /\
                        evp_md_ctx_frame mdr ko m tctx m') \/
                  (~(alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_COPY_FAILED /\
                   read (memory :> bytes64 to) s = ti /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' tctx 0 [] /\
                        mdr m' fctx 0 [] /\
                        evp_md_ctx_frame mdr ko m tctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(to,24);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_RESET_HASH_COPY_GCC13_O2 =
  assume_spec S2N_HMAC_RESET_HASH_COPY_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st ictx ikctx octx okctx alg key mds (H:num->byte list->byte list) m
   pc returnaddress stackpointer tga cpf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 112)),sk + 112;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_reset) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               (~(st = word 0)
                ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                      okctx alg key s) /\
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
               (if st = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx
                          octx okctx alg key [] s /\
                        s2n_hmac_frame mdr ko m [ictx] m') \/
                  (~(alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_COPY_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                          okctx s /\
                        s2n_hmac_frame mdr ko m [ictx] m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112);
                      memory :> bytes(word_add st (word 8),4);
                      memory :> bytes(word_add st (word 16),24);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
