(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_copy(to, from) in the image, for the structs s2n_hash_state at   *)
(* to and from, where from is consistent with (s2n_hash_state_gcc13_O2 of    *)
(* s2n_hash_new_spec.ml) the algorithm alg, the bytes bs and the flag ready, *)
(* with the AWS-LC context fctx, and to has the AWS-LC context tctx (at      *)
(* s2n_hash_state__digest__high_level__evp__ctx), a different one, with the  *)
(* initial relation:                                                         *)
(*                                                                           *)
(*  - if to or from is NULL the error S2N_ERR_NULL is reported and the       *)
(*    result is -1;                                                          *)
(*  - otherwise the copy function of the implementation of from              *)
(*    (s2n_evp_hash, so s2n_evp_hash_copy; see s2n_evp_hash_copy_spec.ml)    *)
(*    copies fctx into tctx with EVP_MD_CTX_copy_ex (not for alg 0), or      *)
(*    fails with S2N_ERR_HASH_COPY_FAILED (result -1); then the              *)
(*    implementation, the algorithm, the flag is_ready_for_input and the     *)
(*    number of bytes absorbed of from are copied to to, and the result is   *)
(*    0: to is consistent with (alg, bs, ready) with its own context tctx,   *)
(*    so is from, and the other objects of AWS-LC are unchanged.             *)
(*                                                                           *)
(* The statement has the relocated slot of the copy function in the table    *)
(* data_s2n_evp_hash and the contract of EVP_MD_CTX_copy_ex as               *)
(* preconditions. The function uses 32 bytes of stack for its frame, and     *)
(* s2n_evp_hash_copy 16 + sk below it.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_copy_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_copy"; "s2n_evp_hash_copy"; "data_s2n_evp_hash";
   "s2n_hash__copy"; "got_EVP_MD_CTX_copy_ex"; "S2N_ERR_NULL";
   "S2N_ERR_HASH_COPY_FAILED"];;

let S2N_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!to from tctx fctx alg ready bs mds m pc returnaddress stackpointer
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
                ==> read (memory :> bytes64(word_add to (word 32))) s =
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

let S2N_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
