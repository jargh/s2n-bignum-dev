(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_update(state, data, size) in the image, for the struct           *)
(* s2n_hash_state at st that is consistent with (s2n_hash_state_gcc13_O2 of  *)
(* s2n_hash_new_spec.ml) the algorithm alg, the bytes bs absorbed and the    *)
(* flag ready, with the AWS-LC context ctx, and the size bytes d at data     *)
(* (size is 32-bit):                                                         *)
(*                                                                           *)
(*  - if st is NULL, the error S2N_ERR_NULL is reported; if size is not 0    *)
(*    and data is NULL, the error S2N_ERR_PRECONDITION_VIOLATION; if the     *)
(*    state is not ready for input, the error S2N_ERR_HASH_NOT_READY; the    *)
(*    result is then -1;                                                     *)
(*  - otherwise the update function of the implementation (s2n_evp_hash, so  *)
(*    s2n_evp_hash_update; see s2n_evp_hash_update_spec.ml) absorbs d into   *)
(*    the context (for alg 0 it does nothing), or fails with                 *)
(*    S2N_ERR_HASH_UPDATE_FAILED (result -1); then the number of bytes       *)
(*    absorbed is increased by size, or, if that overflows 64 bits, the      *)
(*    error S2N_ERR_INTEGER_OVERFLOW is reported and the result is -1;       *)
(*  - so on success the result is 0 and the state is consistent with (alg,   *)
(*    APPEND bs d, ready), with the other objects of AWS-LC unchanged.       *)
(*                                                                           *)
(* The statement has the relocated slot of the update function in the table  *)
(* data_s2n_evp_hash and the contracts of EVP_MD_CTX_md and EVP_DigestUpdate *)
(* as preconditions. The function uses 32 bytes of stack for its frame, and  *)
(* s2n_evp_hash_update 48 + sk below it.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_update_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_update"; "s2n_evp_hash_update"; "data_s2n_evp_hash";
   "s2n_hash__update"; "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate";
   "S2N_ERR_NULL"; "S2N_ERR_PRECONDITION_VIOLATION";
   "S2N_ERR_HASH_NOT_READY"; "S2N_ERR_HASH_UPDATE_FAILED";
   "S2N_ERR_INTEGER_OVERFLOW"];;

let S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st data size d ctx alg ready bs mds m pc returnaddress stackpointer
   tga mdf duf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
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
            tlsb,libs2n_tls_size; ea,el; ka,kl]) /\
     (~(size = word 0)
      ==> nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80)
                         (data,val size) /\
          nonoverlapping (data,val size) (ka,kl))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_update) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = data /\ read W2 s = size /\
               (~(st = word 0)
                ==> s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs
                      s) /\
               read (memory :> bytelist(data,val size)) s = d /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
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
                else if ~(size = word 0) /\ data = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_PRECONDITION_VIOLATION /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if ~ready then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_NOT_READY /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else if 2 EXP 64 <= LENGTH bs + val size then
                  read X0 s = word 0xffffffff /\
                  (read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_INTEGER_OVERFLOW \/
                   ~(alg = 0) /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_UPDATE_FAILED) /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_md_ctx_frame mdr ko m ctx m'
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg T
                          (APPEND bs d) s /\
                        evp_md_ctx_frame mdr ko m ctx m') \/
                  (~(alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_UPDATE_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' ctx 0 [] /\
                        evp_md_ctx_frame mdr ko m ctx m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80);
                      memory :> bytes(word_add st (word 16),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
