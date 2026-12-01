(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_update(state, in, size) in the image, for the struct             *)
(* s2n_hmac_state at st that is the HMAC of key under the algorithm alg with *)
(* the message msg so far (s2n_hmac_state_gcc13_O2 of s2n_hmac_new_spec.ml,  *)
(* with the AWS-LC contexts ictx, ikctx, octx and okctx of its hash states), *)
(* and the size (32-bit) bytes d at data:                                    *)
(*                                                                           *)
(*  - s2n_hmac_state_validate (see s2n_hmac_state_validate_spec.ml) reports  *)
(*    the error S2N_ERR_NULL for a NULL st, and the result is then -1 (for a *)
(*    hash_block_size of 0 the code reports S2N_ERR_PRECONDITION_VIOLATION,  *)
(*    which cannot happen for a state with a key);                           *)
(*  - a size above 17535 is the error S2N_ERR_INTEGER_OVERFLOW (result -1);  *)
(*  - otherwise currently_in_hash_block becomes (currently_in_hash_block +   *)
(*    (size + 2^32 - 17536) mod B) mod B, by s2n_add_overflow (see           *)
(*    s2n_add_overflow_spec.ml) and a remainder, with B the block size       *)
(*    hash_block_size (2^32 - 17536 is a multiple of B, so this is the       *)
(*    length of APPEND msg d modulo B), and s2n_hash_update (see             *)
(*    s2n_hash_update_spec.ml) absorbs d into the hash state inner, a tail   *)
(*    call: for NULL data with a size its error                              *)
(*    S2N_ERR_PRECONDITION_VIOLATION, if the number of bytes absorbed        *)
(*    overflows 64 bits S2N_ERR_INTEGER_OVERFLOW (or a failure of AWS-LC),   *)
(*    and EVP_DigestUpdate may fail with S2N_ERR_HASH_UPDATE_FAILED (result  *)
(*    -1);                                                                   *)
(*  - on success the result is 0 and the state is the HMAC of key under alg  *)
(*    with the message APPEND msg d, with only the context ictx of AWS-LC    *)
(*    changed (s2n_hmac_frame).                                              *)
(*                                                                           *)
(* On failure, for a non-NULL st, the hash states still have their           *)
(* implementations and contexts, each still a context of AWS-LC              *)
(* (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), with only ictx changed  *)
(* (s2n_hmac_frame), so that s2n_hmac_free can free them.                    *)
(*                                                                           *)
(* The statement has the relocated slot of the update function in the table  *)
(* data_s2n_evp_hash and the contracts of EVP_MD_CTX_md and EVP_DigestUpdate *)
(* as preconditions. The function uses 48 bytes of stack for its frame, and  *)
(* its callees 48 bytes below it and s2n_hash_update 80 + sk below the stack *)
(* pointer of the call.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_state_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_add_overflow_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_update_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_update"; "s2n_hmac_state_validate"; "s2n_add_overflow";
   "s2n_hash_update"; "s2n_evp_hash_update"; "data_s2n_evp_hash";
   "s2n_hash__update"; "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate";
   "S2N_ERR_NULL"; "S2N_ERR_INTEGER_OVERFLOW";
   "S2N_ERR_PRECONDITION_VIOLATION"; "S2N_ERR_HASH_UPDATE_FAILED";
   "s2n_hmac_state__currently_in_hash_block"; "s2n_hmac_state__inner"];;

let S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st data size d ictx ikctx octx okctx alg key msg mds
   (H:num->byte list->byte list) m pc returnaddress stackpointer tga mdf
   duf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (st,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 96)),sk + 96;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1]) /\
     (~(st = word 0)
      ==> ALL (nonoverlapping (data,val size))
           [word_sub stackpointer (word(sk + 96)),sk + 96;
            tlsb,libs2n_tls_size; ka,kl; st,432])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_update) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = data /\ read W2 s = size /\
               (~(st = word 0)
                ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                      okctx alg key msg s) /\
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
                       s = word S2N_ERR_NULL
                else if 17535 < val size then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx] m'
                else if ~(size = word 0) /\ data = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_PRECONDITION_VIOLATION /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx] m'
                else if 2 EXP 64 <= s2n_hmac_block_gcc13_O2 alg +
                                    LENGTH msg + val size then
                  read X0 s = word 0xffffffff /\
                  (read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_INTEGER_OVERFLOW \/
                   ~(alg = 0) /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_UPDATE_FAILED) /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx] m'
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx
                          octx okctx alg key (APPEND msg d) s /\
                        s2n_hmac_frame mdr ko m [ictx] m') \/
                  (~(alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_UPDATE_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                          okctx s /\
                        s2n_hmac_frame mdr ko m [ictx] m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(word_add st (word 8),4);
                      memory :> bytes(word_add st (word 32),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
