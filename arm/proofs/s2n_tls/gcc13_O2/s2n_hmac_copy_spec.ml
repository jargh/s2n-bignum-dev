(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_copy(to, from) in the image, for the structs s2n_hmac_state at   *)
(* to and from: from is the HMAC of key under alg with the message msg so    *)
(* far (s2n_hmac_state_gcc13_O2 of s2n_hmac_new_spec.ml, with the AWS-LC     *)
(* contexts fictx, fikctx, foctx and fokctx of its hash states) and has the  *)
(* bytes xp in xor_pad and dp in digest_pad, and to has its own four         *)
(* contexts tictx, tikctx, toctx and tokctx, none of them a context of from, *)
(* with the initial relation (s2n_hmac_ctxs_gcc13_O2, as after               *)
(* s2n_hmac_new):                                                            *)
(*                                                                           *)
(*  - s2n_hmac_state_validate (see s2n_hmac_state_validate_spec.ml) reports  *)
(*    the error S2N_ERR_NULL for a NULL to or from, and the result is -1;    *)
(*  - otherwise the algorithm, hash_block_size, currently_in_hash_block,     *)
(*    xor_pad_size and digest_size are copied, s2n_hash_copy (see            *)
(*    s2n_hash_copy_spec.ml) copies each of the four hash states (the        *)
(*    context of from into the one of to with EVP_MD_CTX_copy_ex, for an     *)
(*    algorithm other than 0), or fails with S2N_ERR_HASH_COPY_FAILED        *)
(*    (result -1), and s2n_ensure_memmove_trace (see its spec file) copies   *)
(*    xor_pad and digest_pad (it cannot fail here);                          *)
(*  - so on success the result is 0, to is the HMAC of key under alg with    *)
(*    the message msg with its own contexts, from is unchanged, the pads of  *)
(*    to are xp and dp, and only the contexts of to of AWS-LC's objects      *)
(*    changed (s2n_hmac_frame).                                              *)
(*                                                                           *)
(* The statement has the relocated slot of the copy function in the table    *)
(* data_s2n_evp_hash and the contracts of EVP_MD_CTX_copy_ex and memmove as  *)
(* preconditions. The function uses 48 bytes of stack for its frame, and its *)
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
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_copy"; "s2n_hmac_state_validate"; "s2n_hash_copy";
   "s2n_ensure_memmove_trace"; "s2n_evp_hash_copy"; "data_s2n_evp_hash";
   "s2n_hash__copy"; "got_EVP_MD_CTX_copy_ex"; "got_memmove";
   "S2N_ERR_NULL"; "S2N_ERR_HASH_COPY_FAILED"; "s2n_hmac_state__xor_pad";
   "s2n_hmac_state__digest_pad"];;

let S2N_HMAC_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!to from tictx tikctx toctx tokctx fictx fikctx foctx fokctx alg key msg
   xp dp mds (H:num->byte list->byte list) m pc returnaddress stackpointer
   tga cpf mmf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\
     ALL (\c. ~(MEM c [fictx; fikctx; foctx; fokctx]))
         [tictx; tikctx; toctx; tokctx] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(to = word 0)
      ==> ALL (nonoverlapping (to,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 96)),sk + 96;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1]) /\
     (~(from = word 0)
      ==> ALL (nonoverlapping (from,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 96)),sk + 96;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1]) /\
     (~(to = word 0) /\ ~(from = word 0)
      ==> nonoverlapping (to,432) (from,432))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_copy) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = to /\ read X1 s = from /\
               (~(to = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m to tictx tikctx toctx
                      tokctx s) /\
               (~(from = word 0)
                ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m from fictx fikctx
                      foctx fokctx alg key msg s /\
                    read (memory :> bytes(word_add from (word 240),128)) s =
                    xp /\
                    read (memory :> bytes(word_add from (word 368),64)) s =
                    dp) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if to = word 0 \/ from = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_state_gcc13_O2 pc mds mdr H m' to tictx
                          tikctx toctx tokctx alg key msg s /\
                        s2n_hmac_state_gcc13_O2 pc mds mdr H m' from fictx
                          fikctx foctx fokctx alg key msg s /\
                        read (memory :> bytes(word_add to (word 240),128)) s =
                        xp /\
                        read (memory :> bytes(word_add to (word 368),64)) s =
                        dp /\
                        s2n_hmac_frame mdr ko m [tictx; tikctx; toctx; tokctx]
                          m') \/
                  (~(alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_COPY_FAILED)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(to,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
