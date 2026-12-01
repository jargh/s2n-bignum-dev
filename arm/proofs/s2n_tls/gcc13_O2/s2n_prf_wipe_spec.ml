(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_prf_wipe(conn) in the image, for a connection conn whose PRF working  *)
(* space ps is at s2n_connection__prf_space (offset 1608; see                *)
(* s2n_prf_new_spec.ml): for a NULL conn or a NULL ps the error              *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise, if the HMAC     *)
(* state p_hash at ps (offset 0) has a nonzero hash_block_size, it is reset  *)
(* with s2n_hmac_reset (see s2n_hmac_reset_spec.ml) and the result is that   *)
(* of s2n_hmac_reset (0, or -1 if it fails); with a zero hash_block_size     *)
(* the result is 0 at once.                                                  *)
(*                                                                           *)
(* The statement covers working spaces whose HMAC state has a key            *)
(* (s2n_hmac_keyed_gcc13_O2 of s2n_hmac_new_spec.ml, as after s2n_prf_new    *)
(* and the PRF computations), whose hash_block_size is the block size of     *)
(* the algorithm, so the state is reset: on success it is the HMAC of its    *)
(* key with no message, with only the context ictx of AWS-LC changed; on     *)
(* failure (S2N_ERR_HASH_COPY_FAILED, for an algorithm other than 0) its     *)
(* hash states keep their contexts. The function uses 16 bytes of stack for  *)
(* its frame, and s2n_hmac_reset sk + 112 below it.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_reset_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_prf_wipe"; "s2n_hmac_reset"; "s2n_connection__prf_space";
   "s2n_hmac_state__hash_block_size"; "got_EVP_MD_CTX_copy_ex";
   "data_s2n_evp_hash"; "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL";
   "S2N_ERR_HASH_COPY_FAILED"];;

let () = assert (layout "s2n_hmac_state__hash_block_size" = 4);;

let S2N_PRF_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ps ictx ikctx octx okctx alg key mds (H:num->byte list->byte list) m
   pc returnaddress stackpointer tga cpf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 128)),sk + 128))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn
                                (word s2n_connection__prf_space),8))
           [word pc,libs2n_size;
            word_sub stackpointer (word(sk + 128)),sk + 128]) /\
     (~(conn = word 0) /\ ~(ps = word 0)
      ==> ALL (nonoverlapping (ps,432))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 128)),sk + 128;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_prf_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__prf_space))) s = ps) /\
               (~(conn = word 0) /\ ~(ps = word 0)
                ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m ps ictx ikctx octx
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
               (if conn = word 0 \/ ps = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_state_gcc13_O2 pc mds mdr H m' ps ictx ikctx
                          octx okctx alg key [] s /\
                        s2n_hmac_frame mdr ko m [ictx] m') \/
                  (~(alg = 0) /\
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_HASH_COPY_FAILED /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_ctxs_gcc13_O2 pc mdr m' ps ictx ikctx octx
                          okctx s /\
                        s2n_hmac_frame mdr ko m [ictx] m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ ps = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 128)),sk + 128);
                            memory :> bytes(word_add ps (word 8),4);
                            memory :> bytes(word_add ps (word 16),24);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_PRF_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PRF_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
