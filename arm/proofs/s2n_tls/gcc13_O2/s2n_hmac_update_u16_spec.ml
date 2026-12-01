(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_update_u16(state, n) in the image: s2n_hmac_update (see          *)
(* s2n_hmac_update_spec.ml) of the struct s2n_hmac_state at st with the two  *)
(* bytes of the 16-bit value n in network byte order, the most significant   *)
(* first (tls_u16 n of common/tls13.ml), which the function stores in its    *)
(* stack frame (by REV16 and a 16-bit store) before the call. For the state  *)
(* that is the HMAC of key under the algorithm alg with the message msg so   *)
(* far (s2n_hmac_state_gcc13_O2 of s2n_hmac_new_spec.ml):                    *)
(*                                                                           *)
(*  - if the number of bytes absorbed by the inner hash state would overflow *)
(*    64 bits, the error S2N_ERR_INTEGER_OVERFLOW is reported, or            *)
(*    EVP_DigestUpdate fails with S2N_ERR_HASH_UPDATE_FAILED (result -1);    *)
(*  - otherwise either the result is 0 and the state is the HMAC of key      *)
(*    under alg with the message APPEND msg (tls_u16 n), or EVP_DigestUpdate *)
(*    fails with S2N_ERR_HASH_UPDATE_FAILED (result -1);                     *)
(*                                                                           *)
(* the cases of s2n_hmac_update for a size above 17535 and for NULL data do  *)
(* not arise (the size is 2 and the data are in the frame). As there, on     *)
(* failure the hash states keep their implementations and contexts           *)
(* (s2n_hmac_ctxs_gcc13_O2), with only the context ictx of AWS-LC changed    *)
(* (s2n_hmac_frame).                                                         *)
(*                                                                           *)
(* The statement assumes that st is not NULL (the callers pass the MAC state *)
(* of a connection): the frame of s2n_hmac_update has two fields of the      *)
(* state, which for a NULL st are at the addresses 8 and 32, and nothing     *)
(* else keeps them apart from the code. Its other preconditions are those of *)
(* the statement of s2n_hmac_update (the relocated slot of the update        *)
(* function of s2n_evp_hash and the contracts of EVP_MD_CTX_md and           *)
(* EVP_DigestUpdate). The function uses 32 bytes of stack for its frame, and *)
(* s2n_hmac_update 96 + sk below it.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_update_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_update_u16"; "s2n_hmac_update"; "s2n_evp_hash_update";
   "data_s2n_evp_hash"; "s2n_hash__update"; "got_EVP_MD_CTX_md";
   "got_EVP_DigestUpdate"; "S2N_ERR_INTEGER_OVERFLOW";
   "S2N_ERR_HASH_UPDATE_FAILED"];;

let S2N_HMAC_UPDATE_U16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st n ictx ikctx octx okctx alg key msg mds (H:num->byte list->byte list)
   m pc returnaddress stackpointer tga mdf duf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 128)),sk + 128))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(st = word 0) /\
     ALL (nonoverlapping (st,432))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 128)),sk + 128;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_update_u16) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read (W1 :> bottom_16) s = n /\
               s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                 okctx alg key msg s /\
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
               (if 2 EXP 64 <= s2n_hmac_block_gcc13_O2 alg + LENGTH msg + 2
                then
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
                          octx okctx alg key (APPEND msg (tls_u16 n)) s /\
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
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 128)),
                                      sk + 128);
                      memory :> bytes(word_add st (word 8),4);
                      memory :> bytes(word_add st (word 32),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_HMAC_UPDATE_U16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_UPDATE_U16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
