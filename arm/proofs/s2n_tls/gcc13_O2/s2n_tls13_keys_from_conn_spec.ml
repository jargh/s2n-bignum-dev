(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_keys_from_conn(keys, conn) in the image sets up the struct      *)
(* s2n_tls13_keys at keys (zeroed by its callers) for the struct             *)
(* s2n_connection at conn: it reads the pointer sec to the crypto parameters *)
(* of the connection (at s2n_connection__secure), the pointer cs to their    *)
(* cipher suite (at s2n_crypto_parameters__cipher_suite) and the 32-bit PRF  *)
(* prf of the cipher suite (an s2n_hmac_algorithm, at                        *)
(* s2n_cipher_suite__prf_alg), without testing the pointers for NULL, and    *)
(* calls s2n_tls13_keys_init(keys, prf) (see s2n_tls13_keys_init_spec.ml),   *)
(* whose result (0 or -1) is the result. So the postcondition is that of     *)
(* s2n_tls13_keys_init for the algorithm prf: for NULL keys the error        *)
(* S2N_ERR_NULL; otherwise, for every outcome, the four hash states of the   *)
(* keys as s2n_tls13_keys_free needs them, and the result -1 with            *)
(* S2N_ERR_HMAC_INVALID_ALGORITHM for a prf above 8, or the result 0 with    *)
(* the keys set up for prf (s2n_tls13_keys_gcc13_O2), or -1 with             *)
(* S2N_ERR_NULL if s2n_hmac_new failed.                                      *)
(*                                                                           *)
(* The statement assumes that the 592 bytes of the keys are 0 and apart from *)
(* the other regions, and that the stack is apart from the three fields      *)
(* read. The frame is conditional as that of s2n_tls13_keys_init. The        *)
(* function uses 16 bytes of stack for its frame, and s2n_tls13_keys_init    *)
(* 96 + sk below it.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_keys_from_conn"; "s2n_tls13_keys_init";
   "s2n_connection__secure"; "s2n_crypto_parameters__cipher_suite";
   "s2n_cipher_suite__prf_alg"; "got_EVP_MD_CTX_new"; "S2N_ERR_NULL";
   "S2N_ERR_HMAC_INVALID_ALGORITHM"];;

let S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!keys conn sec cs prf m pc returnaddress stackpointer tga nwf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl;
          word_add conn (word s2n_connection__secure),8; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(keys = word 0)
      ==> ALL (nonoverlapping (keys,592))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 112)),sk + 112;
            tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_keys_from_conn) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = keys /\ read X1 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = prf /\
               (~(keys = word 0) ==> read (memory :> bytes(keys,592)) s = 0) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if keys = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  ?i0 i1 i2 i3 c0 c1 c2 c3 m'.
                    read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m (word 0) m' /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add keys (word 176)) i0 c0 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add keys (word 232)) i1 c1 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add keys (word 288)) i2 c2 s /\
                    s2n_tls13_keys_hstate_gcc13_O2 pc mdr m'
                      (word_add keys (word 344)) i3 c3 s /\
                    s2n_tls13_keys_new_gcc13_O2 mdr m [c0; c1; c2; c3] /\
                    s2n_tls13_keys_distinct_gcc13_O2 [c0; c1; c2; c3] /\
                    (if 8 < val prf then
                       read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_HMAC_INVALID_ALGORITHM
                     else
                       read X0 s = word 0 /\
                       s2n_tls13_keys_gcc13_O2 pc mdr m' keys (val prf)
                         c0 c1 c2 c3 s \/
                       read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_NULL)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           (if keys = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(keys,592);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
