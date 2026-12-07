(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_check_rsa_key(cipher_suite, conn, out) in the image: the              *)
(* connection_supported callback of the key exchange method of RSA, which    *)
(* tells whether the struct s2n_connection at conn has a certificate chain   *)
(* and key for the certificate type 0 (RSA). If cipher_suite, conn or out is *)
(* NULL (tested in this order) the error S2N_ERR_NULL is reported (s2n_errno *)
(* and the debug information are set and s2n_calculate_stacktrace is         *)
(* called) and the result is -1. Otherwise the byte at out (a C bool)       *)
(* becomes 1 if the certificate that                                         *)
(* s2n_get_compatible_cert_chain_and_key(conn, 0) finds is not NULL, and 0   *)
(* if it is, and the result is 0. That certificate is (see the statement of  *)
(* that function, which reads no more than the fields below) the one of      *)
(* type 0 among the exact SNI matches of the connection (the pointer em at   *)
(* offset 1440) if the flag ex (the byte at 1504) is not 0, otherwise the    *)
(* one among the wildcard matches (the pointer wm at 1472) if the flag wc    *)
(* (the byte at 1505) is not 0, and otherwise the default certificate of     *)
(* type 0 (the pointer dc at s2n_config__default_certs_by_type) of the       *)
(* struct s2n_config at the pointer config of the connection                 *)
(* (s2n_connection__config, 8): the function does not test config for NULL,  *)
(* so the statement is for any pointer. The cipher suite is not read, and    *)
(* the fields only when no argument is NULL. The function uses 32 bytes of   *)
(* stack for its frame, and writes no other memory than that, the byte at    *)
(* out and, for an error, s2n-tls's thread-local variables.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_compatible_cert_chain_and_key_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_check_rsa_key"; "s2n_connection__config";
   "s2n_config__default_certs_by_type"; "S2N_ERR_NULL"];;

(* The offsets of the fields of the connection that the statement uses as    *)
(* numerals: the exact and wildcard SNI matches (1440 and 1472) and flags    *)
(* (1504 and 1505).                                                          *)

let () = assert
 (layout "s2n_connection__handshake_params__exact_sni_matches" = 1440 &&
  layout "s2n_connection__handshake_params__wc_sni_matches" = 1472 &&
  layout "s2n_connection__handshake_params__exact_sni_match_exists" =
  1504 &&
  layout "s2n_connection__handshake_params__wc_sni_match_exists" = 1505 &&
  layout "s2n_connection__config" = 8 &&
  layout "s2n_config__default_certs_by_type" = 24);;

let S2N_CHECK_RSA_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!cs conn out ex wc em wm config dc pc returnaddress stackpointer tga tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(cs = word 0) /\ ~(conn = word 0) /\ ~(out = word 0)
      ==> ALL (nonoverlapping (out,1))
           [word pc,libs2n_size; word_sub stackpointer (word 32),32] /\
          ALL (nonoverlapping (word_sub stackpointer (word 32),32))
           [word_add conn (word 8),8; word_add conn (word 1440),8;
            word_add conn (word 1472),8; word_add conn (word 1504),1;
            word_add conn (word 1505),1; word_add config (word 24),8])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_check_rsa_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = cs /\ read X1 s = conn /\ read X2 s = out /\
               (~(cs = word 0) /\ ~(conn = word 0) /\ ~(out = word 0)
                ==> read (memory :> bytes8(word_add conn (word 1504))) s =
                    ex /\
                    read (memory :> bytes8(word_add conn (word 1505))) s =
                    wc /\
                    read (memory :> bytes64(word_add conn (word 1440))) s =
                    em /\
                    read (memory :> bytes64(word_add conn (word 1472))) s =
                    wm /\
                    read (memory :> bytes64(word_add conn (word 8))) s =
                    config /\
                    read (memory :> bytes64(word_add config (word 24))) s =
                    dc) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if cs = word 0 \/ conn = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8 out) s =
                  (if s2n_compatible_cert_gcc13_O2 ex wc em wm dc = word 0
                   then word 0 else word 1)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if cs = word 0 \/ conn = word 0 \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(out,1);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]))`;;

let S2N_CHECK_RSA_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CHECK_RSA_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
