(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_select_certs_for_server_auth(conn, out) in the image: the certificate *)
(* chain and key that a server uses with the signature scheme it has         *)
(* negotiated, for the struct s2n_connection at conn. For a NULL conn,       *)
(* and for a NULL scheme (the pointer at                                     *)
(* s2n_connection__handshake_params__server_cert_sig_scheme), the error      *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise the type of      *)
(* certificate is s2n_scfsa_cert_type_gcc13_O2 below: 0 (RSA) when the       *)
(* scheme is the object s2n_null_sig_scheme (whose address is in the GOT     *)
(* slot got_s2n_null_sig_scheme), and otherwise the key type of the 32-bit   *)
(* signature algorithm alg of the scheme, which                              *)
(* s2n_signature_algorithm_get_pkey_type gives (it reports the error         *)
(* S2N_ERR_INVALID_SIGNATURE_ALGORITHM for an algorithm with no key type,    *)
(* and the result is then -1). The certificate is then the one that          *)
(* s2n_get_compatible_cert_chain_and_key gives for that type (from the exact *)
(* or wildcard matches of the server name, which                             *)
(* s2n_conn_find_name_matching_certs records, or the configuration's default *)
(* certificates), s2n_compatible_cert_gcc13_O2 ex wc em wm dc; it is stored  *)
(* at out (8 bytes, also when it is NULL), and the result is 0, or -1 after  *)
(* the error S2N_ERR_CERT_TYPE_UNSUPPORTED when it is NULL. The type is kept *)
(* in the frame (48 bytes; 64 with the callee's frame). An error report sets *)
(* s2n_errno and the debug information and calls s2n_calculate_stacktrace;   *)
(* the thread-local variables are written only on the error paths.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithm_get_pkey_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_compatible_cert_chain_and_key_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The field of the struct s2n_signature_scheme that the function reads,     *)
(* which offsets.ml does not have (as in s2n_is_sig_scheme_valid_for_auth_   *)
(* spec.ml, from gen_offsets.py with the structure added).                   *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_signature_scheme__sig_alg",20;
  "s2n_signature_scheme__sig_alg_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_select_certs_for_server_auth";
   "s2n_connection__handshake_params__server_cert_sig_scheme";
   "s2n_connection__handshake_params__exact_sni_matches";
   "s2n_connection__handshake_params__wc_sni_matches";
   "s2n_connection__handshake_params__exact_sni_match_exists";
   "s2n_connection__handshake_params__wc_sni_match_exists";
   "s2n_connection__config"; "s2n_config__default_certs_by_type";
   "s2n_connection_size"; "s2n_config_size"; "got_s2n_null_sig_scheme";
   "data_s2n_null_sig_scheme"; "S2N_ERR_CERT_TYPE_UNSUPPORTED";
   "S2N_ERR_INVALID_SIGNATURE_ALGORITHM"];;

(* The type of certificate for the scheme with the signature algorithm alg  *)
(* (4 for an algorithm with no key type)                                     *)

let s2n_scfsa_cert_type_gcc13_O2 = new_definition
 `s2n_scfsa_cert_type_gcc13_O2 (pc:num) (scheme:int64) (alg:int32) =
    if scheme = word(pc + data_s2n_null_sig_scheme) then 0
    else s2n_sig_alg_pkey_type_gcc13_O2 alg`;;

let S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out scheme alg ex wc em wm config dc pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 64),64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_s2n_null_sig_scheme),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_s2n_null_sig_scheme),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_sub stackpointer (word 64),64))
           [conn,s2n_connection_size; config,s2n_config_size]) /\
     (~(conn = word 0) /\ ~(scheme = word 0)
      ==> nonoverlapping (word_sub stackpointer (word 64),64)
            (word_add scheme (word s2n_signature_scheme__sig_alg),4) /\
          ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_select_certs_for_server_auth) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes64(word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme)))
                    s = scheme /\
               read (memory :> bytes32(word_add scheme
                      (word s2n_signature_scheme__sig_alg))) s = alg /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__exact_sni_match_exists)))
                    s = ex /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__wc_sni_match_exists)))
                    s = wc /\
               read (memory :> bytes64(word_add conn (word
                 (s2n_connection__handshake_params__exact_sni_matches +
                  8 * s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)))) s = em /\
               read (memory :> bytes64(word_add conn (word
                 (s2n_connection__handshake_params__wc_sni_matches +
                  8 * s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)))) s = wm /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes64(word_add config (word
                 (s2n_config__default_certs_by_type +
                  8 * s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)))) s = dc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_s2n_null_sig_scheme))) s =
               word(pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ scheme = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if 4 <= s2n_scfsa_cert_type_gcc13_O2 pc scheme alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_SIGNATURE_ALGORITHM
                else
                  read (memory :> bytes64 out) s =
                  s2n_compatible_cert_gcc13_O2 ex wc em wm dc /\
                  (if s2n_compatible_cert_gcc13_O2 ex wc em wm dc = word 0
                   then read X0 s = word 0xffffffff /\
                        read (memory :> bytes32(word_add tlsb
                               (word tls_s2n_errno))) s =
                        word S2N_ERR_CERT_TYPE_UNSUPPORTED
                   else read X0 s = word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)] ,,
           (if conn = word 0 \/ scheme = word 0 \/
               4 <= s2n_scfsa_cert_type_gcc13_O2 pc scheme alg
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if s2n_compatible_cert_gcc13_O2 ex wc em wm dc = word 0
            then MAYCHANGE [memory :> bytes(out,8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,8)]))`;;

let S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
