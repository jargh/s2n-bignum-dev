(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_signature_scheme_validate_for_send(conn, scheme) in the image:        *)
(* whether the struct s2n_signature_scheme at scheme may be used on the      *)
(* struct s2n_connection at conn, by its range of protocol versions. For a   *)
(* NULL conn the error S2N_ERR_NULL is reported and the result is -1.        *)
(* Otherwise, with v the byte actual_protocol_version of the connection and  *)
(* minv and maxv the bytes minimum_protocol_version and                      *)
(* maximum_protocol_version of the scheme (0 for no maximum), the scheme is  *)
(* refused (the error S2N_ERR_SAFETY is reported and the result is -1) if v  *)
(* is below minv, or if QUIC is enabled for the connection (as               *)
(* s2n_connection_is_quic_enabled gives it, from the flags cflags of the     *)
(* connection and fflags of its configuration config) and maxv is between 1  *)
(* and 33 (S2N_TLS12): QUIC needs TLS 1.3. The code then asks                *)
(* s2n_is_rsa_pss_signing_supported and s2n_is_rsa_pss_certs_supported       *)
(* whether the RSA-PSS schemes are possible, which they are in this build,   *)
(* and the result is 0. So the result is 0 just when                         *)
(* s2n_sig_scheme_send_ok_gcc13_O2 below holds. The scheme is not tested for *)
(* NULL (its fields are read). The function uses 32 bytes of stack for its   *)
(* frame, which the connection, its configuration and the scheme must not    *)
(* overlap, and writes s2n-tls's thread-local variables only on the error    *)
(* paths.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_rsa_pss_signing_supported_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_rsa_pss_certs_supported_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of the struct s2n_signature_scheme, which offsets.ml does not  *)
(* have (from gen_offsets.py with the structure added).                      *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_signature_scheme_size",56;
  "s2n_signature_scheme__iana_value",0;
  "s2n_signature_scheme__iana_value_size",2;
  "s2n_signature_scheme__hash_alg",16;
  "s2n_signature_scheme__hash_alg_size",4;
  "s2n_signature_scheme__sig_alg",20;
  "s2n_signature_scheme__sig_alg_size",4;
  "s2n_signature_scheme__minimum_protocol_version",24;
  "s2n_signature_scheme__minimum_protocol_version_size",1;
  "s2n_signature_scheme__maximum_protocol_version",25;
  "s2n_signature_scheme__maximum_protocol_version_size",1;
  "s2n_signature_scheme__libcrypto_nid",26;
  "s2n_signature_scheme__libcrypto_nid_size",2;
  "s2n_signature_scheme__signature_curve",32;
  "s2n_signature_scheme__signature_curve_size",8];;

let () = ignore(layout "s2n_connection__actual_protocol_version");;

(* Whether a scheme with the versions minv and maxv may be used at the       *)
(* version v, with QUIC enabled or not                                       *)

let s2n_sig_scheme_send_ok_gcc13_O2 = new_definition
 `s2n_sig_scheme_send_ok_gcc13_O2 (v:byte) (quic:bool) (minv:byte)
                                  (maxv:byte) <=>
    val minv <= val v /\ ~(quic /\ 1 <= val maxv /\ val maxv <= 33)`;;

let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn scheme v minv maxv cflags config fflags pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el;
          scheme,s2n_signature_scheme_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 32),32) /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 32),32)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_signature_scheme_validate_for_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = scheme /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    v /\
                    read (memory :> bytes8 conn) s = cflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes8 config) s = fflags)) /\
               read (memory :> bytes8(word_add scheme
                      (word s2n_signature_scheme__minimum_protocol_version)))
                    s = minv /\
               read (memory :> bytes8(word_add scheme
                      (word s2n_signature_scheme__maximum_protocol_version)))
                    s = maxv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_sig_scheme_send_ok_gcc13_O2 v
                         (bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags)
                         minv maxv
                then read X0 s = word 0
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if ~(conn = word 0) /\
               s2n_sig_scheme_send_ok_gcc13_O2 v
                (bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags)
                minv maxv
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
