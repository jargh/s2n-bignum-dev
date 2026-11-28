(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_signature_scheme_validate_for_recv(conn, scheme) in the image:        *)
(* whether the struct s2n_signature_scheme at scheme may be used for the     *)
(* signatures of the struct s2n_connection at conn, by the negotiated        *)
(* protocol version v (the byte actual_protocol_version). For a NULL scheme  *)
(* or a NULL conn the error S2N_ERR_NULL is reported and the result is -1.   *)
(* Otherwise the code calls s2n_signature_scheme_validate_for_send(conn,     *)
(* scheme) (the minimum version minv, and the maximum version maxv with      *)
(* QUIC) and returns -1 if that fails; then the scheme is refused (the error *)
(* S2N_ERR_SAFETY is reported and the result is -1) if maxv is not 0 and v   *)
(* is above it, if v is 0, or, for v above 33 (TLS 1.3), if the 32-bit hash  *)
(* algorithm hash of the scheme is SHA-1 (2) or its 32-bit signature         *)
(* algorithm alg is RSA (1, RSASSA-PKCS1-v1_5); otherwise the result is 0.   *)
(* So the result is 0 just when s2n_sig_scheme_recv_ok_gcc13_O2 below holds  *)
(* of these fields and of QUIC (as s2n_connection_is_quic_enabled gives it,  *)
(* from the flags cflags of the connection and fflags of its configuration   *)
(* config), and every error is S2N_ERR_SAFETY. For TLS 1.3 these are the     *)
(* rules of RFC 8446, 4.2.3 and 4.4.3 that the legacy algorithms (SHA-1) and *)
(* RSASSA-PKCS1-v1_5 are not used in CertificateVerify. The function uses 32 *)
(* bytes of stack for its frame and 32 more for its callee, which the        *)
(* connection, its configuration and the scheme must not overlap, and writes *)
(* s2n-tls's thread-local variables only on the error paths.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_scheme_validate_for_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_signature_scheme__hash_alg"; "s2n_signature_scheme__sig_alg";
   "s2n_signature_scheme__maximum_protocol_version"];;

(* Whether a scheme with the versions minv and maxv, the hash algorithm hash *)
(* and the signature algorithm alg may be used at the version v              *)

let s2n_sig_scheme_recv_ok_gcc13_O2 = new_definition
 `s2n_sig_scheme_recv_ok_gcc13_O2 (v:byte) (quic:bool) (minv:byte)
     (maxv:byte) (hash:int32) (alg:int32) <=>
    s2n_sig_scheme_send_ok_gcc13_O2 v quic minv maxv /\
    (val maxv = 0 \/ val v <= val maxv) /\ ~(val v = 0) /\
    (33 < val v ==> ~(hash = word 2) /\ ~(alg = word 1))`;;

let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn scheme v minv maxv hash alg cflags config fflags pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(scheme = word 0)
      ==> nonoverlapping (scheme,s2n_signature_scheme_size)
                         (word_sub stackpointer (word 64),64)) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 64),64) /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 64),64)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_signature_scheme_validate_for_recv) /\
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
               (~(scheme = word 0)
                ==> read (memory :> bytes8(word_add scheme
                      (word s2n_signature_scheme__minimum_protocol_version)))
                      s = minv /\
                    read (memory :> bytes8(word_add scheme
                      (word s2n_signature_scheme__maximum_protocol_version)))
                      s = maxv /\
                    read (memory :> bytes32(word_add scheme
                      (word s2n_signature_scheme__hash_alg))) s = hash /\
                    read (memory :> bytes32(word_add scheme
                      (word s2n_signature_scheme__sig_alg))) s = alg) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if scheme = word 0 \/ conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_sig_scheme_recv_ok_gcc13_O2 v
                         (bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags)
                         minv maxv hash alg
                then read X0 s = word 0
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)] ,,
           (if ~(scheme = word 0) /\ ~(conn = word 0) /\
               s2n_sig_scheme_recv_ok_gcc13_O2 v
                (bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags)
                minv maxv hash alg
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
