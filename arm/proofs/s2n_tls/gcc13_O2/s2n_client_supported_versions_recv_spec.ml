(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_supported_versions_recv(conn, extension) in the image: the     *)
(* server's processing of the supported_versions extension of a ClientHello  *)
(* (RFC 8446, 4.2.1), whose data are in the struct s2n_stuffer at extension, *)
(* for the struct s2n_connection at conn.                                    *)
(*                                                                           *)
(* If conn is NULL or its protocol version (see                              *)
(* s2n_connection_get_protocol_version_spec.ml) is at most TLS 1.2 (33), the *)
(* extension is ignored and the result is 0. Otherwise the error is          *)
(* S2N_ERR_NULL for a NULL extension; then the function calls                *)
(* s2n_extensions_client_supported_versions_process with the client and      *)
(* actual protocol versions of the connection as its outputs (see its        *)
(* statement for what it reads, decodes and chooses: the highest version     *)
(* offered, and the highest one offered from the minimum version minv to the *)
(* server protocol version sv), which fails with its own errors, and the     *)
(* errors are S2N_ERR_UNKNOWN_PROTOCOL_VERSION if the client offers no known *)
(* version and S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED if no offered version is *)
(* supported. In all these cases the function resets the client and actual   *)
(* protocol versions to 0 (S2N_UNKNOWN_PROTOCOL_VERSION), queues the alert   *)
(* protocol_version with s2n_queue_reader_unsupported_protocol_version_alert *)
(* (see s2n_client_supported_versions_failed_gcc13_O2 below; the code would  *)
(* turn the error S2N_ERR_SAFETY into S2N_ERR_BAD_MESSAGE, but none of these *)
(* errors is S2N_ERR_SAFETY) and returns -1. Otherwise, in the second        *)
(* ClientHello of a handshake with a HelloRetryRequest (bit 4 of the         *)
(* handshake type, s2n_is_hello_retry_handshake, and a message number above  *)
(* 0), both versions must be TLS 1.3 (34), or the error is                   *)
(* S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED (without reset or alert); and the    *)
(* result is 0. Where no alert is queued (the extension ignored, the         *)
(* versions chosen) the byte reader_alert_out keeps its value alert.         *)
(*                                                                           *)
(* By the lemmas of                                                          *)
(* s2n_extensions_client_supported_versions_process_proof.ml the bytes       *)
(* accepted are tls_supported_versions_client vs with at most 127 versions,  *)
(* those that the RFC's decoder accepts and also the empty list, which is    *)
(* then rejected here (no known version), and on success the actual protocol *)
(* version is the number of a version that the client offers, from minv to   *)
(* sv, and the highest one.                                                  *)
(*                                                                           *)
(* It uses 48 bytes of stack for its frame and 192 more for its callees. The *)
(* statement assumes the invariants of a valid stuffer, as for               *)
(* s2n_extensions_client_supported_versions_process.                         *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_handshake_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_queue_reader_unsupported_protocol_version_alert_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extensions_client_supported_versions_process_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The state after a failure with the error e: the result -1, s2n_errno, the *)
(* client and actual protocol versions reset to 0, and the alert             *)
(* protocol_version (70) queued unless another alert (the old value) was.    *)
(* ------------------------------------------------------------------------- *)

let s2n_client_supported_versions_failed_gcc13_O2 = new_definition
 `s2n_client_supported_versions_failed_gcc13_O2
    (conn:int64) (tlsb:int64) (alert:byte) e s <=>
    read X0 s = word 0xffffffff /\
    read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s = word e /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__client_protocol_version))) s = word 0 /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__actual_protocol_version))) s = word 0 /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__reader_alert_out))) s =
    (if alert = word 0 then word 70 else alert)`;;

let S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension actual mode cv sv htype mnum alert config override
   cpolicy pmin cflags fflags bdata bsize rc wc l pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 240),240))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + got_s2n_unknown_protocol_version),8;
          word(pc + data_s2n_unknown_protocol_version),1;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + got_s2n_unknown_protocol_version),8;
          word(pc + data_s2n_unknown_protocol_version),1;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + got_s2n_unknown_protocol_version),8;
            word(pc + data_s2n_unknown_protocol_version),1;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word 240),240;
                 tlsb,libs2n_tls_size] /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ALL (nonoverlapping
                          ((if override = word 0 then cpolicy else override),
                           s2n_security_policy_size))
                     [word_sub stackpointer (word 240),240;
                      tlsb,libs2n_tls_size]))) /\
     (~(extension = word 0)
      ==> val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          (bdata = word 0 ==> val bsize = 0) /\
          ALL (nonoverlapping (extension,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + got_s2n_unknown_protocol_version),8;
            word(pc + data_s2n_unknown_protocol_version),1;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; conn,s2n_connection_size] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_supported_versions_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__message_number)))
                         s = mnum /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__reader_alert_out))) s =
                    alert /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    read (memory :> bytes8 conn) s = cflags /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         read (memory :> bytes8 config) s = fflags /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes8
                                     (if override = word 0 then cpolicy
                                      else override)) s = pmin))) /\
               (~(extension = word 0)
                ==> read (memory :> bytes64 extension) s = bdata /\
                    read (memory :> bytes32(word_add extension (word 8))) s =
                    bsize /\
                    read (memory :> bytes32(word_add extension (word 24))) s =
                    rc /\
                    read (memory :> bytes32(word_add extension (word 28))) s =
                    wc /\
                    read (memory :> bytelist(word_add bdata (word(val rc)),
                                             val wc - val rc)) s = l) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then read X0 s = word 0
                else if val(s2n_connection_protocol_version_gcc13_O2
                             actual mode cv sv) <= 33 then
                  read X0 s = word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__client_protocol_version))) s =
                  cv /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__actual_protocol_version))) s =
                  actual /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__reader_alert_out))) s = alert
                else if extension = word 0 \/ config = word 0 then
                  s2n_client_supported_versions_failed_gcc13_O2
                    conn tlsb alert S2N_ERR_NULL s
                else if override = word 0 /\ cpolicy = word 0 then
                  s2n_client_supported_versions_failed_gcc13_O2
                    conn tlsb alert S2N_ERR_INVALID_SECURITY_POLICY s
                else if l = [] then
                  s2n_client_supported_versions_failed_gcc13_O2
                    conn tlsb alert S2N_ERR_STUFFER_OUT_OF_DATA s
                else if tls_decode s2n_get_supported_versions_gcc13_O2 l =
                        NONE then
                  s2n_client_supported_versions_failed_gcc13_O2
                    conn tlsb alert S2N_ERR_BAD_MESSAGE s
                else
                  !vs. tls_decode s2n_get_supported_versions_gcc13_O2 l =
                       SOME vs
                       ==> read (memory :> bytes32
                                  (word_add extension (word 24))) s = wc /\
                           (if s2n_client_version_gcc13_O2 vs = 0 then
                              s2n_client_supported_versions_failed_gcc13_O2
                                conn tlsb alert
                                S2N_ERR_UNKNOWN_PROTOCOL_VERSION s
                            else if s2n_selected_version_gcc13_O2
                                     (if bit 2 cflags \/ bit 1 fflags
                                      then MAX (val pmin) 34 else val pmin)
                                     (val sv) vs = 0 then
                              s2n_client_supported_versions_failed_gcc13_O2
                                conn tlsb alert
                                S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED s
                            else
                              read (memory :> bytes8(word_add conn (word
                                     s2n_connection__client_protocol_version)))
                                   s = word(s2n_client_version_gcc13_O2 vs) /\
                              read (memory :> bytes8(word_add conn (word
                                     s2n_connection__actual_protocol_version)))
                                   s =
                              word(s2n_selected_version_gcc13_O2
                                    (if bit 2 cflags \/ bit 1 fflags
                                     then MAX (val pmin) 34 else val pmin)
                                    (val sv) vs) /\
                              read (memory :> bytes8(word_add conn (word
                                     s2n_connection__reader_alert_out))) s =
                              alert /\
                              (if bit 4 htype /\ &0 < ival mnum /\
                                  ~(s2n_client_version_gcc13_O2 vs = 34 /\
                                    s2n_selected_version_gcc13_O2
                                     (if bit 2 cflags \/ bit 1 fflags
                                      then MAX (val pmin) 34 else val pmin)
                                     (val sv) vs = 34)
                               then
                                 read X0 s = word 0xffffffff /\
                                 read (memory :> bytes32
                                        (word_add tlsb (word tls_s2n_errno)))
                                      s =
                                 word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED
                               else read X0 s = word 0))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                        (word s2n_connection__client_protocol_version),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__actual_protocol_version),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__reader_alert_out),1);
                      memory :> bytes(word_add extension (word 24),4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 240),
                                      240)])`;;

let S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
