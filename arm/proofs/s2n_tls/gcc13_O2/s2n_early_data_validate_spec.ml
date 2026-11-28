(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_early_data_validate(conn) in the image: whether the early data        *)
(* (0-RTT) that the client of the struct s2n_connection at conn offered can  *)
(* be accepted with the PSK the handshake has chosen, as RFC 8446, 4.2.10    *)
(* requires of a server: the PSK must be the first one the client offered,   *)
(* and the TLS version, the cipher suite and the ALPN protocol must be those *)
(* associated with the PSK. In order, the function reports S2N_ERR_NULL if   *)
(* conn is NULL, if the pointer secure at s2n_connection__secure is NULL or  *)
(* if no PSK is chosen (the pointer psk at                                   *)
(* s2n_connection__psk_params__chosen_psk is NULL), and S2N_ERR_SAFETY if    *)
(* the index widx of the chosen PSK among those of the client (the 16-bit    *)
(* field s2n_connection__psk_params__chosen_psk_wire_index) is not 0, if the *)
(* early data configuration of the PSK (the struct s2n_early_data_config at  *)
(* s2n_psk__early_data_config of the struct s2n_psk at psk) allows no early  *)
(* data (its 32-bit max_early_data_size maxed is 0), if its protocol version *)
(* (the byte pv) is not the protocol version of the connection (computed by  *)
(* s2n_connection_get_protocol_version, see its statement), if its cipher    *)
(* suite (the pointer cs) is not that of the connection (the pointer scs at  *)
(* the start of the struct s2n_crypto_parameters at secure), or if the ALPN  *)
(* protocols differ. For the last test, the length n of the NUL-terminated   *)
(* protocol of the connection (the 256 bytes ap at                           *)
(* s2n_connection__application_protocol) is computed with strlen (through    *)
(* the PLT), and the application protocol of the PSK (the blob of size psz   *)
(* and data pdata in its early data configuration, which holds the name and  *)
(* a NUL) must be empty (n = 0 and psz = 0), or have the size n + 1 and,     *)
(* unless n = 0, the n bytes pal at pdata equal to those of the connection's *)
(* protocol, which s2n_constant_time_equals compares (it is false for a NULL *)
(* pdata). s2n_early_data_ok_gcc13_O2 below is the condition of success,     *)
(* with the result 0; on errors the result is -1, and s2n_errno and the      *)
(* debug information are set (and s2n_calculate_stacktrace is called).       *)
(*                                                                           *)
(* The function writes s2n-tls's thread-local variables only on errors. It   *)
(* uses 48 bytes of stack for its frame; its callees use none. The statement *)
(* assumes that the protocol of the connection has a NUL byte, that the      *)
(* connection does not wrap around the end of the address space, and the     *)
(* contract of strlen of s2n_alpn_send_spec.ml for the function slf at the   *)
(* slot of the GOT got_strlen. The offset of the early data configuration in *)
(* the struct s2n_psk and its fields, which offsets.ml does not have, are    *)
(* installed below (from gen_offsets.py with the structure added).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_spec.ml";;

install_layout [
  "s2n_psk_size",168;
  "s2n_psk__early_data_config",96;
  "s2n_psk__early_data_config_size",64;
  "s2n_psk__early_data_config__max_early_data_size",96;
  "s2n_psk__early_data_config__max_early_data_size_size",4;
  "s2n_psk__early_data_config__protocol_version",100;
  "s2n_psk__early_data_config__protocol_version_size",1;
  "s2n_psk__early_data_config__cipher_suite",104;
  "s2n_psk__early_data_config__cipher_suite_size",8;
  "s2n_psk__early_data_config__application_protocol__data",112;
  "s2n_psk__early_data_config__application_protocol__data_size",8;
  "s2n_psk__early_data_config__application_protocol__size",120;
  "s2n_psk__early_data_config__application_protocol__size_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_early_data_validate"; "got_strlen"; "plt_strlen";
   "s2n_connection__secure"; "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__psk_params__chosen_psk_wire_index";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__application_protocol";
   "s2n_connection__application_protocol_size"; "s2n_connection_size";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

let () =
  if layout "s2n_crypto_parameters__cipher_suite" <> 0 ||
     layout "s2n_connection__application_protocol_size" <> 256 ||
     exists (fun f -> layout("s2n_psk__early_data_config__" ^ f) <>
                      layout "s2n_psk__early_data_config" +
                      layout("s2n_early_data_config__" ^ f))
       ["max_early_data_size"; "protocol_version"; "cipher_suite";
        "application_protocol__data"; "application_protocol__size"]
  then failwith "s2n_early_data_validate: the layout of the fields";;

(* ------------------------------------------------------------------------- *)
(* The length of the protocol in the 256 bytes ap (the index of the first    *)
(* NUL), the test of the ALPN protocols, and the condition of success, with  *)
(* ver the protocol version of the connection.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_early_data_alpn_length_gcc13_O2 = new_definition
 `s2n_early_data_alpn_length_gcc13_O2 (ap:num) =
    minimal i. (ap DIV 2 EXP (8 * i)) MOD 256 = 0`;;

let s2n_early_data_alpn_ok_gcc13_O2 = new_definition
 `s2n_early_data_alpn_ok_gcc13_O2 (ap:num) (psz:int32) (pdata:int64)
     (pal:byte list) <=>
    s2n_early_data_alpn_length_gcc13_O2 ap = 0 /\ psz = word 0 \/
    val psz = s2n_early_data_alpn_length_gcc13_O2 ap + 1 /\
    (s2n_early_data_alpn_length_gcc13_O2 ap = 0 \/
     ~(pdata = word 0) /\
     pal = bytelist_of_num (s2n_early_data_alpn_length_gcc13_O2 ap) ap)`;;

let s2n_early_data_ok_gcc13_O2 = new_definition
 `s2n_early_data_ok_gcc13_O2 (secure:int64) (psk:int64) (widx:int16)
     (maxed:int32) (pv:byte) (ver:byte) (cs:int64) (scs:int64) (ap:num)
     (psz:int32) (pdata:int64) (pal:byte list) <=>
    ~(secure = word 0) /\ ~(psk = word 0) /\ widx = word 0 /\
    ~(maxed = word 0) /\ pv = ver /\ cs = scs /\
    s2n_early_data_alpn_ok_gcc13_O2 ap psz pdata pal`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure psk widx actual mode cv sv ap scs maxed pv cs pdata psz pal
   pc returnaddress stackpointer tga slf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 48),48) /\
          (?i. i < s2n_connection__application_protocol_size /\
               (ap DIV 2 EXP (8 * i)) MOD 256 = 0) /\
          (~(secure = word 0)
           ==> nonoverlapping (secure,8)
                              (word_sub stackpointer (word 48),48)) /\
          (~(psk = word 0)
           ==> nonoverlapping (psk,s2n_psk_size)
                              (word_sub stackpointer (word 48),48) /\
               nonoverlapping (pdata,s2n_early_data_alpn_length_gcc13_O2 ap)
                              (word_sub stackpointer (word 48),48)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_early_data_validate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = secure /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__psk_params__chosen_psk))) s =
                    psk /\
                    read (memory :> bytes16(word_add conn
                     (word s2n_connection__psk_params__chosen_psk_wire_index)))
                         s = widx /\
                    read (memory :> bytes8(word_add conn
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
                    read (memory :> bytes(word_add conn
                           (word s2n_connection__application_protocol),
                           s2n_connection__application_protocol_size)) s =
                    ap) /\
               (~(conn = word 0) /\ ~(secure = word 0)
                ==> read (memory :> bytes64 secure) s = scs) /\
               (~(conn = word 0) /\ ~(psk = word 0)
                ==> read (memory :> bytes32(word_add psk
                      (word s2n_psk__early_data_config__max_early_data_size)))
                         s = maxed /\
                    read (memory :> bytes8(word_add psk
                      (word s2n_psk__early_data_config__protocol_version))) s =
                    pv /\
                    read (memory :> bytes64(word_add psk
                      (word s2n_psk__early_data_config__cipher_suite))) s =
                    cs /\
                    read (memory :> bytes64(word_add psk
                (word s2n_psk__early_data_config__application_protocol__data)))
                         s = pdata /\
                    read (memory :> bytes32(word_add psk
                (word s2n_psk__early_data_config__application_protocol__size)))
                         s = psz /\
                    read (memory :> bytelist
                           (pdata,s2n_early_data_alpn_length_gcc13_O2 ap)) s =
                    pal) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 \/ psk = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
                          (s2n_connection_protocol_version_gcc13_O2
                            actual mode cv sv)
                          cs scs ap psz pdata pal then
                  read X0 s = word 0
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/
               ~s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
                 (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
                 cs scs ap psz pdata pal
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 48),
                                            48)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),
                                            48)]))`;;

let S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
