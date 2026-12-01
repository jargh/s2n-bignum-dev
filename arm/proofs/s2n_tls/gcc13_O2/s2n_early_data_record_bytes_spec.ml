(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_early_data_record_bytes(conn, data_len) in the image: the accounting  *)
(* of the early data (0-RTT, RFC 8446, 4.2.10) that the struct               *)
(* s2n_connection at conn reads or writes, data_len (a 64-bit signed n)      *)
(* bytes at a time, against the largest amount allowed. If conn is NULL, the *)
(* error S2N_ERR_NULL is reported. If n is negative (bit 63) or the records  *)
(* are not early data (s2n_is_early_data_io, see its statement and           *)
(* s2n_early_data_io_gcc13_O2, for the message type mt of the handshake),    *)
(* the result is 0 and nothing is changed. Otherwise the 64-bit count eb of  *)
(* bytes of early data at s2n_connection__early_data_bytes is increased by   *)
(* n: if the sum overflows 64 bits, the count becomes 2^64 - 1 and the error *)
(* S2N_ERR_INTEGER_OVERFLOW is reported; otherwise the count becomes eb + n, *)
(* and the limit is computed by s2n_connection_get_max_early_data_size into  *)
(* a 32-bit variable of the frame, cleared first (see its statement for the  *)
(* fields it reads and for the value s2n_max_early_data_size_gcc13_O2): if   *)
(* that fails (a NULL configuration or first PSK, or an invalid list of      *)
(* PSKs) the result is -1 with the error code it set, and if the new count   *)
(* exceeds the limit the error S2N_ERR_MAX_EARLY_DATA_SIZE is reported;      *)
(* otherwise the result is 0. For an error the result is -1, after s2n_errno *)
(* and the debug information are set and s2n_calculate_stacktrace is called. *)
(*                                                                           *)
(* The statement assumes the bounds of the indices of the table of           *)
(* handshakes (as the statement of s2n_conn_get_current_message_type) and    *)
(* that the connection does not wrap around the end of the address space.    *)
(* The function uses 48 bytes of stack for its frame and 176 more for its    *)
(* callees; the stack is apart from the address 0 (as s2n_array_get          *)
(* requires).                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_early_data_io_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_max_early_data_size_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_early_data_record_bytes"; "s2n_is_early_data_io";
   "s2n_connection_get_max_early_data_size";
   "s2n_connection__early_data_bytes"; "S2N_ERR_NULL";
   "S2N_ERR_INTEGER_OVERFLOW"; "S2N_ERR_MAX_EARLY_DATA_SIZE"];;

let S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn n eb fl mode eds sm htype mn hs12 cfg cmax smax pdata psize pg plen
   es ptype pmax pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ val htype < 256 /\ val mn < 32 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 224),224))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               word_sub stackpointer (word 224),224; tlsb,libs2n_tls_size;
               ea,el] /\
          (~(cfg = word 0)
           ==> ALL (nonoverlapping (cfg,s2n_config_size))
                   [word_sub stackpointer (word 224),224;
                    conn,s2n_connection_size]) /\
          (~(pdata = word 0)
           ==> ALL (nonoverlapping (pdata,s2n_psk_size))
                   [word_sub stackpointer (word 224),224;
                    tlsb,libs2n_tls_size; conn,s2n_connection_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_early_data_record_bytes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = n /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__early_data_bytes))) s =
                    eb /\
                    read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s = eds /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__message_number)))
                         s = mn /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__server_max_early_data_size))) s =
                    smax /\
                    read (memory :> bytes64(word_add conn
                     (word s2n_connection__psk_params__psk_list__mem__data)))
                         s = pdata /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__psk_params__psk_list__mem__size)))
                         s = psize /\
                    read (memory :> bytes8(word_add conn
                     (word
                      s2n_connection__psk_params__psk_list__mem__growable)))
                         s = pg /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__psk_params__psk_list__len))) s =
                    plen /\
                    read (memory :> bytes32(word_add conn
                     (word
                      s2n_connection__psk_params__psk_list__element_size)))
                         s = es /\
                    (~(cfg = word 0)
                     ==> read (memory :> bytes32(word_add cfg
                          (word s2n_config__server_max_early_data_size))) s =
                         cmax) /\
                    (~(pdata = word 0)
                     ==> read (memory :> bytes32 pdata) s = ptype /\
                         read (memory :> bytes32(word_add pdata
                          (word
                           s2n_psk__early_data_config__max_early_data_size)))
                              s = pmax)) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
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
                else if bit 63 n \/
                        ~s2n_early_data_io_gcc13_O2
                          (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                            (val mn)) fl mode eds then
                  read X0 s = word 0
                else if 2 EXP 64 <= val eb + val n then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__early_data_bytes))) s =
                  word 0xffffffffffffffff
                else
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__early_data_bytes))) s =
                  word_add eb n /\
                  (if ~bit 10 fl /\ cfg = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else if ~(plen = word 0) /\
                           ~s2n_max_early_data_array_ok_gcc13_O2 psize pg plen
                             es then
                     read X0 s = word 0xffffffff /\
                     (read (memory :> bytes32
                             (word_add tlsb (word tls_s2n_errno))) s =
                      word S2N_ERR_SAFETY \/
                      read (memory :> bytes32
                             (word_add tlsb (word tls_s2n_errno))) s =
                      word S2N_ERR_INTEGER_OVERFLOW)
                   else if ~(plen = word 0) /\ pdata = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else if val(s2n_max_early_data_size_gcc13_O2 fl smax cmax
                                 plen ptype pmax mode htype) <
                           val eb + val n then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_MAX_EARLY_DATA_SIZE
                   else read X0 s = word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           (if conn = word 0
            then MAYCHANGE [X18] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 224),
                                            224)]
            else if bit 63 n \/
                    ~s2n_early_data_io_gcc13_O2
                      (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                        (val mn)) fl mode eds
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 224),
                                            224)]
            else MAYCHANGE [X18] ,,
                 MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__early_data_bytes),8);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 224),
                                            224)]))`;;

let S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
