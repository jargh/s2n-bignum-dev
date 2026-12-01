(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_max_early_data_size(conn, out) in the image: the       *)
(* largest amount of early data (0-RTT, RFC 8446, 4.2.10) for the struct     *)
(* s2n_connection at conn, stored as a 32-bit value at out. If conn or out   *)
(* is NULL, the error S2N_ERR_NULL is reported. Otherwise out is first set   *)
(* to 0, and the limit of the server server_max is taken (as                 *)
(* s2n_early_data_get_server_max_size does it, inlined): the connection's    *)
(* own smax at s2n_connection__server_max_early_data_size if its flag        *)
(* server_max_early_data_size_overridden (bit 10 of the 32-bit word fl at    *)
(* conn) is set, and otherwise the 32-bit cmax at                            *)
(* s2n_config__server_max_early_data_size of the configuration (the pointer  *)
(* cfg at s2n_connection__config), with the error S2N_ERR_NULL for a NULL    *)
(* cfg. Then:                                                                *)
(*                                                                           *)
(*  - if the list of PSKs of the connection (the struct s2n_array at         *)
(*    s2n_connection__psk_params__psk_list: the data pdata, size psize and   *)
(*    growable flag pg of its blob, its 32-bit length len and element size   *)
(*    es) is not empty, its first element is fetched with s2n_array_get (see *)
(*    its statement: the errors of s2n_array_validate, S2N_ERR_SAFETY or     *)
(*    S2N_ERR_INTEGER_OVERFLOW, unless the array is valid,                   *)
(*    s2n_max_early_data_array_ok_gcc13_O2 below), which is the struct       *)
(*    s2n_psk at pdata (S2N_ERR_NULL if pdata is NULL); the value is the     *)
(*    32-bit max_early_data_size pmax of its early data configuration, and   *)
(*    for a server (the 32-bit mode at s2n_connection__mode is S2N_SERVER,   *)
(*    0) and a resumption PSK (its 32-bit type ptype, at the offset          *)
(*    s2n_psk__type = 0, is S2N_PSK_TYPE_RESUMPTION, 0) the smaller of pmax  *)
(*    and server_max;                                                        *)
(*  - if the list is empty, the value is server_max for a server whose       *)
(*    handshake type (the 32-bit htype at                                    *)
(*    s2n_connection__handshake__handshake_type) does not have the flag      *)
(*    NEGOTIATED (1), tested with s2n_handshake_type_check_flag, and 0       *)
(*    otherwise.                                                             *)
(*                                                                           *)
(* The value is s2n_max_early_data_size_gcc13_O2 below; it is stored at out  *)
(* and the result is 0. On errors the result is -1, after s2n_errno and the  *)
(* debug information are set (s2n_array_get sets them itself), and out is 0  *)
(* if conn and out are not NULL. The statement assumes that the connection   *)
(* does not wrap around the end of the address space. The function uses 64   *)
(* bytes of stack for its frame and 112 more for s2n_array_get; the stack is *)
(* apart from the address 0, as s2n_array_get requires.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The field of struct s2n_psk for its type, which offsets.ml does not have  *)
(* (from gen_offsets.py with the structure added).                           *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_psk__type",0;
  "s2n_psk__type_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_get_max_early_data_size"; "s2n_array_get";
   "s2n_handshake_type_check_flag"; "s2n_connection__config";
   "s2n_connection__server_max_early_data_size";
   "s2n_config__server_max_early_data_size"; "s2n_connection__mode";
   "s2n_connection__psk_params__psk_list";
   "s2n_connection__psk_params__psk_list__mem__data";
   "s2n_connection__psk_params__psk_list__mem__size";
   "s2n_connection__psk_params__psk_list__mem__growable";
   "s2n_connection__psk_params__psk_list__len";
   "s2n_connection__psk_params__psk_list__element_size";
   "s2n_connection__handshake__handshake_type";
   "s2n_psk__early_data_config__max_early_data_size"; "s2n_psk_size";
   "s2n_connection_size"; "s2n_config_size"; "libs2n_data";
   "libs2n_data_size"; "S2N_SERVER"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY";
   "S2N_ERR_INTEGER_OVERFLOW"];;

let () = assert (layout "s2n_psk__type" = 0);;

let () =
  if 8 * layout "s2n_connection__server_max_early_data_size_overridden" +
     layout "s2n_connection__server_max_early_data_size_overridden_bit" <> 10
  then failwith "s2n_connection_get_max_early_data_size: the bit of the flag";;

(* ------------------------------------------------------------------------- *)
(* The validity of the array of PSKs that s2n_array_validate checks (for a   *)
(* nonempty array), and the value, for the flags fl, the limits smax and     *)
(* cmax, the length len of the list, the type ptype and the limit pmax of    *)
(* its first PSK, the mode and the handshake type htype.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_max_early_data_array_ok_gcc13_O2 = new_definition
 `s2n_max_early_data_array_ok_gcc13_O2 (psize:int32) (pg:byte) (len:int32)
     (es:int32) <=>
    ~(es = word 0) /\ ~(2 EXP 32 <= val len * val es) /\
    ~(val psize < val len * val es) /\ (psize = word 0 \/ bit 0 pg)`;;

let s2n_max_early_data_size_gcc13_O2 = new_definition
 `s2n_max_early_data_size_gcc13_O2 (fl:int32) (smax:int32) (cmax:int32)
     (len:int32) (ptype:int32) (pmax:int32) (mode:int32) (htype:int32) =
    if ~(len = word 0) then
      if mode = word S2N_SERVER /\ ptype = word 0 then
        (if val pmax <= val (if bit 10 fl then smax else cmax) then pmax
         else if bit 10 fl then smax else cmax)
      else pmax
    else if mode = word S2N_SERVER /\ ~bit 0 htype then
      (if bit 10 fl then smax else cmax)
    else word 0`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out fl cfg cmax smax pdata psize pg len es ptype pmax mode htype
   pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
              [word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size] /\
          (~bit 10 fl /\ ~(cfg = word 0)
           ==> nonoverlapping (cfg,s2n_config_size)
                              (word_sub stackpointer (word 176),176)) /\
          (~(len = word 0) /\ ~(pdata = word 0)
           ==> ALL (nonoverlapping (pdata,s2n_psk_size))
                   [word_sub stackpointer (word 176),176;
                    tlsb,libs2n_tls_size])) /\
     (~(conn = word 0) /\ ~(out = word 0)
      ==> ALL (nonoverlapping (out,4))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
               ea,el; conn,s2n_connection_size] /\
          (~bit 10 fl /\ ~(cfg = word 0)
           ==> nonoverlapping (out,4) (cfg,s2n_config_size)) /\
          (~(len = word 0) /\ ~(pdata = word 0)
           ==> nonoverlapping (out,4) (pdata,s2n_psk_size)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_max_early_data_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = fl /\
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
                    len /\
                    read (memory :> bytes32(word_add conn
                     (word
                      s2n_connection__psk_params__psk_list__element_size)))
                         s = es /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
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
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~bit 10 fl /\ cfg = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes32 out) s = word 0
                else if ~(len = word 0) /\
                        ~s2n_max_early_data_array_ok_gcc13_O2 psize pg len es
                then
                  read X0 s = word 0xffffffff /\
                  (read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_SAFETY \/
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_INTEGER_OVERFLOW) /\
                  read (memory :> bytes32 out) s = word 0
                else if ~(len = word 0) /\ pdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes32 out) s = word 0
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 out) s =
                  s2n_max_early_data_size_gcc13_O2 fl smax cmax len ptype pmax
                    mode htype))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 176),
                                            176)]
            else MAYCHANGE [memory :> bytes(out,4);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 176),
                                            176)]))`;;

let S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
