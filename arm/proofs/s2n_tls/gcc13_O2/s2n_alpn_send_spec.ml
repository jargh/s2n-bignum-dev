(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_alpn_send(conn, out) in the image, the send callback of the extension *)
(* type data_s2n_server_alpn_extension (the application_layer_protocol_      *)
(* negotiation extension of a server, RFC 7301, 3.1, whose data is a         *)
(* ProtocolNameList with the one protocol that the server selected): for a   *)
(* struct s2n_connection at conn (not NULL), it takes the length of the      *)
(* NUL-terminated string of the selected protocol, the 256 bytes at          *)
(* s2n_connection__application_protocol, with strlen (through the PLT), and  *)
(* writes to the stuffer out, with s2n_stuffer_write_uint16,                 *)
(* s2n_stuffer_write_uint8 and s2n_stuffer_write_bytes (see their specs),    *)
(* the low byte n of that length plus 1 in 2 bytes (the length of the list), *)
(* then n in one byte (the length of the name) and then the first n bytes of *)
(* the string; the result is 0, or -1 as soon as one of the writers fails.   *)
(*                                                                           *)
(* The statement is the contracts of the send callbacks of                   *)
(* s2n_extension_send_spec.ml, for the bytes cc of the connection, when the  *)
(* buffer of the protocol in cc has a NUL byte (then n is the length of the  *)
(* string, below 256): the data is s2n_alpns_tls_protocol_name_list [p] for  *)
(* the protocol p = s2n_alpns_protocol_gcc13_O2 cc, the bytes before the     *)
(* first NUL, and if it does not fit (and the stuffer is not growable) the   *)
(* error is S2N_ERR_STUFFER_IS_FULL. It assumes that the connection does not *)
(* wrap around the end of the address space (so that the string is not at    *)
(* the address 0, which s2n_stuffer_write_bytes would refuse).               *)
(*                                                                           *)
(* The contracts give the facts of the state about the slots of the GOT of   *)
(* __tls_get_addr, memmove and memset only, so the statement assumes that    *)
(* the environment (the region (ea,el) of fixed contents ev) fixes the slot  *)
(* of strlen as well, as slf (in every state in which the region (ea,el) has *)
(* the contents ev, the slot is slf), and that the function at slf behaves   *)
(* as strlen, the contract s2n_alpns_strlen_contract below (in the style of  *)
(* contracts.ml). The function uses 48 bytes of stack for its frame and 176  *)
(* more for its callees.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_alpn_send"; "got_strlen"; "plt_strlen";
   "s2n_connection__application_protocol";
   "s2n_connection__application_protocol_size"; "S2N_ERR_STUFFER_IS_FULL"];;

(* ------------------------------------------------------------------------- *)
(* The contract of strlen at f: called with a string str in x0 whose n + 1   *)
(* bytes are x, the first n of them not 0 and the last 0, it returns n (in   *)
(* x0), changing no memory, relying on the region (ea,el) of fixed contents  *)
(* ev (as the contracts of contracts.ml).                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_alpns_strlen_contract = new_definition
 `s2n_alpns_strlen_contract (f:int64) (ea:int64) (el:num) (ev:num) <=>
    !str n x returnaddress.
        (!i. i < n ==> ~((x DIV 2 EXP (8 * i)) MOD 256 = 0)) /\
        (x DIV 2 EXP (8 * n)) MOD 256 = 0
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [str] s /\
                  read (memory :> bytes(str,n + 1)) s = x /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress /\
                  read X0 s = word n)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30])`;;

(* ------------------------------------------------------------------------- *)
(* The data of the ALPN extension (RFC 7301, 3.1): a ProtocolNameList, a     *)
(* vector (2 bytes of length, 2 to 2^16-1 bytes) of ProtocolNames, each a    *)
(* vector of bytes (1 byte of length, 1 to 2^8-1 bytes); a server sends a    *)
(* list of one name.                                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_alpns_tls_protocol_name_list = new_definition
 `s2n_alpns_tls_protocol_name_list (ps:(byte list)list) =
    tls_vector 2 (tls_list (tls_vector 1) ps)`;;

let s2n_alpns_tls_protocol_name_list_wf = new_definition
 `s2n_alpns_tls_protocol_name_list_wf (ps:(byte list)list) <=>
    ALL (tls_bounded 1 (2 EXP 8 - 1)) ps /\
    tls_bounded 2 (2 EXP 16 - 1) (tls_list (tls_vector 1) ps)`;;

(* ------------------------------------------------------------------------- *)
(* The selected protocol in the bytes cc of the connection: the number of    *)
(* bytes before the first NUL of the buffer, and those bytes.                *)
(* ------------------------------------------------------------------------- *)

let s2n_alpns_length_gcc13_O2 = new_definition
 `s2n_alpns_length_gcc13_O2 (cc:num) =
    minimal i.
      (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
      MOD 256 = 0`;;

let s2n_alpns_protocol_gcc13_O2 = new_definition
 `s2n_alpns_protocol_gcc13_O2 (cc:num) =
    bytelist_of_num (s2n_alpns_length_gcc13_O2 cc)
     (cc DIV 2 EXP (8 * s2n_connection__application_protocol))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc slf.
     s2n_alpns_strlen_contract slf ea el ev /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_strlen))) s = slf) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
          MOD 256 = 0)
     ==> s2n_extension_send_send_contract_gcc13_O2
          (word(pc + s2n_alpn_send)) 256 pc
          tga mmf msf tlsb ea el ev conn cc
          (s2n_alpns_tls_protocol_name_list
            [s2n_alpns_protocol_gcc13_O2 cc]) /\
         s2n_extension_send_send_error_contract_gcc13_O2
          (word(pc + s2n_alpn_send)) 256 pc
          tga mmf msf tlsb ea el ev conn cc
          (s2n_alpns_tls_protocol_name_list
            [s2n_alpns_protocol_gcc13_O2 cc])
          S2N_ERR_STUFFER_IS_FULL`;;

let S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The extended contracts of s2n_extension_send_spec.ml, for a stuffer       *)
(* anywhere (ins: also handshake.io, as the lists pass it) and the second    *)
(* region (xa,xl), with the same data and error.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ALPN_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc slf.
     s2n_alpns_strlen_contract slf ea el ev /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_strlen))) s = slf) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
          MOD 256 = 0)
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_alpn_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc
          (s2n_alpns_tls_protocol_name_list
            [s2n_alpns_protocol_gcc13_O2 cc]) /\
         s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_alpn_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc
          (s2n_alpns_tls_protocol_name_list
            [s2n_alpns_protocol_gcc13_O2 cc])
          S2N_ERR_STUFFER_IS_FULL`;;

let S2N_ALPN_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ALPN_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
