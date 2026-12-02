(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_quic_transport_params_send(conn, out) in the image, the send callback *)
(* of the extension type data_s2n_quic_transport_parameters_extension (the   *)
(* quic_transport_parameters extension, RFC 9001, 8.2, whose data are the    *)
(* transport parameters of the endpoint, RFC 9000, 18, given by the          *)
(* application): for a struct s2n_connection at conn and a stuffer out (not  *)
(* NULL), if the blob of the transport parameters of the connection (the     *)
(* struct s2n_blob at s2n_connection__our_quic_transport_parameters, its     *)
(* data pointer qdata and its 32-bit size qsize, s2n_qtps_data_gcc13_O2 and  *)
(* s2n_qtps_size_gcc13_O2 below) is empty it returns 0 and writes nothing,   *)
(* and otherwise it writes the blob to out with s2n_stuffer_write (see its   *)
(* spec) and returns 0 if that succeeds and -1 otherwise.                    *)
(*                                                                           *)
(* The statement is the contracts of the send callbacks of                   *)
(* s2n_extension_send_spec.ml, for the bytes cc of the connection: the data  *)
(* are the qsize bytes qv of the parameters, and if they do not fit (and the *)
(* stuffer is not growable) the error is S2N_ERR_STUFFER_IS_FULL. Those      *)
(* contracts fix only the bytes of the connection and the region (ea,el) of  *)
(* fixed contents ev of the environment, while the parameters are outside    *)
(* the connection: the statement assumes (when qsize is not 0) that their    *)
(* data pointer is not NULL (an invariant of blobs) and that they are in the *)
(* region of the environment, with the contents qv in every state in which   *)
(* that region has the contents ev. It assumes that the connection does not  *)
(* wrap around the end of the address space (so that the blob is not at the  *)
(* address 0, which s2n_stuffer_write would refuse). The function uses 16    *)
(* bytes of stack for its frame and 128 more for its callees.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_quic_transport_params_send";
   "s2n_connection__our_quic_transport_parameters";
   "s2n_connection__our_quic_transport_parameters__data";
   "s2n_connection__our_quic_transport_parameters__size";
   "S2N_ERR_STUFFER_IS_FULL"];;

(* ------------------------------------------------------------------------- *)
(* The data pointer and the size of the blob of the transport parameters in  *)
(* the bytes cc of the connection.                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_qtps_data_gcc13_O2 = new_definition
 `s2n_qtps_data_gcc13_O2 (cc:num):int64 =
    word(cc DIV 2 EXP
         (8 * s2n_connection__our_quic_transport_parameters__data))`;;

let s2n_qtps_size_gcc13_O2 = new_definition
 `s2n_qtps_size_gcc13_O2 (cc:num):int32 =
    word(cc DIV 2 EXP
         (8 * s2n_connection__our_quic_transport_parameters__size))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc qv.
     val conn + s2n_connection_size <= 2 EXP 64 /\
     LENGTH qv = val(s2n_qtps_size_gcc13_O2 cc) /\
     (~(val(s2n_qtps_size_gcc13_O2 cc) = 0)
      ==> ~(s2n_qtps_data_gcc13_O2 cc = word 0) /\
          contained
           (s2n_qtps_data_gcc13_O2 cc,val(s2n_qtps_size_gcc13_O2 cc))
           (ea,el) /\
          (!s. read (memory :> bytes(ea,el)) s = ev
               ==> read (memory :> bytelist(s2n_qtps_data_gcc13_O2 cc,
                                            val(s2n_qtps_size_gcc13_O2 cc)))
                        s = qv))
     ==> s2n_extension_send_send_contract_gcc13_O2
          (word(pc + s2n_quic_transport_params_send)) 256 pc
          tga mmf msf tlsb ea el ev conn cc qv /\
         s2n_extension_send_send_error_contract_gcc13_O2
          (word(pc + s2n_quic_transport_params_send)) 256 pc
          tga mmf msf tlsb ea el ev conn cc qv S2N_ERR_STUFFER_IS_FULL`;;

let S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The extended contracts of s2n_extension_send_spec.ml, for a stuffer       *)
(* anywhere (ins: also handshake.io, as the lists pass it) and the second    *)
(* region (xa,xl), with the same data and error.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_QUIC_TRANSPORT_PARAMS_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc qv.
     val conn + s2n_connection_size <= 2 EXP 64 /\
     LENGTH qv = val(s2n_qtps_size_gcc13_O2 cc) /\
     (~(val(s2n_qtps_size_gcc13_O2 cc) = 0)
      ==> ~(s2n_qtps_data_gcc13_O2 cc = word 0) /\
          contained
           (s2n_qtps_data_gcc13_O2 cc,val(s2n_qtps_size_gcc13_O2 cc))
           (ea,el) /\
          (!s. read (memory :> bytes(ea,el)) s = ev
               ==> read (memory :> bytelist(s2n_qtps_data_gcc13_O2 cc,
                                            val(s2n_qtps_size_gcc13_O2 cc)))
                        s = qv))
     ==> s2n_extension_send_send_xcontract_gcc13_O2
          (word(pc + s2n_quic_transport_params_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc qv /\
         s2n_extension_send_send_error_xcontract_gcc13_O2
          (word(pc + s2n_quic_transport_params_send)) 256 pc
          tga mmf msf tlsb ea el ev xa xl xv ins conn cc qv
          S2N_ERR_STUFFER_IS_FULL`;;

let S2N_QUIC_TRANSPORT_PARAMS_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_QUIC_TRANSPORT_PARAMS_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
