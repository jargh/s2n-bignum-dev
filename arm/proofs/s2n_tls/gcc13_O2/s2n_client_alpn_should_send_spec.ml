(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_alpn_should_send(conn) in the image: whether a client has      *)
(* application protocols to offer (the should_send callback of the           *)
(* application_layer_protocol_negotiation extension of a client, RFC 7301,   *)
(* and the test that s2n_client_npn_recv uses): the result, a C bool, is     *)
(* true if the list of protocols of the struct s2n_connection at conn, the   *)
(* struct s2n_blob that s2n_connection_get_protocol_preferences(conn, &p)    *)
(* gives (see its statement: the blob at s2n_connection__application_        *)
(* protocols_overridden if its size osize, the 32-bit field at 4048, is not  *)
(* 0, and otherwise that of the configuration config, the blob at            *)
(* s2n_config__application_protocols, 56), is not empty (its 32-bit size at  *)
(* 8 is not 0) and its data pointer (at 0) is not NULL. It is false if that  *)
(* call fails, which it does (reporting S2N_ERR_NULL, which stays in s2n_    *)
(* errno) only for a NULL config when osize is 0. The statement is for a     *)
(* conn that is not NULL. The function uses 32 bytes of stack for its frame  *)
(* and 16 more for the callee, and assumes that the stack does not contain   *)
(* the address 0 (the range word 0,1 among those disjoint from it), as the   *)
(* callee tests its output pointer in the frame for NULL, and that the blob  *)
(* and the fields that the call reads do not overlap s2n-tls's thread-local  *)
(* variables, which the callee may write. The function writes no other       *)
(* memory than that and the frame.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_preferences_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_alpn_should_send"; "s2n_connection__config";
   "s2n_connection__application_protocols_overridden";
   "s2n_connection__application_protocols_overridden__size";
   "s2n_config__application_protocols"; "S2N_ERR_NULL"];;

let () = assert
 (layout "s2n_connection__application_protocols_overridden" = 4040 &&
  layout "s2n_connection__application_protocols_overridden__size" =
  4048 &&
  layout "s2n_config__application_protocols" = 56 &&
  layout "s2n_connection__config" = 8);;

let S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn osize config bdata bsz pc returnaddress stackpointer tga tlsb ea el
   ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; word_add conn (word 4048),4;
          word_add conn (word 8),8] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(osize = word 0)
      ==> ALL (nonoverlapping (word_add conn (word 4040),8))
           [word_sub stackpointer (word 48),48; tlsb,libs2n_tls_size] /\
          nonoverlapping (word_add conn (word 4048),4) (tlsb,libs2n_tls_size))
     /\
     (osize = word 0 /\ ~(config = word 0)
      ==> ALL (nonoverlapping (word_add config (word 56),8))
           [word_sub stackpointer (word 48),48; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (word_add config (word 64),4))
           [word_sub stackpointer (word 48),48; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_alpn_should_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn (word 4048))) s =
               osize /\
               read (memory :> bytes64(word_add conn (word 8))) s = config /\
               (~(osize = word 0)
                ==> read (memory :> bytes64(word_add conn (word 4040))) s =
                    bdata) /\
               (osize = word 0 /\ ~(config = word 0)
                ==> read (memory :> bytes64(word_add config (word 56))) s =
                    bdata /\
                    read (memory :> bytes32(word_add config (word 64))) s =
                    bsz) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if osize = word 0 /\ config = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if osize = word 0 then
                  read X0 s = (if ~(bsz = word 0) /\ ~(bdata = word 0)
                               then word 1 else word 0)
                else
                  read X0 s = (if ~(bdata = word 0) then word 1 else word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`;;

let S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
