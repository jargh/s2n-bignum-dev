(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_check_tls13(cipher_suite, conn, out) in the image, as in              *)
(* s2n_check_tls13_spec.ml (the connection_supported callback of the key     *)
(* exchange method of TLS 1.3, which tells whether the struct                *)
(* s2n_connection at conn uses TLS 1.3: the byte at out (a C bool) becomes 1 *)
(* if the protocol version of the connection, as                             *)
(* s2n_connection_get_protocol_version gives it, is above TLS 1.2 (33), and  *)
(* 0 if not, with the result 0; for a NULL out the error S2N_ERR_NULL is     *)
(* reported and the result is -1), with a precondition that asks less of the *)
(* connection: only the fields that the function reads (the 32-bit mode at   *)
(* 92 and the three bytes from the client protocol version at 161 to the     *)
(* actual one at 163) must not overlap the frame of 32 bytes, not the whole  *)
(* struct, as the contract of the connection_supported callbacks             *)
(* (s2n_kex_supported_spec.ml), which gives the bytes 4 to 904 and 912 to    *)
(* 4280 of the connection, needs. Everything else is as in the statement of  *)
(* s2n_check_tls13_spec.ml.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_check_tls13"; "s2n_connection__actual_protocol_version";
   "s2n_connection__mode"; "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version"; "S2N_TLS12"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_connection__mode" = 92 &&
                 layout "s2n_connection__client_protocol_version" = 161 &&
                 layout "s2n_connection__server_protocol_version" = 162 &&
                 layout "s2n_connection__actual_protocol_version" = 163);;

let S2N_CHECK_TLS13_FIELDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out actual mode cv sv pc returnaddress stackpointer tga tlsb ea el
   ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,1))
           [word pc,libs2n_size; word_sub stackpointer (word 32),32] /\
          (~(conn = word 0)
           ==> ALL (nonoverlapping (word_sub stackpointer (word 32),32))
                [word_add conn (word 92),4; word_add conn (word 161),3]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_check_tls13) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X1 s = conn /\ read X2 s = out /\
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
                    sv) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8 out) s =
                  (if ~(conn = word 0) /\
                      S2N_TLS12 <
                      val(s2n_connection_protocol_version_gcc13_O2
                            actual mode cv sv)
                   then word 1 else word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(out,1);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]))`;;

let S2N_CHECK_TLS13_FIELDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CHECK_TLS13_FIELDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
