(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_io_check_read_result(r) in the image classifies the 64-bit signed     *)
(* result r of a read from the peer (of s2n_connection_recv_stuffer,         *)
(* sign-extended): for r > 0 the result is 0 (success) and nothing else      *)
(* changes; for r = 0 (the end of the stream) the error S2N_ERR_CLOSED is    *)
(* reported; for r < 0 it reads errno (the 32-bit word e at the address eloc *)
(* that __errno_location returns, with its contract of                       *)
(* s2n_connection_recv_stuffer_spec.ml) and reports S2N_ERR_IO_BLOCKED if e  *)
(* is EAGAIN (11) and S2N_ERR_IO otherwise. After an error report the result *)
(* is -1. It uses 16 bytes of stack for its frame.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_io_check_read_result"; "got_errno_location"; "plt_errno_location";
   "S2N_ERR_CLOSED"; "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO"];;

let S2N_IO_CHECK_READ_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!r e pc returnaddress stackpointer tga errf eloc tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_io_check_read_result) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = r /\
               read (memory :> bytes32 eloc) s = e /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ival r < &0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  (if e = word 11 then word S2N_ERR_IO_BLOCKED
                   else word S2N_ERR_IO)
                else if r = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_CLOSED
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if &0 < ival r
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_IO_CHECK_READ_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IO_CHECK_READ_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
