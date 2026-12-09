(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_timer_elapsed(config, timer, nanoseconds) in the image: the time      *)
(* elapsed since the timer at timer (a struct s2n_timer, its 64-bit time     *)
(* time0 at 0) was started, by the monotonic clock of the struct s2n_config  *)
(* at config. The clock callback clk at s2n_config__monotonic_clock is       *)
(* called with its context ctx (the pointer at                               *)
(* s2n_config__monotonic_clock_ctx) and the address of a 64-bit local        *)
(* variable, set to 0 first, in which it stores the current time t. If the   *)
(* callback returns a negative int, the error S2N_ERR_CANCELLED is reported  *)
(* (s2n_errno and the debug information are set and s2n_calculate_stacktrace *)
(* is called) and the result is -1; otherwise the 8 bytes at nanoseconds     *)
(* become t - time0 (modulo 2^64) and the result is 0. The fields of the     *)
(* configuration are read without testing config.                            *)
(*                                                                           *)
(* The callback is called through a pointer, with the contract               *)
(* s2n_timer_clock_contract_gcc13_O2 of s2n_timer_start_spec.ml, which does  *)
(* not specify the time t that it stores (so the statement only says that    *)
(* there is one) nor its result (so the result is 0 or -1). The function     *)
(* uses 48 bytes of stack for its frame and 256 more for the callback. The   *)
(* contract has the slot of the GOT of clock_gettime (cgf) as a fact of its  *)
(* precondition, as in s2n_timer_start_spec.ml, and so does the statement.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_timer_elapsed"; "s2n_config__monotonic_clock";
   "s2n_config__monotonic_clock_ctx"; "s2n_config_size";
   "S2N_ERR_CANCELLED"; "got_clock_gettime"];;

let S2N_TIMER_ELAPSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!config timer nanoseconds clk ctx time0 pc returnaddress stackpointer tga
   tlsb ea el ev fr frl cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl ctx cgf /\
     ALL (nonoverlapping (word_sub stackpointer (word 304),304))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_clock_gettime),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; fr,frl; timer,8] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_clock_gettime),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; fr,frl] /\
     ALL (nonoverlapping (fr,frl))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_clock_gettime),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (timer,8)) [word pc,libs2n_size; fr,frl] /\
     ALL (nonoverlapping (nanoseconds,8))
         [word pc,libs2n_size; word_sub stackpointer (word 48),48] /\
     nonoverlapping (config,s2n_config_size)
                    (word_sub stackpointer (word 48),48)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_timer_elapsed) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = config /\ read X1 s = timer /\
               read X2 s = nanoseconds /\
               read (memory :> bytes64(word_add config
                      (word s2n_config__monotonic_clock))) s = clk /\
               read (memory :> bytes64(word_add config
                      (word s2n_config__monotonic_clock_ctx))) s = ctx /\
               read (memory :> bytes64 timer) s = time0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 /\
                (?t. read (memory :> bytes64 nanoseconds) s =
                     word_sub t time0) \/
                read X0 s = word 0xffffffff /\
                read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                     s = word S2N_ERR_CANCELLED))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(nanoseconds,8);
                      memory :> bytes(fr,frl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 304),
                                      304)])`;;

let S2N_TIMER_ELAPSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TIMER_ELAPSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
