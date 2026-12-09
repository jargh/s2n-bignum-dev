(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_timer_start(config, timer) in the image: starts the timer at timer (a *)
(* struct s2n_timer, the 64-bit time in nanoseconds at 0) with the monotonic *)
(* clock of the struct s2n_config at config: the callback clk at             *)
(* s2n_config__monotonic_clock is called with its context ctx (the pointer   *)
(* at s2n_config__monotonic_clock_ctx) and timer, to store the current time  *)
(* there. If the callback returns a negative int, the error                  *)
(* S2N_ERR_CANCELLED is reported (s2n_errno and the debug information are    *)
(* set and s2n_calculate_stacktrace is called) and the result is -1;         *)
(* otherwise the result is 0. The fields of the configuration are read       *)
(* without testing config.                                                   *)
(*                                                                           *)
(* The callback is called through a pointer, so the statement is generic in  *)
(* it: its behaviour is given by the contract below (in the style of those   *)
(* of contracts.ml), which also serves s2n_timer_elapsed. The time that the  *)
(* callback stores is not specified, nor its result, so the result is 0 or   *)
(* -1. The function uses 16 bytes of stack for its frame and 256 more for    *)
(* the callback. The default clock of the image calls clock_gettime through  *)
(* its slot of the GOT (s2n_default_monotonic_clock_spec.ml), which is in    *)
(* the data of the image and not in the external region (ea,el): the         *)
(* contract has the slot as a fact of its precondition (it holds cgf, the    *)
(* address of clock_gettime) and as a region of its separation facts, and    *)
(* the statement has the same fact, since the callback is called from its    *)
(* state.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_timer_start"; "s2n_config__monotonic_clock";
   "s2n_config__monotonic_clock_ctx"; "s2n_config_size";
   "S2N_ERR_CANCELLED"; "got_clock_gettime"];;

(* ------------------------------------------------------------------------- *)
(* The contract of a monotonic clock callback at f with the context ctx,     *)
(* using at most n bytes of stack: called with ctx in x0 and a pointer out   *)
(* in x1, it returns an int in w0 (negative for a failure; the value is not  *)
(* specified) and may store the time at out. It may change only the 8 bytes  *)
(* at out, a region (fr,frl) of its own (e.g. errno) and n bytes of stack,   *)
(* relying on the region (ea,el) of fixed contents ev (as the contracts of   *)
(* contracts.ml) and on the slot of the GOT of clock_gettime, which holds    *)
(* cgf (the default clock reads it; the contract only restricts the states   *)
(* in which the callback is asked to behave, and is met by any callback      *)
(* that does not read the slot).                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_timer_clock_contract_gcc13_O2 = new_definition
 `s2n_timer_clock_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (ea:int64) (el:num) (ev:num) (fr:int64)
    (frl:num) (ctx:int64) (cgf:int64) <=>
  !out returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_clock_gettime),8; ea,el;
          fr,frl; out,8] /\
     ALL (nonoverlapping (out,8))
         [word pc,libs2n_size; word(pc + got_clock_gettime),8; ea,el;
          fr,frl] /\
     ALL (nonoverlapping (fr,frl))
         [word pc,libs2n_size; word(pc + got_clock_gettime),8; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = out /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(out,8); memory :> bytes(fr,frl);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

let S2N_TIMER_START_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!config timer clk ctx pc returnaddress stackpointer tga tlsb ea el ev fr
   frl cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl ctx cgf /\
     ALL (nonoverlapping (word_sub stackpointer (word 272),272))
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
     ALL (nonoverlapping (timer,8))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_clock_gettime),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; fr,frl] /\
     nonoverlapping (config,s2n_config_size)
                    (word_sub stackpointer (word 16),16)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_timer_start) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = config /\ read X1 s = timer /\
               read (memory :> bytes64(word_add config
                      (word s2n_config__monotonic_clock))) s = clk /\
               read (memory :> bytes64(word_add config
                      (word s2n_config__monotonic_clock_ctx))) s = ctx /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 \/
                read X0 s = word 0xffffffff /\
                read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                     s = word S2N_ERR_CANCELLED))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(timer,8); memory :> bytes(fr,frl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 272),
                                      272)])`;;

let S2N_TIMER_START_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TIMER_START_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
