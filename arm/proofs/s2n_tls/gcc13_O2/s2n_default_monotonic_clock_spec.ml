(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_default_monotonic_clock(data, nanoseconds) in the image: the default  *)
(* monotonic clock of a configuration (a callback of the form of             *)
(* s2n_timer_clock_contract_gcc13_O2 of s2n_timer_start_spec.ml; its context *)
(* data is not read). It calls clock_gettime(4, &ts) through the PLT (4 is   *)
(* CLOCK_MONOTONIC_RAW; its contract is below) with a local struct timespec  *)
(* ts, set to zero first. If clock_gettime returns -1 (a failure), the       *)
(* result is -1 (no error is reported and nothing else is written).          *)
(* Otherwise the 8 bytes at nanoseconds become tv_sec * 10^9 + tv_nsec       *)
(* (modulo 2^64) for the two 64-bit words tv_sec and tv_nsec that            *)
(* clock_gettime has stored in ts, which its contract does not specify (so   *)
(* the statement only says that there are such words), and the result is 0.  *)
(* The pointer nanoseconds is not tested. The function uses 48 bytes of      *)
(* stack for its frame.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_default_monotonic_clock"; "got_clock_gettime";
   "plt_clock_gettime"];;

(* ------------------------------------------------------------------------- *)
(* The contract of clock_gettime(clk, tp) at f, in the style of              *)
(* ../contracts.ml: it returns 0 (in w0; the upper half of x0 is not         *)
(* specified), having stored the time of the clock clk at tp (a struct       *)
(* timespec: the seconds and the nanoseconds, 8 bytes each, whose values the *)
(* contract does not specify), or -1 for a failure, when it sets errno (the  *)
(* 32-bit word at eloc). It may change only the 16 bytes at tp and errno.    *)
(* ------------------------------------------------------------------------- *)

let s2n_default_monotonic_clock_clock_gettime_contract = new_definition
 `s2n_default_monotonic_clock_clock_gettime_contract
    (f:int64) (eloc:int64) (ea:int64) (el:num) (ev:num) <=>
    !clk tp returnaddress.
        ALL (nonoverlapping (tp,16)) [ea,el; eloc,4] /\
        nonoverlapping (eloc,4) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [clk; tp] s /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress /\
                  (read W0 s = word 0 \/ read W0 s = word 0xffffffff))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(tp,16); memory :> bytes(eloc,4)])`;;

let S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!nanoseconds pc returnaddress stackpointer cgf eloc ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     s2n_default_monotonic_clock_clock_gettime_contract cgf eloc ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_clock_gettime),8; ea,el;
          eloc,4] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_clock_gettime),8; ea,el] /\
     ALL (nonoverlapping (nanoseconds,8))
         [word pc,libs2n_size; word_sub stackpointer (word 48),48]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_default_monotonic_clock) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X1 s = nanoseconds /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 /\
                (?sec nsec. read (memory :> bytes64 nanoseconds) s =
                            word_add (word_mul sec (word 1000000000)) nsec) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(nanoseconds,8);
                      memory :> bytes(eloc,4);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`;;

let S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
