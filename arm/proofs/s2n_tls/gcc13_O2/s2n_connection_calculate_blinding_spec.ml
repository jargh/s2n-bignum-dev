(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_calculate_blinding(conn, min, max) in the image: the range *)
(* of the delay that the error blinding of the struct s2n_connection at conn *)
(* adds before a connection that has failed is closed (a defence against     *)
(* timing attacks on the errors, which is not part of RFC 8446), as two      *)
(* 64-bit numbers of nanoseconds stored at min and max.                      *)
(*                                                                           *)
(* If conn, min or max is NULL, or the configuration pointer of the          *)
(* connection (the 8 bytes at s2n_connection__config) is NULL, the error     *)
(* S2N_ERR_NULL is reported (s2n_errno and the debug information are set and *)
(* s2n_calculate_stacktrace is called) and the result is -1, with nothing    *)
(* stored. Otherwise the result is 0. The bounds are stored before the       *)
(* configuration is read: 10 seconds at min and 30 seconds at max, unless    *)
(* bit 19 of the first 32-bit word cfw of the configuration (the flag        *)
(* custom_blinding_set, byte 2 bit 3) is set: then max is the 32-bit field   *)
(* mbd of the configuration (s2n_config__max_blinding, in seconds) times     *)
(* 10^9, and min a third of max (rounded down). The function uses 16 bytes   *)
(* of stack for its frame.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_calculate_blinding"; "s2n_connection__config";
   "s2n_config__max_blinding"; "s2n_config_size"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The bounds of the delay in nanoseconds, from the first 32-bit word cfw of *)
(* the configuration and its max_blinding field mbd (seconds): the default   *)
(* range of 10 s to 30 s, or, when bit 19 of cfw is set, a third of mbd      *)
(* seconds (rounded down) to mbd seconds.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_blinding_min_gcc13_O2 = new_definition
 `s2n_blinding_min_gcc13_O2 (cfw:int32) (mbd:int32) =
    if bit 19 cfw then (val mbd * 1000000000) DIV 3 else 10000000000`;;

let s2n_blinding_max_gcc13_O2 = new_definition
 `s2n_blinding_max_gcc13_O2 (cfw:int32) (mbd:int32) =
    if bit 19 cfw then val mbd * 1000000000 else 30000000000`;;

let S2N_CONNECTION_CALCULATE_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn minp maxp cfg cfw mbd pc returnaddress stackpointer tga tlsb ea el
   ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(minp = word 0)
      ==> ALL (nonoverlapping (minp,8))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16;
            tlsb,libs2n_tls_size; ea,el]) /\
     (~(maxp = word 0)
      ==> ALL (nonoverlapping (maxp,8))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16;
            tlsb,libs2n_tls_size; ea,el]) /\
     (~(minp = word 0) /\ ~(maxp = word 0)
      ==> nonoverlapping (minp,8) (maxp,8)) /\
     (~(conn = word 0)
      ==> nonoverlapping (word_add conn (word s2n_connection__config),8)
                         (word_sub stackpointer (word 16),16)) /\
     (~(cfg = word 0)
      ==> nonoverlapping (cfg,s2n_config_size)
                         (word_sub stackpointer (word 16),16)) /\
     (~(cfg = word 0) /\ ~(minp = word 0) /\ ~(maxp = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size)) [minp,8; maxp,8])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_calculate_blinding) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = minp /\ read X2 s = maxp /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg) /\
               (~(conn = word 0) /\ ~(cfg = word 0)
                ==> read (memory :> bytes32 cfg) s = cfw /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__max_blinding))) s = mbd) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ minp = word 0 \/ maxp = word 0 \/
                   cfg = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 maxp) s =
                  word(s2n_blinding_max_gcc13_O2 cfw mbd) /\
                  read (memory :> bytes64 minp) s =
                  word(s2n_blinding_min_gcc13_O2 cfw mbd)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(minp,8); memory :> bytes(maxp,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_CONNECTION_CALCULATE_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_CALCULATE_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
