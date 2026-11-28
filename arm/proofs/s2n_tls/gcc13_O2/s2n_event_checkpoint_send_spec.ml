(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_event_checkpoint_send(conn, name, role) in the image: reports a       *)
(* timing checkpoint with the name at name (a pointer to a string) and the   *)
(* 8-bit role role of the struct s2n_connection at conn to the subscriber of *)
(* its configuration. For a NULL conn or name the error S2N_ERR_NULL is      *)
(* reported (s2n_errno and the debug information are set and                 *)
(* s2n_calculate_stacktrace is called) and the result is -1. Otherwise, if   *)
(* the configuration config (the pointer at s2n_connection__config) or its   *)
(* checkpoint callback cb (the pointer at                                    *)
(* s2n_config__on_timing_checkpoint_cb) is NULL, the result is 0 and nothing *)
(* is done. Otherwise the current time is read with                          *)
(* s2n_default_monotonic_clock (see its statement; it calls clock_gettime    *)
(* through the PLT) into a local variable set to 0 first; if that fails, the *)
(* result is -1 (no error is reported). Otherwise a struct                   *)
(* s2n_timing_checkpoint (layout below) with name, role and the time t is    *)
(* built on the stack, the callback is called as cb(conn, sub, &checkpoint)  *)
(* with the subscriber sub of the configuration (the pointer at              *)
(* s2n_config__subscriber; config, sub and cb are read again after the       *)
(* clock), and the result is 0.                                              *)
(*                                                                           *)
(* The callback is called through a pointer, so the statement is generic in  *)
(* it: its behaviour is given by the contract below, under which it receives *)
(* the checkpoint with name, role and the time t. The time is not specified  *)
(* (so the result of the last case is 0 or -1). The function uses 80 bytes   *)
(* of stack for its frame and 256 more for its callees, and writes no other  *)
(* memory than the stack, errno (through clock_gettime), the region of the   *)
(* callback and, on the error paths, s2n-tls's thread-local variables.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_default_monotonic_clock_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of the struct s2n_timing_checkpoint, which offsets.ml does not *)
(* have (from gen_offsets.py with the structure added).                      *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_timing_checkpoint_size",24;
  "s2n_timing_checkpoint__name",0;
  "s2n_timing_checkpoint__name_size",8;
  "s2n_timing_checkpoint__role",8;
  "s2n_timing_checkpoint__role_size",1;
  "s2n_timing_checkpoint__timestamp_ns",16;
  "s2n_timing_checkpoint__timestamp_ns_size",8];;

let () = assert (layout "s2n_timing_checkpoint__name" = 0);;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_event_checkpoint_send"; "s2n_connection__config";
   "s2n_config__subscriber"; "s2n_config__on_timing_checkpoint_cb";
   "got_clock_gettime"; "s2n_connection_size"; "s2n_config_size";
   "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The contract of a timing checkpoint callback at f, using at most n bytes  *)
(* of stack: called with a connection conn, a subscriber sub and a pointer   *)
(* cp to a struct s2n_timing_checkpoint in x0, x1 and x2, whose name (at     *)
(* offset 0), role and time are name, role and t, it returns (it has no      *)
(* result) having changed only a region (fr,frl) of its own and n bytes of   *)
(* stack, relying on the region (ea,el) of fixed contents ev (as the         *)
(* contracts of contracts.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_event_checkpoint_send_callback_contract_gcc13_O2 = new_definition
 `s2n_event_checkpoint_send_callback_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (ea:int64) (el:num) (ev:num) (fr:int64)
    (frl:num) <=>
  !conn sub cp name role t returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; ea,el; fr,frl] /\
     ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = sub /\ read X2 s = cp /\
               read (memory :> bytes64 cp) s = name /\
               read (memory :> bytes8(word_add cp
                      (word s2n_timing_checkpoint__role))) s = role /\
               read (memory :> bytes64(word_add cp
                      (word s2n_timing_checkpoint__timestamp_ns))) s = t /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(fr,frl);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

let S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn name role config cb sub pc returnaddress stackpointer tga tlsb cgf
   eloc ea el ev fr frl.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_default_monotonic_clock_clock_gettime_contract cgf eloc ea el ev /\
     (~(cb = word 0)
      ==> s2n_event_checkpoint_send_callback_contract_gcc13_O2 cb 256 pc
            ea el ev fr frl) /\
     ALL (nonoverlapping (word_sub stackpointer (word 336),336))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_clock_gettime),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; fr,frl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_clock_gettime),8; ea,el] /\
     ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word_sub stackpointer (word 336),336; eloc,4] /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word 336),336; eloc,4]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_event_checkpoint_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = name /\
               read (W2 :> bottom_16 :> bottom_8) s = role /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__subscriber))) s = sub /\
                         read (memory :> bytes64(word_add config
                                (word s2n_config__on_timing_checkpoint_cb)))
                              s = cb)) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ name = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if config = word 0 \/ cb = word 0 then
                  read X0 s = word 0
                else
                  read X0 s = word 0 \/ read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ name = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 336),
                                            336)]
            else if config = word 0 \/ cb = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 336),
                                            336)]
            else MAYCHANGE [memory :> bytes(eloc,4); memory :> bytes(fr,frl);
                            memory :> bytes(word_sub stackpointer (word 336),
                                            336)]))`;;

let S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
