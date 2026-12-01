(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_async_offload_op_free(op) in the image, for the struct                *)
(* s2n_async_offload_op at op (120 bytes; the layout below): for a NULL op   *)
(* the error S2N_ERR_NULL is reported and the result is -1. Otherwise, if    *)
(* the callback op_data_free fp (the function pointer at offset 24) is NULL  *)
(* the result is 0 and nothing changes; if not, fp is called with op (blr),  *)
(* and if it returns 0 the 120 bytes of the struct are zeroed and the result *)
(* is 0, and otherwise the result is -1 (the struct is not zeroed).          *)
(*                                                                           *)
(* The callback is a contract hypothesis of a fixed form                     *)
(* (s2n_async_offload_free_contract_gcc13_O2 below, as for the callbacks of  *)
(* s2n_extension_send_spec.ml): called with op in x0, it returns the 32-bit  *)
(* result r in w0 (a parameter, to be instantiated by the callers for the    *)
(* actual callback), using at most n bytes of stack and changing no memory   *)
(* but the region (cr,cl), apart from the code; it may rely on the           *)
(* environment of the error reports. The function uses 32 bytes of stack for *)
(* its frame and, below it, the n bytes of the callback.                     *)
(*                                                                           *)
(* The layout of struct s2n_async_offload_op, which offsets.ml has only      *)
(* inside the connection, is installed here (from gen_offsets.py with the    *)
(* structure added).                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

install_layout [
  "s2n_async_offload_op_size",120;
  "s2n_async_offload_op__type",0;
  "s2n_async_offload_op__async_state",4;
  "s2n_async_offload_op__conn",8;
  "s2n_async_offload_op__perform",16;
  "s2n_async_offload_op__op_data_free",24;
  "s2n_async_offload_op__op_data",32];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_async_offload_op_free"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_NULL"];;

let () = assert
 (layout "s2n_connection__async_offload_op_size" = 120 &&
  layout "s2n_connection__async_offload_op__op_data_free" -
  layout "s2n_connection__async_offload_op" = 24);;

(* ------------------------------------------------------------------------- *)
(* The contract of an op_data_free callback at f for the operation op: it    *)
(* returns r in w0, using at most n bytes of stack and changing no memory    *)
(* but the region (cr,cl).                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_async_offload_free_contract_gcc13_O2 = new_definition
 `s2n_async_offload_free_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num)
    (ev:num) (op:int64) (cr:int64) (cl:num) (r:int32) <=>
  !returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(op = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; cr,cl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = op /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               ?x. read X0 s = x /\ word_zx x:int32 = r)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(cr,cl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!op fp r n cr cl pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     (~(op = word 0) /\ ~(fp = word 0)
      ==> s2n_async_offload_free_contract_gcc13_O2 fp n pc tga tlsb ea el ev
            op cr cl r) /\
     ALL (nonoverlapping (word_sub stackpointer (word(n + 32)),n + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; cr,cl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     nonoverlapping (cr,cl) (word pc,libs2n_size) /\
     (~(op = word 0)
      ==> ALL (nonoverlapping (op,s2n_async_offload_op_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(n + 32)),n + 32;
            tlsb,libs2n_tls_size; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_async_offload_op_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = op /\
               (~(op = word 0)
                ==> read (memory :> bytes64(word_add op
                           (word s2n_async_offload_op__op_data_free))) s =
                    fp) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if op = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if fp = word 0 then
                  read X0 s = word 0
                else if r = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes(op,s2n_async_offload_op_size)) s = 0
                else
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if op = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else if fp = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(op,s2n_async_offload_op_size);
                            memory :> bytes(cr,cl);
                            memory :> bytes(word_sub stackpointer
                                             (word(n + 32)),n + 32)]))`;;

let S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
