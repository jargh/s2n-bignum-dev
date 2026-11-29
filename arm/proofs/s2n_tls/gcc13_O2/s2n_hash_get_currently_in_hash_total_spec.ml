(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_get_currently_in_hash_total(state, out) in the image, for the    *)
(* struct s2n_hash_state at st (with rdy the byte of the flag                *)
(* is_ready_for_input, at s2n_hash_state__is_ready_for_input, offset 12, and *)
(* cih the 64-bit number of bytes absorbed, at                               *)
(* s2n_hash_state__currently_in_hash, offset 16): if st is NULL the error    *)
(* S2N_ERR_NULL is reported, if out is NULL the error                        *)
(* S2N_ERR_PRECONDITION_VIOLATION, and if the state is not ready for input   *)
(* (rdy is 0) the error S2N_ERR_HASH_NOT_READY, with the result -1;          *)
(* otherwise cih is stored in the 64-bit word at out and the result is 0.    *)
(* For a state that is consistent with (alg, bs, ready)                      *)
(* (s2n_hash_state_gcc13_O2 of s2n_hash_new_spec.ml) cih is word(LENGTH bs). *)
(* The function uses 16 bytes of stack, and writes the thread-local          *)
(* variables only on its error paths.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_get_currently_in_hash_total"; "S2N_ERR_NULL";
   "S2N_ERR_PRECONDITION_VIOLATION"; "S2N_ERR_HASH_NOT_READY"];;

let S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st out rdy cih pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(st = word 0)
      ==> nonoverlapping (st,56) (word_sub stackpointer (word 16),16)) /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_get_currently_in_hash_total) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = out /\
               (~(st = word 0)
                ==> read (memory :> bytes8(word_add st (word 12))) s = rdy /\
                    read (memory :> bytes64(word_add st (word 16))) s = cih) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if st = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_PRECONDITION_VIOLATION
                else if rdy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_NOT_READY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s = cih))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if st = word 0 \/ out = word 0 \/ rdy = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,8)]))`;;

let S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
