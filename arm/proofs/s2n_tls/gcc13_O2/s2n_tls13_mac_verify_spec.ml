(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_mac_verify(keys, finished_verify, wire_verify) in the image:    *)
(* the check of a received verify_data against the expected one (RFC 8446,   *)
(* 4.4.4: recipients of Finished messages MUST verify that the contents are  *)
(* correct), for the struct s2n_tls13_keys at keys (see                      *)
(* s2n_tls13_keys_init_spec.ml) and the structs s2n_blob at fv (the expected *)
(* verify_data, with data fdata) and wire (the received one, with data wdata *)
(* and the 32-bit size wsize):                                               *)
(*                                                                           *)
(*  - if wdata is NULL the error S2N_ERR_NULL is reported;                   *)
(*  - otherwise if wsize is not the length kz of the digests of the keys     *)
(*    (the byte at 8) the error S2N_ERR_SAFETY is reported;                  *)
(*  - otherwise the wsize bytes lf at fdata and lw at wdata are compared     *)
(*    with s2n_constant_time_equals (see its spec file), and if they differ  *)
(*    (for fdata not NULL and wsize not 0) the error S2N_ERR_BAD_FINISHED is *)
(*    reported;                                                              *)
(*                                                                           *)
(* the result is -1 on an error and 0 otherwise. The size of fv is not read. *)
(* The function uses 16 bytes of stack, and writes the thread-local block    *)
(* only on its error paths.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_mac_verify"; "s2n_constant_time_equals"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"; "S2N_ERR_BAD_FINISHED"];;

let S2N_TLS13_MAC_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!keys fv wire kz fdata wdata wsize lf lw pc returnaddress stackpointer tga
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; word_add keys (word 8),1; fv,8;
          wire,12; fdata,val wsize; wdata,val wsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_mac_verify) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = keys /\ read X1 s = fv /\ read X2 s = wire /\
               read (memory :> bytes8(word_add keys (word 8))) s = kz /\
               read (memory :> bytes64 fv) s = fdata /\
               read (memory :> bytes64 wire) s = wdata /\
               read (memory :> bytes32(word_add wire (word 8))) s = wsize /\
               read (memory :> bytelist(fdata,val wsize)) s = lf /\
               read (memory :> bytelist(wdata,val wsize)) s = lw /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if wdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(val wsize = val kz) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if wsize = word 0 \/ ~(fdata = word 0) /\ lf = lw then
                  read X0 s = word 0
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_FINISHED))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_MAC_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS13_MAC_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
