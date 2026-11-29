(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_xor_pad_size(alg, out) in the image: the size in bytes of the    *)
(* padded key of the HMAC algorithm alg, a 32-bit s2n_hmac_algorithm, which  *)
(* is the block size of its hash function: 64 for S2N_HMAC_NONE (0), MD5     *)
(* (1), SHA1 (2), SHA224 (3) and SHA256 (4), 128 for SHA384 (5) and SHA512   *)
(* (6), and the sizes 48 for SSLv3_MD5 (7) and 40 for SSLv3_SHA1 (8) of the  *)
(* pads of the SSLv3 MAC, the list s2n_hmac_xor_pad_sizes_gcc13_O2 below. If *)
(* out is NULL the error S2N_ERR_PRECONDITION_VIOLATION is reported, and for *)
(* an alg above 8 the error S2N_ERR_HMAC_INVALID_ALGORITHM (s2n_errno        *)
(* becomes the error code, the debug information is set and                  *)
(* s2n_calculate_stacktrace is called), with the result -1. Otherwise the    *)
(* size is stored in the 16-bit word at out and the result is 0. The         *)
(* function uses 16 bytes of stack for its frame, and writes the             *)
(* thread-local variables only on its error paths.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_xor_pad_size"; "S2N_ERR_PRECONDITION_VIOLATION";
   "S2N_ERR_HMAC_INVALID_ALGORITHM"];;

(* ------------------------------------------------------------------------- *)
(* The sizes of the padded keys of the HMAC algorithms 0 to 8.               *)
(* ------------------------------------------------------------------------- *)

let s2n_hmac_xor_pad_sizes_gcc13_O2 = new_definition
 `s2n_hmac_xor_pad_sizes_gcc13_O2 = [64; 64; 64; 64; 64; 128; 128; 48; 40]`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_XOR_PAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!alg out pc returnaddress stackpointer tga tlsb ea el ev.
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
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,2))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_xor_pad_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = alg /\ read X1 s = out /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_PRECONDITION_VIOLATION
                else if 8 < val alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes16 out) s =
                  word(EL (val alg) s2n_hmac_xor_pad_sizes_gcc13_O2)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if out = word 0 \/ 8 < val alg
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,2)]))`;;

let S2N_HMAC_XOR_PAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_XOR_PAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
