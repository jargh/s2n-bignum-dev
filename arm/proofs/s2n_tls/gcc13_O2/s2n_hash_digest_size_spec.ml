(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_digest_size(alg, out) in the image (at s2n_hash_digest_size_fn,  *)
(* since the layout name s2n_hash_digest_size is the size of the function    *)
(* s2n_hash_digest): the length in bytes of the digests of the hash          *)
(* algorithm alg, a 32-bit s2n_hash_algorithm: 0 for S2N_HASH_NONE (0), 16   *)
(* for MD5 (1), 20 for SHA-1 (2), 28 for SHA-224 (3), 32 for SHA-256 (4), 48 *)
(* for SHA-384 (5), 64 for SHA-512 (6), 36 for MD5_SHA1 (7, an MD5 and a     *)
(* SHA-1 digest together) and 64 for SHAKE256_64 (8), the list               *)
(* s2n_hash_digest_sizes_gcc13_O2 below. If out is not NULL and alg is at    *)
(* most 8, the length is stored in the byte at out and the result is 0.      *)
(* Otherwise the error is reported (s2n_errno becomes                        *)
(* S2N_ERR_PRECONDITION_VIOLATION for a NULL out and                         *)
(* S2N_ERR_HASH_INVALID_ALGORITHM for an alg above 8, the debug information  *)
(* is set and s2n_calculate_stacktrace is called) and the result is -1. The  *)
(* function uses 16 bytes of stack for its frame, and writes the             *)
(* thread-local variables only on its error paths.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_digest_size_fn"; "S2N_ERR_PRECONDITION_VIOLATION";
   "S2N_ERR_HASH_INVALID_ALGORITHM"];;

(* ------------------------------------------------------------------------- *)
(* The digest lengths of the hash algorithms 0 to 8.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_hash_digest_sizes_gcc13_O2 = new_definition
 `s2n_hash_digest_sizes_gcc13_O2 = [0; 16; 20; 28; 32; 48; 64; 36; 64]`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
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
      ==> ALL (nonoverlapping (out,1))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_digest_size_fn) /\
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
                       s = word S2N_ERR_HASH_INVALID_ALGORITHM
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8 out) s =
                  word(EL (val alg) s2n_hash_digest_sizes_gcc13_O2)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if out = word 0 \/ 8 < val alg
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,1)]))`;;

let S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
