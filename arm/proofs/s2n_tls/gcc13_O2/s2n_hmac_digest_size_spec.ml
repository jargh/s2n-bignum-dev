(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_digest_size(alg, out) in the image (at s2n_hmac_digest_size_fn,  *)
(* as for s2n_hash_digest_size): the length in bytes of the digests of the   *)
(* HMAC algorithm alg, a 32-bit s2n_hmac_algorithm, which is that of its     *)
(* hash algorithm: alg itself for S2N_HMAC_NONE (0), MD5 (1), SHA1 (2),      *)
(* SHA224 (3), SHA256 (4), SHA384 (5) and SHA512 (6), and MD5 (1) for        *)
(* SSLv3_MD5 (7) and SHA1 (2) for SSLv3_SHA1 (8). For an alg above 8 the     *)
(* error S2N_ERR_HMAC_INVALID_ALGORITHM is reported; otherwise the function  *)
(* calls s2n_hash_digest_size(hash, out) for that hash algorithm and returns *)
(* 0 if that returns 0 and -1 otherwise (the sign of its result). So: the    *)
(* error S2N_ERR_PRECONDITION_VIOLATION for a NULL out, and otherwise the    *)
(* length of the list s2n_hmac_digest_sizes_gcc13_O2 below (0, 16, 20, 28,   *)
(* 32, 48, 64, 16, 20 for alg 0 to 8) is stored in the byte at out and the   *)
(* result is 0. It uses 16 bytes of stack for its frame and 16 more for      *)
(* s2n_hash_digest_size, and writes the thread-local variables only on its   *)
(* error paths.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_digest_size_fn"; "S2N_ERR_PRECONDITION_VIOLATION";
   "S2N_ERR_HMAC_INVALID_ALGORITHM"];;

(* ------------------------------------------------------------------------- *)
(* The digest lengths of the HMAC algorithms 0 to 8.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_hmac_digest_sizes_gcc13_O2 = new_definition
 `s2n_hmac_digest_sizes_gcc13_O2 = [0; 16; 20; 28; 32; 48; 64; 16; 20]`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!alg out pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,1))
           [word pc,libs2n_size; word_sub stackpointer (word 32),32])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_digest_size_fn) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = alg /\ read X1 s = out /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if 8 < val alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM
                else if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_PRECONDITION_VIOLATION
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8 out) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if 8 < val alg \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,1)]))`;;

let S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
