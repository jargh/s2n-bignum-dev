(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_get_hash_state_ptr.constprop.0 (the layout name drops the   *)
(* suffix) in the image, with the arguments conn, alg and out: the address   *)
(* of the hash state of the 32-bit s2n_hash_algorithm alg in the handshake   *)
(* hashes hs (the pointer at s2n_connection__handshake__hashes) of the       *)
(* struct s2n_connection at conn. If conn or hs is NULL the error            *)
(* S2N_ERR_NULL is reported, and for an algorithm that is not one of 1 to 7  *)
(* (MD5, SHA-1, SHA-224, SHA-256, SHA-384, SHA-512 and MD5_SHA1;             *)
(* S2N_HASH_NONE (0) and SHAKE256_64 (8) have no state) the error            *)
(* S2N_ERR_HASH_INVALID_ALGORITHM; the result is then -1 and nothing is      *)
(* stored. Otherwise the address of the state, hs + 56 * (alg - 1) (the      *)
(* fields md5 to md5_sha1 of struct s2n_handshake_hashes, see                *)
(* s2n_handshake_hashes_new_spec.ml), is stored in the 64-bit word at out    *)
(* and the result is 0. It uses 16 bytes of stack for its frame, and writes  *)
(* the thread-local variables only on its error paths.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_get_hash_state_ptr"; "s2n_connection__handshake__hashes";
   "s2n_handshake_hashes__md5"; "S2N_ERR_NULL";
   "S2N_ERR_HASH_INVALID_ALGORITHM"];;

let S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn alg out hs pc returnaddress stackpointer tga tlsb ea el ev.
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
     (~(conn = word 0)
      ==> nonoverlapping
           (word_add conn (word s2n_connection__handshake__hashes),8)
           (word_sub stackpointer (word 16),16)) /\
     (~(conn = word 0) /\ ~(hs = word 0) /\ 1 <= val alg /\ val alg <= 7
      ==> ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_get_hash_state_ptr) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = alg /\ read X2 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__handshake__hashes))) s =
                    hs) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ hs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val alg = 0 \/ 7 < val alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_INVALID_ALGORITHM
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  word_add hs (word(56 * (val alg - 1)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ hs = word 0 \/ val alg = 0 \/ 7 < val alg
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,8)]))`;;

let S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
