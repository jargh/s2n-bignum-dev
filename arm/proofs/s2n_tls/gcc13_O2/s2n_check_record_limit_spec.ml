(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_check_record_limit(conn, seq) in the image tests whether the keys of  *)
(* the writing side of the struct s2n_connection at conn have protected as   *)
(* many records as their cipher allows (RFC 8446, 5.5, limits on the use of  *)
(* a key), and if so requests a key update. seq is a struct s2n_blob (data   *)
(* pointer data, 32-bit size n, the bytes l) that holds a sequence number in *)
(* network byte order (most significant byte first), such as the one that    *)
(* s2n_connection_get_sequence_number gives; its value is tls_num l (as in   *)
(* common/tls13.ml). The limit is the 64-bit field encryption_limit (lim)    *)
(* of the record algorithm ra (the pointer at s2n_cipher_suite__record_alg)  *)
(* of the cipher suite cs (the pointer at offset 0) of the secure crypto     *)
(* parameters sec (the pointer at s2n_connection__secure):                   *)
(*                                                                           *)
(*  - if conn, seq, sec, cs or ra is NULL (tested in this order, each only   *)
(*    if the earlier ones are not), the error S2N_ERR_NULL is reported and   *)
(*    the result is -1;                                                      *)
(*  - otherwise s2n_sequence_number_to_uint64 gives the value of seq (it     *)
(*    succeeds for a blob of at most 8 bytes, which the statement assumes),  *)
(*    and if lim is at most that value (as unsigned numbers) the flag        *)
(*    key_update_pending of the connection (a struct s2n_atomic_flag, 32     *)
(*    bits, at s2n_connection__key_update_pending) is set to 1 by            *)
(*    s2n_atomic_flag_set. The result is 0, whether the flag was set by this *)
(*    call or not (it keeps its value if the limit is not reached: it is not *)
(*    cleared).                                                              *)
(*                                                                           *)
(* The function writes its stack frame of 48 bytes (one word of which holds  *)
(* the value that the callee computes; the statement assumes 16 more bytes   *)
(* below it apart from the image, for the frame of the callee on the error   *)
(* path that this function does not take), the thread-local block on the     *)
(* error paths, and the flag on the others (the frame is conditional). The   *)
(* statement assumes that the regions that the function reads (the pointers, *)
(* the blob and the bytes of its data) are apart from the stack frame, as    *)
(* the code reads them after it has written the frame, and that the          *)
(* connection is apart from the image. The field encryption_limit, at offset *)
(* 16 of the 24 bytes of struct s2n_record_algorithm, has no name in         *)
(* offsets.ml, and is named here (from a probe of the structure).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sequence_number_to_uint64_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_set_spec.ml";;

install_layout [
  "s2n_record_algorithm_size",24;
  "s2n_record_algorithm__encryption_limit",16;
  "s2n_record_algorithm__encryption_limit_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_check_record_limit"; "s2n_connection_size"; "s2n_connection__secure";
   "s2n_connection__key_update_pending"; "s2n_cipher_suite__record_alg";
   "s2n_record_algorithm__encryption_limit"; "libs2n_data";
   "libs2n_data_size"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn seq sec cs ra lim data n l flag pc returnaddress stackpointer tga
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0) /\ ~(seq = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 48),48) /\
          ALL (nonoverlapping (conn,s2n_connection_size))
              [word pc,libs2n_size;
               word(pc + libs2n_data),libs2n_data_size]) /\
     (~(conn = word 0) /\ ~(seq = word 0) /\ ~(sec = word 0)
      ==> nonoverlapping (sec,8) (word_sub stackpointer (word 48),48)) /\
     (~(conn = word 0) /\ ~(seq = word 0) /\ ~(sec = word 0) /\
      ~(cs = word 0)
      ==> nonoverlapping (word_add cs (word s2n_cipher_suite__record_alg),8)
                         (word_sub stackpointer (word 48),48)) /\
     (~(conn = word 0) /\ ~(seq = word 0) /\ ~(sec = word 0) /\
      ~(cs = word 0) /\ ~(ra = word 0)
      ==> val n <= 8 /\
          nonoverlapping (word_add ra
                           (word s2n_record_algorithm__encryption_limit),8)
                         (word_sub stackpointer (word 48),48) /\
          ALL (nonoverlapping (word_sub stackpointer (word 48),48))
              [seq,12; data,val n])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_check_record_limit) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = seq /\
               (~(conn = word 0) /\ ~(seq = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec) /\
               (~(conn = word 0) /\ ~(seq = word 0) /\ ~(sec = word 0)
                ==> read (memory :> bytes64 sec) s = cs) /\
               (~(conn = word 0) /\ ~(seq = word 0) /\ ~(sec = word 0) /\
                ~(cs = word 0)
                ==> read (memory :> bytes64(word_add cs
                           (word s2n_cipher_suite__record_alg))) s = ra) /\
               (~(conn = word 0) /\ ~(seq = word 0) /\ ~(sec = word 0) /\
                ~(cs = word 0) /\ ~(ra = word 0)
                ==> read (memory :> bytes64(word_add ra
                           (word s2n_record_algorithm__encryption_limit)))
                         s = lim /\
                    read (memory :> bytes64 seq) s = data /\
                    read (memory :> bytes32(word_add seq (word 8))) s = n /\
                    read (memory :> bytelist(data,val n)) s = l /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__key_update_pending))) s =
                    flag) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ seq = word 0 \/ sec = word 0 \/
                   cs = word 0 \/ ra = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__key_update_pending))) s =
                  (if val lim <= tls_num l then word 1 else flag)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           (if conn = word 0 \/ seq = word 0 \/ sec = word 0 \/
               cs = word 0 \/ ra = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                             (word s2n_connection__key_update_pending),4)]))`;;

let S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
