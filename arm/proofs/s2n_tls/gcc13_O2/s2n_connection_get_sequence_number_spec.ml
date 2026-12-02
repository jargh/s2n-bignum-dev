(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_sequence_number(conn, mode, seq_num) in the image: the *)
(* blob over the sequence number of a mode in the struct s2n_connection at   *)
(* conn, for the 32-bit mode md and the struct s2n_blob at seq:              *)
(*                                                                           *)
(*  - if conn, seq or the secure crypto parameters sec of conn (the pointer  *)
(*    at s2n_connection__secure) is NULL the error S2N_ERR_NULL is reported  *)
(*    and the result is -1;                                                  *)
(*  - for md 0 (S2N_SERVER) and md 1 (S2N_CLIENT), s2n_blob_init sets up the *)
(*    blob at seq over the 8 bytes of the sequence number of md in sec       *)
(*    (s2n_crypto_parameters__server_sequence_number for md 0,               *)
(*    __client_sequence_number for md 1): the data pointer is that address,  *)
(*    the size 8, the allocated size 0 and the blob not growable, and the    *)
(*    result is 0;                                                           *)
(*  - for any other mode the error S2N_ERR_SAFETY is reported and the result *)
(*    is -1.                                                                 *)
(*                                                                           *)
(* Only the 8 bytes at s2n_connection__secure of the connection are read.    *)
(* The statement assumes that the crypto parameters do not contain the       *)
(* address 0, so that the data pointer of the blob is not NULL (which        *)
(* s2n_blob_init would report as S2N_ERR_SAFETY). The frame is conditional   *)
(* (for the NULL errors only the stack and the thread-local block are        *)
(* written). The function uses 16 bytes of stack for its frame and           *)
(* s2n_blob_init 16 below it.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_get_sequence_number"; "s2n_blob_init";
   "s2n_connection__secure"; "s2n_crypto_parameters_size";
   "s2n_crypto_parameters__client_sequence_number";
   "s2n_crypto_parameters__server_sequence_number";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

let S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn md seq sec pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (word_add conn (word s2n_connection__secure),8)
            (word_sub stackpointer (word 32),32) /\
          (~(sec = word 0)
           ==> nonoverlapping (sec,s2n_crypto_parameters_size) (word 0,1))) /\
     (~(seq = word 0)
      ==> ALL (nonoverlapping (seq,24))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word 32),32; tlsb,libs2n_tls_size;
             ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_sequence_number) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = md /\ read X2 s = seq /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ seq = word 0 \/ sec = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val md = 0 \/ val md = 1 then
                  read X0 s = word 0 /\
                  read (memory :> bytes64 seq) s =
                  (if val md = 1
                   then word_add sec
                         (word s2n_crypto_parameters__client_sequence_number)
                   else word_add sec
                         (word s2n_crypto_parameters__server_sequence_number))
                  /\
                  read (memory :> bytes32(word_add seq (word 8))) s = word 8 /\
                  read (memory :> bytes32(word_add seq (word 12))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add seq (word 16))) s)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if conn = word 0 \/ seq = word 0 \/ sec = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(seq,24);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
