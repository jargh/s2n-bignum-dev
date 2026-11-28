(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_cipher(conn) in the image: the name of the cipher      *)
(* suite of the struct s2n_connection at conn, a pointer to a string. The    *)
(* code follows three pointers: the crypto parameters sec of the connection  *)
(* (the pointer at s2n_connection__secure), their cipher suite cs (the       *)
(* pointer at s2n_crypto_parameters__cipher_suite, at offset 0) and the name *)
(* of the suite (the pointer at s2n_cipher_suite__name in the struct         *)
(* s2n_cipher_suite at cs), which is the result. If conn, sec or cs is NULL, *)
(* the error S2N_ERR_NULL is reported (s2n_errno and the debug information   *)
(* are set and s2n_calculate_stacktrace is called) and the result is NULL;   *)
(* the fields of NULL pointers are not read. The function uses 16 bytes of   *)
(* stack for its frame, which the structures must not overlap, and writes no *)
(* other memory than its frame and, on the error paths only, s2n-tls's       *)
(* thread-local variables.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_get_cipher"; "s2n_connection__secure";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__name";
   "s2n_connection_size"; "s2n_crypto_parameters_size";
   "s2n_cipher_suite_size"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_crypto_parameters__cipher_suite" = 0);;

let S2N_CONNECTION_GET_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sec cs name pc returnaddress stackpointer tga tlsb ea el ev.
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
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 16),16) /\
          (~(sec = word 0)
           ==> nonoverlapping (sec,s2n_crypto_parameters_size)
                              (word_sub stackpointer (word 16),16) /\
               (~(cs = word 0)
                ==> nonoverlapping (cs,s2n_cipher_suite_size)
                                   (word_sub stackpointer (word 16),16))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_cipher) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    (~(sec = word 0)
                     ==> read (memory :> bytes64 sec) s = cs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                     (word s2n_cipher_suite__name))) s =
                              name))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ sec = word 0 \/ cs = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else read X0 s = name))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ sec = word 0 \/ cs = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_CONNECTION_GET_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
