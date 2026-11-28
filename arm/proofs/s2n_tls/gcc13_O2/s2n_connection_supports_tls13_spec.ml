(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_supports_tls13(conn) in the image: whether the struct      *)
(* s2n_connection at conn can use TLS 1.3, as a C bool: 1 (true) if          *)
(* s2n_connection_validate_tls13_support(conn) returns 0, and 0 (false)      *)
(* otherwise. By the statement of that function, the result is 1 for any    *)
(* conn that is not NULL (in this build the libcrypto supports RSA-PSS), and *)
(* 0 for a NULL conn, for which s2n_errno has become S2N_ERR_NULL (the       *)
(* error is reported by the callee but not returned). It uses 16 bytes of    *)
(* stack for its frame and 48 more for the callee, and writes s2n-tls's      *)
(* thread-local variables only for a NULL conn.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_validate_tls13_support_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_supports_tls13"; "S2N_ERR_NULL"];;

let S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_supports_tls13) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else read X0 s = word 1))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),
                                            64)]))`;;

let S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
