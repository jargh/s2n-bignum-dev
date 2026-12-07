(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_check_dhe(cipher_suite, conn, out) in the image: the                  *)
(* connection_supported callback of the key exchange method of DHE, which    *)
(* tells whether the struct s2n_config at the pointer config of the struct   *)
(* s2n_connection at conn (s2n_connection__config) has Diffie-Hellman        *)
(* parameters. If cipher_suite or conn is NULL, or the pointer config read   *)
(* from conn is NULL, or out is NULL (tested in this order) the error        *)
(* S2N_ERR_NULL is reported (s2n_errno and the debug information are set     *)
(* and s2n_calculate_stacktrace is called) and the result is -1. Otherwise   *)
(* the byte at out (a C bool) becomes 1 if the pointer dh at                 *)
(* s2n_config__dhparams of the configuration is not NULL, and 0 if it is,    *)
(* and the result is 0. The cipher suite is not read, the pointer config is  *)
(* read only if no earlier argument is NULL, and dh only if none is NULL.    *)
(* The function uses 16 bytes of stack for its frame, and writes no other    *)
(* memory than that, the byte at out and, for an error, s2n-tls's            *)
(* thread-local variables.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_check_dhe"; "s2n_connection__config"; "s2n_config__dhparams";
   "S2N_ERR_NULL"];;

let S2N_CHECK_DHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!cs conn out config dh pc returnaddress stackpointer tga tlsb ea el ev.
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
     (~(cs = word 0) /\ ~(conn = word 0)
      ==> nonoverlapping (word_add conn (word s2n_connection__config),8)
                         (word_sub stackpointer (word 16),16)) /\
     (~(cs = word 0) /\ ~(conn = word 0) /\ ~(config = word 0) /\
      ~(out = word 0)
      ==> ALL (nonoverlapping (out,1))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16] /\
          nonoverlapping (word_add config (word s2n_config__dhparams),8)
                         (word_sub stackpointer (word 16),16))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_check_dhe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = cs /\ read X1 s = conn /\ read X2 s = out /\
               (~(cs = word 0) /\ ~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config) /\
               (~(cs = word 0) /\ ~(conn = word 0) /\ ~(config = word 0) /\
                ~(out = word 0)
                ==> read (memory :> bytes64(word_add config
                      (word s2n_config__dhparams))) s = dh) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if cs = word 0 \/ conn = word 0 \/ config = word 0 \/
                   out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8 out) s =
                  (if dh = word 0 then word 0 else word 1)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if cs = word 0 \/ conn = word 0 \/ config = word 0 \/
               out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(out,1);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_CHECK_DHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CHECK_DHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
