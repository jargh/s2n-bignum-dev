(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_early_data_get_server_max_size(conn, out) in the image: the largest   *)
(* amount of early data (0-RTT, RFC 8446, 4.2.10) that the server of the     *)
(* struct s2n_connection at conn accepts, stored as a 32-bit value at out.   *)
(* If conn or out is NULL, the error S2N_ERR_NULL is reported. If the flag   *)
(* server_max_early_data_size_overridden of the connection (bit 10 of the    *)
(* 32-bit word fl at conn) is set, the value is the connection's own, the    *)
(* 32-bit field smax at s2n_connection__server_max_early_data_size;          *)
(* otherwise it is that of the configuration, the 32-bit field cmax at       *)
(* s2n_config__server_max_early_data_size of the struct s2n_config at the    *)
(* pointer cfg at s2n_connection__config, and the error S2N_ERR_NULL is      *)
(* reported if cfg is NULL. The result is 0, or -1 on errors (s2n_errno and  *)
(* the debug information are then set and s2n_calculate_stacktrace is        *)
(* called); s2n-tls's thread-local variables are written only on errors and  *)
(* out only on success. The function uses 16 bytes of stack for its frame.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_early_data_get_server_max_size";
   "s2n_connection__server_max_early_data_size"; "s2n_connection__config";
   "s2n_config__server_max_early_data_size"; "s2n_connection_size";
   "s2n_config_size"; "S2N_ERR_NULL"];;

let () =
  if 8 * layout "s2n_connection__server_max_early_data_size_overridden" +
     layout "s2n_connection__server_max_early_data_size_overridden_bit" <> 10
  then failwith "s2n_early_data_get_server_max_size: the bit of the flag";;

let S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out fl smax cfg cmax pc returnaddress stackpointer tga tlsb ea el ev.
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
     (~(conn = word 0) /\ ~(out = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 16),16) /\
          ALL (nonoverlapping (out,4))
              [word pc,libs2n_size; word_sub stackpointer (word 16),16] /\
          (~(cfg = word 0)
           ==> nonoverlapping (cfg,s2n_config_size)
                              (word_sub stackpointer (word 16),16)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_early_data_get_server_max_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__server_max_early_data_size))) s =
                    smax /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg /\
                    (~(cfg = word 0)
                     ==> read (memory :> bytes32(word_add cfg
                          (word s2n_config__server_max_early_data_size))) s =
                         cmax)) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ out = word 0 \/
                   ~bit 10 fl /\ cfg = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 out) s =
                  (if bit 10 fl then smax else cmax)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           (if conn = word 0 \/ out = word 0 \/ ~bit 10 fl /\ cfg = word 0
            then MAYCHANGE [X18] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(out,4);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
