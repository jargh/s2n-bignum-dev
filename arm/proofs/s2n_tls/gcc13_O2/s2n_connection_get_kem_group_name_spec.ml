(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_kem_group_name(conn) in the image: the name of the     *)
(* hybrid (post-quantum) key exchange group negotiated for the struct        *)
(* s2n_connection at conn, a pointer to a string. If the actual protocol     *)
(* version v of the connection (the byte at                                  *)
(* s2n_connection__actual_protocol_version) is above TLS 1.2 (S2N_TLS12, 33) *)
(* and the server's KEM group kg (the pointer at s2n_kgn_kem_group, the      *)
(* field kex_params.server_kem_group_params.kem_group) is not NULL, the      *)
(* result is the name of the group (the pointer at s2n_kem_group__name, at   *)
(* offset 0, in the struct s2n_kem_group at kg); otherwise it is the address *)
(* of the static string "NONE" of the image (named rodata_string_NONE        *)
(* below). The pointer kg is read only for a version above TLS 1.2, and its  *)
(* name only if it is not NULL. For a NULL conn the error S2N_ERR_NULL is    *)
(* reported (s2n_errno and the debug information are set and                 *)
(* s2n_calculate_stacktrace is called) and the result is NULL. Only that     *)
(* path uses the stack (16 bytes for the frame) and writes memory (the frame *)
(* and s2n-tls's thread-local variables).                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The address of the string "NONE" (the bytes 4e 4f 4e 45 00) in the        *)
(* read-only data, which has no symbol, and a shorter name for the offset of *)
(* the server's KEM group in the connection.                                 *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["rodata_string_NONE",0xb5a20;
  "s2n_kgn_kem_group",
  layout("s2n_connection__kex_params__server_kem_group_params__" ^
         "kem_group")];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_get_kem_group_name";
   "s2n_connection__actual_protocol_version"; "s2n_kem_group__name";
   "S2N_TLS12"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_kem_group__name" = 0 &&
                 layout "S2N_TLS12" = 33);;

let S2N_CONNECTION_GET_KEM_GROUP_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn v kg name pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_kem_group_name) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    v /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kgn_kem_group))) s = kg /\
                    (~(kg = word 0)
                     ==> read (memory :> bytes64 kg) s = name)) /\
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
                else
                  read X0 s =
                  (if S2N_TLS12 < val(v:byte) /\ ~(kg = word 0) then name
                   else word(pc + rodata_string_NONE))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_CONNECTION_GET_KEM_GROUP_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_KEM_GROUP_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
