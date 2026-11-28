(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_early_data_is_valid_for_connection(conn) in the image, a C bool:      *)
(* whether s2n_early_data_validate(conn) succeeds (see its statement), i.e.  *)
(* whether the early data of the connection can be accepted with its chosen  *)
(* PSK: true (1) exactly if conn, secure and the chosen PSK are not NULL and *)
(* s2n_early_data_ok_gcc13_O2 holds. If it is false, the error of            *)
(* s2n_early_data_validate (S2N_ERR_NULL or S2N_ERR_SAFETY) is left in       *)
(* s2n_errno; the thread-local variables are written only then. The          *)
(* function uses 16 bytes of stack for its frame and 48 more for the callee, *)
(* and has the assumptions of s2n_early_data_validate_spec.ml.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_early_data_is_valid_for_connection"];;

let S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure psk widx actual mode cv sv ap scs maxed pv cs pdata psz pal
   pc returnaddress stackpointer tga slf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 64),64) /\
          (?i. i < s2n_connection__application_protocol_size /\
               (ap DIV 2 EXP (8 * i)) MOD 256 = 0) /\
          (~(secure = word 0)
           ==> nonoverlapping (secure,8)
                              (word_sub stackpointer (word 64),64)) /\
          (~(psk = word 0)
           ==> nonoverlapping (psk,s2n_psk_size)
                              (word_sub stackpointer (word 64),64) /\
               nonoverlapping (pdata,s2n_early_data_alpn_length_gcc13_O2 ap)
                              (word_sub stackpointer (word 64),64)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_early_data_is_valid_for_connection) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = secure /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__psk_params__chosen_psk))) s =
                    psk /\
                    read (memory :> bytes16(word_add conn
                     (word s2n_connection__psk_params__chosen_psk_wire_index)))
                         s = widx /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes(word_add conn
                           (word s2n_connection__application_protocol),
                           s2n_connection__application_protocol_size)) s =
                    ap) /\
               (~(conn = word 0) /\ ~(secure = word 0)
                ==> read (memory :> bytes64 secure) s = scs) /\
               (~(conn = word 0) /\ ~(psk = word 0)
                ==> read (memory :> bytes32(word_add psk
                      (word s2n_psk__early_data_config__max_early_data_size)))
                         s = maxed /\
                    read (memory :> bytes8(word_add psk
                      (word s2n_psk__early_data_config__protocol_version))) s =
                    pv /\
                    read (memory :> bytes64(word_add psk
                      (word s2n_psk__early_data_config__cipher_suite))) s =
                    cs /\
                    read (memory :> bytes64(word_add psk
                (word s2n_psk__early_data_config__application_protocol__data)))
                         s = pdata /\
                    read (memory :> bytes32(word_add psk
                (word s2n_psk__early_data_config__application_protocol__size)))
                         s = psz /\
                    read (memory :> bytelist
                           (pdata,s2n_early_data_alpn_length_gcc13_O2 ap)) s =
                    pal) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 \/ psk = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
                          (s2n_connection_protocol_version_gcc13_O2
                            actual mode cv sv)
                          cs scs ap psz pdata pal then
                  read X0 s = word 1
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/
               ~s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
                 (s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)
                 cs scs ap psz pdata pal
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),
                                            64)]))`;;

let S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
