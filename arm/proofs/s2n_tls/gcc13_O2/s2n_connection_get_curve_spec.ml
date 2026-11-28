(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_curve(conn) in the image: the name of the elliptic     *)
(* curve negotiated for the struct s2n_connection at conn, a pointer to a    *)
(* string. The code follows the pointers to the crypto parameters sec of the *)
(* connection (at s2n_connection__secure) and to their cipher suite cs (at   *)
(* s2n_crypto_parameters__cipher_suite, offset 0); if conn, sec or cs is     *)
(* NULL, the error S2N_ERR_NULL is reported (s2n_errno and the debug         *)
(* information are set and s2n_calculate_stacktrace is called) and the       *)
(* result is NULL. Otherwise, if the server's negotiated curve curve (the    *)
(* pointer at s2n_gc_curve, the field                                        *)
(* kex_params.server_ecc_evp_params.negotiated_curve) is NULL, the result is *)
(* the address of the static string "NONE" of the image (rodata_string_NONE, *)
(* named in s2n_connection_get_kem_group_name_spec.ml). If it is not NULL,   *)
(* the result is the name of the curve (the pointer cname at                 *)
(* s2n_ecc_named_curve__name in the struct s2n_ecc_named_curve at curve) if  *)
(* the actual protocol version v of the connection (the byte at              *)
(* s2n_connection__actual_protocol_version) is above TLS 1.2 (S2N_TLS12,     *)
(* 33), or if the key exchange method kex of the suite (the pointer at       *)
(* s2n_cipher_suite__key_exchange_alg) includes ECDHE and the handshake is a *)
(* full one; otherwise it is "NONE" again (the condition                     *)
(* s2n_gc_named_gcc13_O2 below). The code decides the first by               *)
(* s2n_kex_includes(kex, &s2n_ecdhe), with the address of s2n_ecdhe          *)
(* (data_s2n_ecdhe) read from its relocated GOT slot got_s2n_ecdhe and the   *)
(* two hybrid pointers h0 and h1 of kex (read only if kex is not NULL), and  *)
(* the second by s2n_handshake_type_check_flag(conn, FULL_HANDSHAKE), whose  *)
(* result is bit 1 of the 32-bit handshake type htype (at                    *)
(* s2n_connection__handshake__handshake_type), called only if the first      *)
(* holds. The fields of NULL pointers are not read. The function uses 32     *)
(* bytes of stack for its frame, which the structures must not overlap, and  *)
(* writes no other memory than its frame and, on the error paths only,       *)
(* s2n-tls's thread-local variables.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_includes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_kem_group_name_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The offset of the name in the struct s2n_ecc_named_curve, which           *)
(* offsets.ml does not have (from gen_offsets.py with the structure added),  *)
(* and a shorter name for the offset of the server's negotiated curve in the *)
(* connection.                                                               *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_ecc_named_curve__name",8;
  "s2n_ecc_named_curve__name_size",8;
  "s2n_gc_curve",
  layout("s2n_connection__kex_params__server_ecc_evp_params__" ^
         "negotiated_curve")];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_get_curve"; "s2n_connection__secure";
   "s2n_crypto_parameters__cipher_suite";
   "s2n_cipher_suite__key_exchange_alg";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__handshake__handshake_type"; "s2n_kex__hybrid";
   "got_s2n_ecdhe"; "data_s2n_ecdhe"; "rodata_string_NONE";
   "s2n_connection_size"; "s2n_crypto_parameters_size";
   "s2n_cipher_suite_size"; "s2n_kex_size";
   "S2N_TLS12"; "FULL_HANDSHAKE"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_crypto_parameters__cipher_suite" = 0 &&
                 layout "FULL_HANDSHAKE" = 2);;

(* ------------------------------------------------------------------------- *)
(* Whether the result is the name of the curve rather than "NONE": the curve *)
(* is set, and the version is above TLS 1.2 or the key exchange method       *)
(* includes ECDHE (as s2n_kex_includes decides it, for the address of        *)
(* s2n_ecdhe, which is not NULL) in a full handshake.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_gc_named_gcc13_O2 = new_definition
 `s2n_gc_named_gcc13_O2 (pc:num) (curve:int64) (kex:int64) (h0:int64)
                        (h1:int64) (htype:int32) (v:byte) <=>
    ~(curve = word 0) /\
    ((kex = word(pc + data_s2n_ecdhe) \/
      ~(kex = word 0) /\
      (h0 = word(pc + data_s2n_ecdhe) \/ h1 = word(pc + data_s2n_ecdhe))) /\
     bit 1 htype \/
     S2N_TLS12 < val v)`;;

let S2N_CONNECTION_GET_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sec cs kex h0 h1 curve cname v htype pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_s2n_ecdhe),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 32),32) /\
          (~(curve = word 0)
           ==> nonoverlapping (word_add curve
                                (word s2n_ecc_named_curve__name),8)
                              (word_sub stackpointer (word 32),32)) /\
          (~(sec = word 0)
           ==> nonoverlapping (sec,s2n_crypto_parameters_size)
                              (word_sub stackpointer (word 32),32) /\
               (~(cs = word 0)
                ==> nonoverlapping (cs,s2n_cipher_suite_size)
                                   (word_sub stackpointer (word 32),32) /\
                    (~(kex = word 0)
                     ==> nonoverlapping (kex,s2n_kex_size)
                           (word_sub stackpointer (word 32),32)))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_curve) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word(pc + got_s2n_ecdhe))) s =
               word(pc + data_s2n_ecdhe) /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_gc_curve))) s = curve /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    v /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    (~(curve = word 0)
                     ==> read (memory :> bytes64(word_add curve
                                (word s2n_ecc_named_curve__name))) s =
                         cname) /\
                    (~(sec = word 0)
                     ==> read (memory :> bytes64 sec) s = cs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                (word s2n_cipher_suite__key_exchange_alg))) s =
                              kex /\
                              (~(kex = word 0)
                               ==> read (memory :> bytes64(word_add kex
                                          (word s2n_kex__hybrid))) s = h0 /\
                                   read (memory :> bytes64(word_add kex
                                          (word(s2n_kex__hybrid + 8)))) s =
                                   h1)))) /\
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
                else
                  read X0 s =
                  (if s2n_gc_named_gcc13_O2 pc curve kex h0 h1 htype v
                   then cname else word(pc + rodata_string_NONE))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ sec = word 0 \/ cs = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]))`;;

let S2N_CONNECTION_GET_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CONNECTION_GET_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
