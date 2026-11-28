(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_key_exchange_group(conn, group_name) in the image: the *)
(* name of the group negotiated for the key exchange of the struct           *)
(* s2n_connection at conn, a pointer to a string, stored in the 8 bytes at   *)
(* group_name. For a NULL conn or group_name the error S2N_ERR_NULL is       *)
(* reported (s2n_errno and the debug information are set and                 *)
(* s2n_calculate_stacktrace is called) and the result is -1. Otherwise, if   *)
(* s2n_tls13_pq_hybrid_supported(conn) is true (the server's KEM group kg is *)
(* not NULL), the name is s2n_connection_get_kem_group_name(conn), and       *)
(* otherwise s2n_connection_get_curve(conn) (see their statements for the    *)
(* fields that they read); the name nm (s2n_keg_name_gcc13_O2 below) is      *)
(* stored at group_name. If nm is NULL, or if strcmp, called through the PLT *)
(* (its contract is below), finds that the string at nm is "NONE" (the       *)
(* string of the image at rodata_string_NONE, which both callees return when *)
(* there is no group), the error S2N_ERR_INVALID_STATE is reported and the   *)
(* result is -1; otherwise the result is 0 (s2n_keg_ok_gcc13_O2 below). A    *)
(* failure of s2n_connection_get_curve (NULL crypto parameters or cipher     *)
(* suite) gives a NULL name, so that S2N_ERR_INVALID_STATE replaces its      *)
(* S2N_ERR_NULL.                                                             *)
(*                                                                           *)
(* The statement gives the strings of the names of the KEM group and of the  *)
(* curve, when their pointers are not NULL, as the bytes kgs and cns before  *)
(* their terminating NULs, and assumes that these strings do not overlap the *)
(* stack or group_name. The function uses 32 bytes of stack for its frame    *)
(* and 32 more for its callees, which the structures must not overlap, and   *)
(* writes no other memory than the stack, the 8 bytes at group_name and, on  *)
(* the error paths, s2n-tls's thread-local variables.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_pq_hybrid_supported_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_kem_group_name_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_curve_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_get_key_exchange_group"; "got_strcmp"; "plt_strcmp";
   "s2n_kgn_kem_group"; "s2n_gc_curve"; "s2n_connection__secure";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__handshake__handshake_type";
   "s2n_cipher_suite__key_exchange_alg"; "s2n_kex__hybrid";
   "s2n_ecc_named_curve__name"; "got_s2n_ecdhe"; "data_s2n_ecdhe";
   "rodata_string_NONE"; "s2n_connection_size";
   "s2n_crypto_parameters_size"; "s2n_cipher_suite_size"; "s2n_kex_size";
   "s2n_kem_group_size"; "S2N_TLS12"; "S2N_ERR_NULL";
   "S2N_ERR_INVALID_STATE"];;

(* ------------------------------------------------------------------------- *)
(* The contract of strcmp(p, q) at f, in the style of ../contracts.ml: for   *)
(* the strings x at p and y at q (the bytes of each before its terminating   *)
(* NUL, which they do not contain), the result, an int in w0 (the upper half *)
(* of x0 is not specified), is zero exactly when x = y, and otherwise has    *)
(* the sign of the difference of the first pair of bytes that differ, as     *)
(* unsigned numbers, counting the terminating NULs: negative if the byte at  *)
(* index k of x and its NUL is less than that of y, where k is the first     *)
(* index at which they differ. The strings are only read.                    *)
(* ------------------------------------------------------------------------- *)

let s2n_connection_get_key_exchange_group_strcmp_contract = new_definition
 `s2n_connection_get_key_exchange_group_strcmp_contract
    (f:int64) (ea:int64) (el:num) (ev:num) <=>
    !p q x y returnaddress.
        ~MEM (word 0) x /\ ~MEM (word 0) y
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p; q] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytelist(p,LENGTH x + 1)) s =
                  APPEND x [word 0] /\
                  read (memory :> bytelist(q,LENGTH y + 1)) s =
                  APPEND y [word 0])
             (\s. read PC s = returnaddress /\
                  (read W0 s = word 0 <=> x = y) /\
                  (!k. k <= LENGTH x /\ k <= LENGTH y /\
                       (!i. i < k ==> EL i x = EL i y) /\
                       ~(EL k (APPEND x [word 0]) = EL k (APPEND y [word 0]))
                       ==> (ival(read W0 s) < &0 <=>
                            val(EL k (APPEND x [word 0]):byte) <
                            val(EL k (APPEND y [word 0]):byte))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30])`;;

(* ------------------------------------------------------------------------- *)
(* The bytes of the string "NONE", the name nm that is stored, and whether   *)
(* the result is 0: named is the condition s2n_gc_named_gcc13_O2 of          *)
(* s2n_connection_get_curve_spec.ml under which s2n_connection_get_curve     *)
(* returns the name of the curve.                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_keg_none_gcc13_O2 = new_definition
 `s2n_keg_none_gcc13_O2:byte list = [word 78; word 79; word 78; word 69]`;;

let s2n_keg_name_gcc13_O2 = new_definition
 `s2n_keg_name_gcc13_O2 (pc:num) (kg:int64) (kgname:int64) (v:byte)
                        (sec:int64) (cs:int64) (named:bool)
                        (cname:int64) =
    if ~(kg = word 0)
    then (if S2N_TLS12 < val v then kgname
          else word(pc + rodata_string_NONE))
    else if sec = word 0 \/ cs = word 0 then word 0
    else if named then cname
    else word(pc + rodata_string_NONE)`;;

let s2n_keg_ok_gcc13_O2 = new_definition
 `s2n_keg_ok_gcc13_O2 (kg:int64) (kgname:int64) (kgs:byte list) (v:byte)
                      (sec:int64) (cs:int64) (named:bool) (cname:int64)
                      (cns:byte list) <=>
    if ~(kg = word 0)
    then S2N_TLS12 < val v /\ ~(kgname = word 0) /\
         ~(kgs = s2n_keg_none_gcc13_O2)
    else ~(sec = word 0) /\ ~(cs = word 0) /\ named /\
         ~(cname = word 0) /\ ~(cns = s2n_keg_none_gcc13_O2)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn group_name kg kgname kgs v sec cs kex h0 h1 curve cname cns htype
   pc returnaddress stackpointer tga stf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_get_key_exchange_group_strcmp_contract stf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strcmp),8; word(pc + got_s2n_ecdhe),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(group_name = word 0)
      ==> ALL (nonoverlapping (group_name,8))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_strcmp),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size;
            ea,el]) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 64),64) /\
          (~(kg = word 0)
           ==> nonoverlapping (kg,s2n_kem_group_size)
                              (word_sub stackpointer (word 64),64) /\
               (~(kgname = word 0)
                ==> ~MEM (word 0) kgs /\
                    ALL (nonoverlapping (kgname,LENGTH kgs + 1))
                     [word_sub stackpointer (word 64),64; group_name,8])) /\
          (~(curve = word 0)
           ==> nonoverlapping (word_add curve
                                (word s2n_ecc_named_curve__name),8)
                              (word_sub stackpointer (word 64),64) /\
               (~(cname = word 0)
                ==> ~MEM (word 0) cns /\
                    ALL (nonoverlapping (cname,LENGTH cns + 1))
                     [word_sub stackpointer (word 64),64; group_name,8])) /\
          (~(sec = word 0)
           ==> nonoverlapping (sec,s2n_crypto_parameters_size)
                              (word_sub stackpointer (word 64),64) /\
               (~(cs = word 0)
                ==> nonoverlapping (cs,s2n_cipher_suite_size)
                                   (word_sub stackpointer (word 64),64) /\
                    (~(kex = word 0)
                     ==> nonoverlapping (kex,s2n_kex_size)
                           (word_sub stackpointer (word 64),64)))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_key_exchange_group) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = group_name /\
               read (memory :> bytes64(word(pc + got_s2n_ecdhe))) s =
               word(pc + data_s2n_ecdhe) /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_kgn_kem_group))) s = kg /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    v /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_gc_curve))) s = curve /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    (~(kg = word 0)
                     ==> read (memory :> bytes64 kg) s = kgname /\
                         (~(kgname = word 0)
                          ==> read (memory :> bytelist(kgname,LENGTH kgs + 1))
                                   s =
                              APPEND kgs [word 0])) /\
                    (~(curve = word 0)
                     ==> read (memory :> bytes64(word_add curve
                                (word s2n_ecc_named_curve__name))) s =
                         cname /\
                         (~(cname = word 0)
                          ==> read (memory :> bytelist(cname,LENGTH cns + 1))
                                   s =
                              APPEND cns [word 0])) /\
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
               read (memory :> bytes64(word(pc + got_strcmp))) s = stf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ group_name = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes64 group_name) s =
                  s2n_keg_name_gcc13_O2 pc kg kgname v sec cs
                   (s2n_gc_named_gcc13_O2 pc curve kex h0 h1 htype v) cname /\
                  (if s2n_keg_ok_gcc13_O2 kg kgname kgs v sec cs
                       (s2n_gc_named_gcc13_O2 pc curve kex h0 h1 htype v)
                       cname cns
                   then read X0 s = word 0
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_INVALID_STATE)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ group_name = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else if s2n_keg_ok_gcc13_O2 kg kgname kgs v sec cs
                     (s2n_gc_named_gcc13_O2 pc curve kex h0 h1 htype v)
                     cname cns
            then MAYCHANGE [memory :> bytes(group_name,8);
                            memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else MAYCHANGE [memory :> bytes(group_name,8);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 64),
                                            64)]))`;;

let S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
