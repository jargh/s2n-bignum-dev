(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_cookie_should_send(conn) in the image: the should_send         *)
(* callback of the cookie extension of a HelloRetryRequest (RFC 8446,        *)
(* 4.2.2), the type s2n_server_cookie_extension. For the struct              *)
(* s2n_connection at conn, it returns 0 if conn is NULL or if the cookie of  *)
(* the connection is empty (the 32-bit size csize of the blob at             *)
(* s2n_connection__cookie is 0), and otherwise, by a tail call, the result   *)
(* of s2n_in_unit_test() (see its spec: the byte u of                        *)
(* data_s2n_in_unit_test_value, zero-extended, which is 0 unless s2n-tls     *)
(* runs in its unit tests). So the server sends a cookie only in the unit    *)
(* tests of s2n-tls, and only a cookie that is not empty. It uses no stack   *)
(* and writes no memory.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_in_unit_test_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_cookie_should_send"; "s2n_in_unit_test";
   "s2n_connection__cookie__size"; "data_s2n_in_unit_test_value"];;

let S2N_SERVER_COOKIE_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn csize u pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_cookie_should_send) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__cookie__size))) s = csize) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_unit_test_value))) s = u)
          (\s. read PC s = returnaddress /\
               read X0 s = (if conn = word 0 \/ csize = word 0 then word 0
                            else word_zx u))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_SERVER_COOKIE_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_COOKIE_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
