(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls_record_overhead(conn, out) in the image, the specialized copy     *)
(* s2n_tls_record_overhead.constprop.0 (the layout name drops the suffix):   *)
(* the number of bytes that the protection of a record adds to its data, for *)
(* the record algorithm of the side of the struct s2n_connection at conn     *)
(* that writes. The crypto parameters are those of the pointer cparams at    *)
(* s2n_connection__client for a client (the 32-bit mode at                   *)
(* s2n_connection__mode is 1, S2N_CLIENT) and of the pointer sparams at      *)
(* s2n_connection__server otherwise; their cipher suite cs (the pointer at   *)
(* offset 0) has the record algorithm ra (at s2n_cipher_suite__record_alg),  *)
(* with the cipher c (at offset 0) and the 32-bit HMAC algorithm hmac (at    *)
(* s2n_record_algorithm__hmac_alg); the cipher has the 32-bit type ctype (at *)
(* offset 0: S2N_STREAM 0, S2N_CBC 1, S2N_AEAD 2, S2N_COMPOSITE 3) and the   *)
(* bytes iv (the record_iv_size of the CBC, AEAD and composite members of    *)
(* its union io, all at s2n_cipher__io__cbc__record_iv_size) and tag (the    *)
(* tag_size of its AEAD member, s2n_cipher__io__aead__tag_size).             *)
(*                                                                           *)
(* The function puts the digest length of hmac in a byte of its frame with   *)
(* s2n_hmac_digest_size (see its spec: S2N_ERR_HMAC_INVALID_ALGORITHM for an *)
(* hmac above 8, after which the result is -1). The overhead is that length  *)
(* mac plus, for CBC, 1 for the padding length and iv if the actual protocol *)
(* version (the byte at s2n_connection__actual_protocol_version) is above    *)
(* TLS 1.0 (31: the explicit IV), for AEAD iv and tag, and for composite iv  *)
(* above TLS 1.0, all in 8-bit arithmetic (s2n_tls_record_overhead_gcc13_O2  *)
(* below). It is stored at out as 16 bits and the result is 0. For a NULL    *)
(* conn the error S2N_ERR_NULL is reported and the result is -1; out is not  *)
(* tested for NULL. The function uses 64 bytes of stack for its frame and 32 *)
(* more for its callees, and writes the thread-local variables only on its   *)
(* error paths.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the structures s2n_record_algorithm and s2n_cipher, which   *)
(* offsets.ml does not have (from gen_offsets.py with the structures added,  *)
(* the members of the union io of s2n_cipher flattened like those of a       *)
(* structure).                                                               *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_record_algorithm_size",24;
  "s2n_record_algorithm__cipher",0;
  "s2n_record_algorithm__cipher_size",8;
  "s2n_record_algorithm__hmac_alg",8;
  "s2n_record_algorithm__hmac_alg_size",4;
  "s2n_cipher_size",104;
  "s2n_cipher__type",0;
  "s2n_cipher__type_size",4;
  "s2n_cipher__io",8;
  "s2n_cipher__io_size",40;
  "s2n_cipher__io__cbc__record_iv_size",9;
  "s2n_cipher__io__cbc__record_iv_size_size",1;
  "s2n_cipher__io__aead__record_iv_size",9;
  "s2n_cipher__io__aead__record_iv_size_size",1;
  "s2n_cipher__io__aead__tag_size",10;
  "s2n_cipher__io__aead__tag_size_size",1;
  "s2n_cipher__io__comp__record_iv_size",9;
  "s2n_cipher__io__comp__record_iv_size_size",1];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls_record_overhead"; "s2n_connection__mode";
   "s2n_connection__client"; "s2n_connection__server";
   "s2n_connection__actual_protocol_version"; "s2n_connection_size";
   "s2n_crypto_parameters_size"; "s2n_cipher_suite__record_alg";
   "s2n_cipher_suite_size"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_crypto_parameters__cipher_suite" = 0 &&
                 layout "s2n_record_algorithm__cipher" = 0 &&
                 layout "s2n_cipher__type" = 0);;

(* ------------------------------------------------------------------------- *)
(* The overhead for the digest length mac, the cipher type ctype, the actual *)
(* protocol version and the bytes iv and tag of the cipher.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_tls_record_overhead_gcc13_O2 = new_definition
 `s2n_tls_record_overhead_gcc13_O2 (mac:byte) (ctype:int32) (version:byte)
                                   (iv:byte) (tag:byte) =
    if ctype = word 1 then
      (if 31 < val version then word_add (word_add mac (word 1)) iv
       else word_add mac (word 1))
    else if ctype = word 2 then word_add mac (word_add tag iv)
    else if ctype = word 3 then
      (if 31 < val version then word_add mac iv else mac)
    else mac`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out mode cparams sparams version cs ra c hmac ctype iv tag
   pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 96),96))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_sub stackpointer (word 96),96))
           [conn,s2n_connection_size;
            (if mode = word 1 then cparams else sparams),
            s2n_crypto_parameters_size;
            cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size; out,2] /\
          nonoverlapping (out,2) (word pc,libs2n_size))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls_record_overhead) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__client))) s = cparams /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__server))) s = sparams /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    version /\
                    read (memory :> bytes64
                           (if mode = word 1 then cparams else sparams)) s =
                    cs /\
                    read (memory :> bytes64(word_add cs
                           (word s2n_cipher_suite__record_alg))) s = ra /\
                    read (memory :> bytes64 ra) s = c /\
                    read (memory :> bytes32(word_add ra
                           (word s2n_record_algorithm__hmac_alg))) s = hmac /\
                    read (memory :> bytes32 c) s = ctype /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__cbc__record_iv_size))) s =
                    iv /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__tag_size))) s = tag) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if 8 < val hmac then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes16 out) s =
                  word_zx(s2n_tls_record_overhead_gcc13_O2
                           (word(EL (val hmac) s2n_hmac_digest_sizes_gcc13_O2))
                           ctype version iv tag)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96)] ,,
           (if conn = word 0 \/ 8 < val hmac
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,2)]))`;;

let S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
