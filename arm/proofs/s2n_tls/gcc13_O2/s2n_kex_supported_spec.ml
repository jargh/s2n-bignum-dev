(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kex_supported(cs, conn, out) in the image: whether the key exchange   *)
(* method of the struct s2n_cipher_suite at cs (the pointer kex at           *)
(* s2n_cipher_suite__key_exchange_alg, to a struct s2n_kex whose layout is   *)
(* in s2n_kex_includes_spec.ml) is supported by the struct s2n_connection at *)
(* conn, which the method's callback connection_supported (the pointer f at  *)
(* s2n_kex__connection_supported) tells by writing a C bool at out. If cs,   *)
(* kex, f, conn or out is NULL, the error S2N_ERR_NULL is reported           *)
(* (s2n_errno and the debug information are set and                          *)
(* s2n_calculate_stacktrace is called) and the result is -1; the fields of   *)
(* NULL pointers are not read. Otherwise the callback is called with cs,     *)
(* conn and out, and the result is 0 if it returns 0 and -1 if it returns    *)
(* anything else (the test is on the low 32 bits of its result), so that     *)
(* after a success the byte at out is the one the callback wrote. The        *)
(* function uses 16 bytes of stack for its frame, and 512 more for the       *)
(* callback.                                                                 *)
(*                                                                           *)
(* The callback is called through a pointer of the data of the library (the  *)
(* methods of the cipher suites are s2n_rsa, s2n_dhe, s2n_ecdhe,             *)
(* s2n_hybrid_ecdhe_kem and s2n_tls13_kex), so the statement is generic in   *)
(* it: its behaviour is given by the contract below (in the style of those   *)
(* of contracts.ml and of s2n_extension_send_spec.ml), which is the one that *)
(* s2n_set_cipher_as_server_spec.ml uses for the candidates of its loop. The *)
(* callback reads the bytes csv of the cipher suite, those of the connection *)
(* from the byte 4 to the byte 904 (c1) and from the byte 912 to its end     *)
(* (c2), which leave out the first 4 bytes (flags of the connection that     *)
(* s2n_set_cipher_as_server changes before the calls) and the 8 bytes at     *)
(* s2n_connection__kex_params__kem_params__kem (that the configuration       *)
(* callbacks may change), and the bytes xv of a region (xa,xl) that holds    *)
(* what it reads elsewhere (the configuration, the security policy, ...);    *)
(* the int result r and the byte b are fixed by these contents.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_includes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_kex_supported"; "s2n_cipher_suite_size";
   "s2n_cipher_suite__key_exchange_alg"; "s2n_kex__connection_supported";
   "s2n_connection_size"; "s2n_connection__kex_params__kem_params__kem";
   "S2N_ERR_NULL"; "libs2n_data"; "libs2n_data_size"];;

let () = assert (layout "s2n_connection__kex_params__kem_params__kem" = 904 &&
                 layout "s2n_connection_size" = 4280 &&
                 layout "s2n_cipher_suite_size" = 104);;

(* ------------------------------------------------------------------------- *)
(* The contract of a connection_supported callback at f, for the cipher      *)
(* suite at cs with bytes csv, the connection at conn with the bytes c1 (the *)
(* 900 bytes from 4) and c2 (the 3368 bytes from 912), and the region        *)
(* (xa,xl) with bytes xv: called with cs in x0, conn in x1 and out in x2,    *)
(* it returns the int r in w0, writes the byte b at out if r is 0, and may   *)
(* change only that byte, s2n-tls's thread-local variables (s2n_errno, ...)  *)
(* and n bytes of stack, which does not contain the address 0 (the callbacks *)
(* put structures on their stack and test them for NULL). It may rely on the *)
(* environment of the error reports and read the writable data of the        *)
(* library (the GOT, the flag of the stack traces, the tables).              *)
(* ------------------------------------------------------------------------- *)

let s2n_kex_supported_callback_contract_gcc13_O2 = new_definition
 `s2n_kex_supported_callback_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num)
    (ev:num) (cs:int64) (csv:num) (conn:int64) (c1:num) (c2:num)
    (xa:int64) (xl:num) (xv:num) (r:int32) (b:byte) <=>
  !out returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(cs = word 0) /\ ~(conn = word 0) /\ ~(out = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; cs,s2n_cipher_suite_size;
          word_add conn (word 4),900; word_add conn (word 912),3368;
          xa,xl; out,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; word_add conn (word 4),900;
          word_add conn (word 912),3368; xa,xl; out,1] /\
     ALL (nonoverlapping (out,1))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; word_add conn (word 4),900;
          word_add conn (word 912),3368; xa,xl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = cs /\ read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes(cs,s2n_cipher_suite_size)) s = csv /\
               read (memory :> bytes(word_add conn (word 4),900)) s = c1 /\
               read (memory :> bytes(word_add conn (word 912),3368)) s = c2 /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read W0 s = r /\
               (r = word 0 ==> read (memory :> bytes8 out) s = b))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(out,1);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement. The regions of the cipher suite, the connection and        *)
(* (xa,xl) are those of the contract, and must not overlap the stack (the    *)
(* 16 bytes of the frame and the 512 of the callback), s2n-tls's thread-     *)
(* local variables, or the byte out.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KEX_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!cs conn out kex f csv c1 c2 xa xl xv r b pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     (~(cs = word 0) /\ ~(kex = word 0) /\ ~(f = word 0) /\
      ~(conn = word 0) /\ ~(out = word 0)
      ==> s2n_kex_supported_callback_contract_gcc13_O2 f 512 pc tga tlsb ea
           el ev cs csv conn c1 c2 xa xl xv r b) /\
     ALL (nonoverlapping (word_sub stackpointer (word 528),528))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     (~(cs = word 0)
      ==> ALL (nonoverlapping (cs,s2n_cipher_suite_size))
           [word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size]) /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn (word 4),900))
           [word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (word_add conn (word 912),3368))
           [word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size]) /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,1))
           [word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size]) /\
     (~(cs = word 0) /\ ~(conn = word 0) /\ ~(out = word 0)
      ==> ALL (nonoverlapping (out,1))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; cs,s2n_cipher_suite_size; word_add conn (word 4),900;
            word_add conn (word 912),3368; xa,xl]) /\
     (~(cs = word 0) /\ ~(kex = word 0)
      ==> ALL (nonoverlapping
                (word_add kex (word s2n_kex__connection_supported),8))
           [word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kex_supported) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = cs /\ read X1 s = conn /\ read X2 s = out /\
               (~(cs = word 0)
                ==> read (memory :> bytes(cs,s2n_cipher_suite_size)) s = csv /\
                    read (memory :> bytes64(word_add cs
                       (word s2n_cipher_suite__key_exchange_alg))) s = kex /\
                    (~(kex = word 0)
                     ==> read (memory :> bytes64(word_add kex
                           (word s2n_kex__connection_supported))) s = f)) /\
               (~(conn = word 0)
                ==> read (memory :> bytes(word_add conn (word 4),900)) s =
                    c1 /\
                    read (memory :> bytes(word_add conn (word 912),3368)) s =
                    c2) /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if cs = word 0 \/ kex = word 0 \/ f = word 0 \/
                   conn = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = (if r = word 0 then word 0
                               else word 0xffffffff) /\
                  (r = word 0 ==> read (memory :> bytes8 out) s = b)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(out,1);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 528),
                                      528)])`;;

let S2N_KEX_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEX_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
