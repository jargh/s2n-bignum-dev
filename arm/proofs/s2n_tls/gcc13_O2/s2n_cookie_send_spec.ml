(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_cookie_send(conn, out) in the image: the send callback of the cookie  *)
(* extension (RFC 8446, 4.2.2; the callback of the types of both the client  *)
(* and the server), which writes the cookie of the struct s2n_connection at  *)
(* conn (the blob at s2n_connection__cookie: the data pointer cdata and the  *)
(* 32-bit size csize, with the val csize bytes cv at cdata) to the struct    *)
(* s2n_stuffer at out (its fields as in s2n_stuffer_write_bytes_spec.ml).    *)
(*                                                                           *)
(* If conn is NULL the error S2N_ERR_NULL is reported and the result is -1.  *)
(* Otherwise it writes the 2 bytes at s2n_connection__cookie__size (the low  *)
(* 16 bits of csize) with s2n_stuffer_write_uint16, and then the blob with   *)
(* s2n_stuffer_write (see their specs); the result is -1 if the first fails  *)
(* and otherwise the sign of the result of the second. So, for a stuffer     *)
(* and a blob that those can write (the stuffer and its data not NULL, the   *)
(* 2 + csize bytes fitting after the write cursor wc, and cdata not NULL if  *)
(* csize is not 0), the result is 0 and the bytes after wc are the cookie    *)
(* tls_cookie cv of common/tls13.ml (the 2-byte length and the bytes), with  *)
(* the write cursor advanced over them, the high water mark the larger of    *)
(* itself and the new cursor, and the flags of the stuffer unchanged. (The   *)
(* length is the size modulo 2 EXP 16: the function does not check that the  *)
(* cookie has fewer than 2 EXP 16 bytes.)                                    *)
(*                                                                           *)
(* The statement assumes that the stuffer, its data, the fields of the blob  *)
(* and the cookie are apart from the stack and from the memory that the      *)
(* callees write, and that the address of the blob is not 0 (the connection  *)
(* does not wrap around the end of the address space). It uses 32 bytes of   *)
(* stack for its frame and 176 more for its callees.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_cookie_send"; "s2n_stuffer_write_uint16"; "s2n_stuffer_write";
   "s2n_connection__cookie"; "s2n_connection__cookie__data";
   "s2n_connection__cookie__size"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_connection__cookie" = 4064 &&
                 layout "s2n_connection__cookie__data" = 4064 &&
                 layout "s2n_connection__cookie__size" = 4072);;

let S2N_COOKIE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out cdata csize cv bdata bsize wc hwm fl pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ~(word_add conn (word s2n_connection__cookie) = word 0) /\
          ~(out = word 0) /\ ~(bdata = word 0) /\
          (~(csize = word 0) ==> ~(cdata = word 0)) /\
          val wc + 2 + val csize <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__cookie),12))
           [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            word_add out (word 28),8; bdata,val bsize] /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; cdata,val csize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            ea,el] /\
          ALL (nonoverlapping (cdata,val csize))
           [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            bdata,val bsize])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_cookie_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__cookie__data))) s = cdata /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__cookie__size))) s = csize /\
                    read (memory :> bytelist(cdata,val csize)) s = cv /\
                    read (memory :> bytes64 out) s = bdata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    bsize /\
                    read (memory :> bytes32(word_add out (word 28))) s = wc /\
                    read (memory :> bytes32(word_add out (word 32))) s = hwm /\
                    read (memory :> bytes8(word_add out (word 36))) s = fl) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(2 + val csize)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 2 + val csize)) /\
                  read (memory :> bytes8(word_add out (word 36))) s = fl /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                                           2 + val csize)) s =
                  tls_cookie cv))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            2 + val csize);
                            memory :> bytes(word_add out (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_COOKIE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_COOKIE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
