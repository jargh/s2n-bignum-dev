(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_cookie_recv(conn, extension) in the image: the receipt by a    *)
(* server of the cookie extension of a ClientHello (RFC 8446, 4.2.2: a       *)
(* vector of bytes with a length of 2 bytes), whose data are in the struct   *)
(* s2n_stuffer at extension (as in s2n_stuffer_read_bytes_spec.ml), and its  *)
(* comparison with the cookie that the struct s2n_connection at conn holds   *)
(* (the blob at s2n_connection__cookie: cv, the val csize bytes at cdata).   *)
(* If conn is NULL, the error S2N_ERR_NULL is reported. Otherwise, unless    *)
(* s2n-tls runs in its unit tests (bit 0 of the byte ut of                   *)
(* s2n_in_unit_test_spec.ml, which is 0 in a library loaded by a program),   *)
(* the extension is refused with the error S2N_ERR_UNSUPPORTED_EXTENSION. In *)
(* the unit tests, the function reads the 2-byte length n of the vector with *)
(* s2n_stuffer_read_uint16 (which fails with S2N_ERR_NULL for a NULL         *)
(* extension and S2N_ERR_STUFFER_OUT_OF_DATA for fewer than 2 bytes), and    *)
(* requires that n be csize (S2N_ERR_BAD_MESSAGE otherwise) and the number   *)
(* of bytes left (S2N_ERR_BAD_MESSAGE if there are more, and S2N_ERR_NULL,   *)
(* after s2n_stuffer_raw_read has failed, if fewer); it then takes the n     *)
(* bytes with s2n_stuffer_raw_read, which sets the tainted flag of the       *)
(* stuffer, and compares them with cv by s2n_constant_time_equals            *)
(* (S2N_ERR_BAD_MESSAGE if they differ, or if cdata is NULL with csize not   *)
(* 0); the result is 0 if they are equal and -1 on errors. So, with l the    *)
(* bytes of the stuffer between its read and write cursors, the result is 0  *)
(* exactly if l is the encoding of the vector cv, i.e. if tls_decode         *)
(* s2n_get_cookie_gcc13_O2 l = SOME cv for the decoder below, which is the   *)
(* RFC's tls_get_cookie (common/tls13.ml) without its floor on the length:   *)
(* the lemmas after it show that the two give the same cookies except the    *)
(* empty one, which only the function accepts (when the stored cookie is     *)
(* empty too). The whole of l must be the vector.                            *)
(*                                                                           *)
(* The function uses 48 bytes of stack for its frame and 112 more for its    *)
(* callees. The statement assumes the invariants of a valid stuffer that     *)
(* s2n_stuffer_read_uint16 needs, and that the data of its blob are not NULL *)
(* (otherwise s2n_stuffer_read_uint16 fails after advancing the cursor) and  *)
(* do not reach the end of the address space (otherwise the pointer to the n *)
(* bytes, which the function tests for NULL, could wrap to 0).               *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_in_unit_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* What the function accepts, as a decoder in the style of common/tls13.ml:  *)
(* a vector with a length of 2 bytes, as tls_get_cookie but with no floor on *)
(* its length.                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_get_cookie_gcc13_O2 = new_definition
 `s2n_get_cookie_gcc13_O2 = tls_get_vector 2 0 (2 EXP 16 - 1)`;;

(* ------------------------------------------------------------------------- *)
(* The relation with the decoder of RFC 8446. DECODES: the decoder is the    *)
(* inverse of the RFC's encoding tls_cookie, for all vectors that fit.       *)
(* RFC: the cookies that the RFC's decoder accepts are the same. NONEMPTY:   *)
(* the RFC's decoder accepts the cookies of the function that are not empty. *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_COOKIE_GCC13_O2_DECODES = prove
 (`tls_decodes s2n_get_cookie_gcc13_O2 tls_cookie
               (\c. LENGTH c <= 2 EXP 16 - 1)`,
  SUBGOAL_THEN `tls_cookie = tls_vector 2 /\
                (\c:byte list. LENGTH c <= 2 EXP 16 - 1) =
                tls_bounded 0 (2 EXP 16 - 1)`
   (fun th -> REWRITE_TAC[th; s2n_get_cookie_gcc13_O2]) THENL
   [REWRITE_TAC[FUN_EQ_THM; tls_cookie; tls_bounded; LE_0];
    MATCH_MP_TAC TLS_DECODES_GET_VECTOR THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_GET_COOKIE_GCC13_O2_RFC = prove
 (`!l c. tls_decode tls_get_cookie l = SOME c
         ==> tls_decode s2n_get_cookie_gcc13_O2 l = SOME c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_COOKIE;
              MATCH_MP TLS_DECODE_DECODES S2N_GET_COOKIE_GCC13_O2_DECODES] THEN
  REWRITE_TAC[tls_cookie_wf; tls_bounded] THEN MESON_TAC[]);;

let S2N_GET_COOKIE_GCC13_O2_NONEMPTY = prove
 (`!l c. tls_decode s2n_get_cookie_gcc13_O2 l = SOME c /\ ~(c = [])
         ==> tls_decode tls_get_cookie l = SOME c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_COOKIE;
              MATCH_MP TLS_DECODE_DECODES S2N_GET_COOKIE_GCC13_O2_DECODES] THEN
  REWRITE_TAC[tls_cookie_wf; tls_bounded; GSYM LENGTH_EQ_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_COOKIE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension ut cdata csize cv bdata bsize rc wc fl l pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_in_unit_test_value),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping
                (word_add conn (word s2n_connection__cookie),16))
           [word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (cdata,val csize))
           [word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size]) /\
     (~(extension = word 0)
      ==> ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          ALL (nonoverlapping (extension,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size] /\
          (~(conn = word 0)
           ==> nonoverlapping
                (word_add conn (word s2n_connection__cookie),16)
                (extension,40) /\
               nonoverlapping (cdata,val csize) (extension,40)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_cookie_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_unit_test_value))) s = ut /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__cookie__data))) s =
                    cdata /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__cookie__size))) s =
                    csize /\
                    read (memory :> bytelist(cdata,val csize)) s = cv) /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytes8(word_add extension (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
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
                else if ~bit 0 ut then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNSUPPORTED_EXTENSION
                else if extension = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if LENGTH l < 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else if tls_decode s2n_get_cookie_gcc13_O2 l = SOME cv /\
                        (~(cdata = word 0) \/ csize = word 0) then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add extension (word 24))) s =
                  wc /\
                  read (memory :> bytes8(word_add extension (word 36))) s =
                  word_or fl (word 4)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(if tls_num(SUB_LIST(0,2) l) = val csize /\
                          LENGTH l < 2 + val csize
                       then S2N_ERR_NULL else S2N_ERR_BAD_MESSAGE)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160)] ,,
           (if extension = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add extension (word 24),4);
                            memory :> bytes(word_add extension (word 36),1);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CLIENT_COOKIE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CLIENT_COOKIE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
