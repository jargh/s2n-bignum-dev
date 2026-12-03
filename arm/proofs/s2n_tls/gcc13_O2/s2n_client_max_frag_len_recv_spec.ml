(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_max_frag_len_recv(conn, extension) in the image: the receipt   *)
(* by a server of the max_fragment_length extension of a ClientHello (RFC    *)
(* 6066, 4: one byte, a MaxFragmentLength, whose allowed values are 1 to 4,  *)
(* for the lengths 2^9 to 2^12), whose data are the bytes l between the read *)
(* and write cursors of the struct s2n_stuffer at extension (as in           *)
(* s2n_stuffer_read_bytes_spec.ml), for the struct s2n_connection at conn.   *)
(* If the configuration of the connection (the struct s2n_config whose       *)
(* address config is at s2n_connection__config) does not accept the          *)
(* extension (its flag accept_mfl, bit 4 of the 32-bit word cw at            *)
(* s2n_config__accept_mfl, is clear), the extension is ignored: nothing is   *)
(* read and the result is 0. Otherwise the function reads the byte m with    *)
(* s2n_stuffer_read_uint8 (S2N_ERR_STUFFER_OUT_OF_DATA if l is empty). For m *)
(* above 4 the extension is ignored (the result is 0). Otherwise m becomes   *)
(* the code s2n_connection__negotiated_mfl_code of the connection and        *)
(* s2n_connection_set_max_fragment_length is called with the length of m in  *)
(* the table mfl_code_to_length (see that function's spec; a length above    *)
(* 2^14 would also be ignored, but the table has none), which makes it the   *)
(* maximum fragment length s2n_connection__max_outgoing_fragment_length; the *)
(* result is 0. The decoder s2n_get_mfl_gcc13_O2 below gives this in the     *)
(* style of common/tls13.ml: SOME(SOME m,r) for the code recorded and the    *)
(* bytes r after it, SOME(NONE,r) for a byte ignored, NONE for the error.    *)
(* Where nothing is recorded (the extension ignored, or the error) the code  *)
(* and the maximum fragment length keep their values code and mlen.          *)
(*                                                                           *)
(* The relation with RFC 6066 (the syntax of MaxFragmentLength, with its     *)
(* decoder, is defined below, to move to common/tls13.ml): every allowed     *)
(* value is recorded (RFC lemma), but so is 0, which the RFC excludes (the   *)
(* length 8087 of the table for the code 0 is then the maximum fragment      *)
(* length), and the values 5 to 255 are ignored (ZERO and IGNORED). RFC 6066 *)
(* (4) says that a server that receives a value other than the allowed ones  *)
(* MUST abort the handshake with an illegal_parameter alert. Bytes after the *)
(* first are not read.                                                       *)
(*                                                                           *)
(* The function does not test conn or config for NULL, so the statement      *)
(* assumes that they are not; it also assumes the invariants of a valid      *)
(* stuffer with data that are not NULL, and, as the statement of             *)
(* s2n_connection_set_max_fragment_length does, that the output buffer of    *)
(* the connection is not allocated. It uses 48 bytes of stack for its frame  *)
(* and 80 more for its callees.                                              *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_max_fragment_length_spec.ml";;

let () = ignore(layout "s2n_connection__config");;
let () = ignore(layout "s2n_config__accept_mfl");;

(* ------------------------------------------------------------------------- *)
(* The syntax of RFC 6066, 4 (to move to common/tls13.ml): the byte of a     *)
(* MaxFragmentLength, with its allowed values 1 to 4 (2^9 to 2^12), and its  *)
(* decoder.                                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_mfl_tls_max_fragment_length = new_definition
 `s2n_mfl_tls_max_fragment_length (m:byte) = [m]`;;

let s2n_mfl_tls_max_fragment_length_wf = new_definition
 `s2n_mfl_tls_max_fragment_length_wf (m:byte) <=> 1 <= val m /\ val m <= 4`;;

let s2n_mfl_tls_get_max_fragment_length = new_definition
 `s2n_mfl_tls_get_max_fragment_length l =
    tls_bind (tls_get_u8 l)
     (\m r. if 1 <= val m /\ val m <= 4 then SOME(m,r) else NONE)`;;

let S2N_MFL_TLS_DECODES_GET_MAX_FRAGMENT_LENGTH = prove
 (`tls_decodes s2n_mfl_tls_get_max_fragment_length
               s2n_mfl_tls_max_fragment_length
               s2n_mfl_tls_max_fragment_length_wf`,
  REWRITE_TAC[tls_decodes; s2n_mfl_tls_get_max_fragment_length;
              s2n_mfl_tls_max_fragment_length;
              s2n_mfl_tls_max_fragment_length_wf; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; APPEND] TLS_DECODES_GET_U8] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; option_DISTINCT; option_INJ; PAIR_EQ;
              TAUT `(if p then q else F) <=> p /\ q`; APPEND] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* What the function does, as a decoder: a code m up to 4 is recorded, a     *)
(* larger byte is ignored.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_get_mfl_gcc13_O2 = new_definition
 `s2n_get_mfl_gcc13_O2 l =
    tls_bind (tls_get_u8 l)
     (\m r. SOME((if val m <= 4 then SOME m else NONE),r))`;;

(* ------------------------------------------------------------------------- *)
(* RFC: the values that the RFC's decoder accepts are recorded. ZERO: the    *)
(* value 0, which it rejects, is recorded too. IGNORED: the values above 4,  *)
(* which it rejects, are ignored. NONE: the error is for no byte.            *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_MFL_GCC13_O2_RFC = prove
 (`!l m r. s2n_mfl_tls_get_max_fragment_length l = SOME(m,r)
           ==> s2n_get_mfl_gcc13_O2 l = SOME(SOME m,r)`,
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
    S2N_MFL_TLS_DECODES_GET_MAX_FRAGMENT_LENGTH] THEN
  REWRITE_TAC[s2n_mfl_tls_max_fragment_length;
              s2n_mfl_tls_max_fragment_length_wf] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_get_mfl_gcc13_O2; APPEND; tls_get_u8; NOT_CONS_NIL;
                  HD; TL; tls_bind]);;

let S2N_GET_MFL_GCC13_O2_ZERO = prove
 (`!r. s2n_get_mfl_gcc13_O2 (CONS (word 0) r) = SOME(SOME(word 0),r) /\
       s2n_mfl_tls_get_max_fragment_length (CONS (word 0) r) = NONE`,
  REWRITE_TAC[s2n_get_mfl_gcc13_O2; s2n_mfl_tls_get_max_fragment_length;
              tls_get_u8; NOT_CONS_NIL; HD; TL; tls_bind] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[ARITH]);;

let S2N_GET_MFL_GCC13_O2_IGNORED = prove
 (`!m r. 4 < val m
         ==> s2n_get_mfl_gcc13_O2 (CONS m r) = SOME(NONE,r) /\
             s2n_mfl_tls_get_max_fragment_length (CONS m r) = NONE`,
  REWRITE_TAC[s2n_get_mfl_gcc13_O2; s2n_mfl_tls_get_max_fragment_length;
              tls_get_u8; NOT_CONS_NIL; HD; TL; tls_bind] THEN
  SIMP_TAC[ARITH_RULE `4 < m ==> ~(m <= 4)`]);;

let S2N_GET_MFL_GCC13_O2_NONE = prove
 (`!l. s2n_get_mfl_gcc13_O2 l = NONE <=> l = []`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_get_mfl_gcc13_O2; tls_get_u8; NOT_CONS_NIL; HD; TL;
              tls_bind; option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension config cw code mlen bdata bsize rc wc l pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(conn = word 0) /\ ~(config = word 0) /\
     ~(extension = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + got_mfl_code_to_length),8;
          word(pc + data_mfl_code_to_length),10;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + got_mfl_code_to_length),8;
          word(pc + data_mfl_code_to_length),10; ea,el] /\
     ALL (nonoverlapping (extension,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + got_mfl_code_to_length),8;
          word(pc + data_mfl_code_to_length),10;
          word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + got_mfl_code_to_length),8;
          word(pc + data_mfl_code_to_length),10;
          word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
          ea,el; extension,40; bdata,val bsize] /\
     ALL (nonoverlapping (config,4))
         [word_sub stackpointer (word 128),128]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_max_frag_len_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes32(word_add config
                      (word s2n_config__accept_mfl))) s = cw /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__negotiated_mfl_code))) s = code /\
               read (memory :> bytes16(word_add conn
                      (word s2n_connection__max_outgoing_fragment_length))) s =
               mlen /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out__blob__data))) s = word 0 /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_mfl_code_to_length))) s =
               word(pc + data_mfl_code_to_length) /\
               (!i. i < 5
                    ==> read (memory :> bytes16
                              (word(pc + data_mfl_code_to_length + 2 * i))) s =
                        word(EL i s2n_mfl_code_to_length_gcc13_O2)) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ~bit 4 cw then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add extension (word 24))) s =
                  rc /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__negotiated_mfl_code))) s =
                  code /\
                  read (memory :> bytes16(word_add conn
                         (word s2n_connection__max_outgoing_fragment_length)))
                       s = mlen
                else if s2n_get_mfl_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__negotiated_mfl_code))) s =
                  code /\
                  read (memory :> bytes16(word_add conn
                         (word s2n_connection__max_outgoing_fragment_length)))
                       s = mlen
                else
                  read X0 s = word 0 /\
                  !x r.
                   s2n_get_mfl_gcc13_O2 l = SOME(x,r)
                   ==> read (memory :> bytes32
                              (word_add extension (word 24))) s =
                       word(val wc - LENGTH r) /\
                       (x = NONE
                        ==> read (memory :> bytes8(word_add conn
                              (word s2n_connection__negotiated_mfl_code)))
                            s = code /\
                            read (memory :> bytes16(word_add conn
                              (word
                                s2n_connection__max_outgoing_fragment_length)))
                            s = mlen) /\
                       (!m. x = SOME m
                            ==> read (memory :> bytes8(word_add conn
                                  (word s2n_connection__negotiated_mfl_code)))
                                s = m /\
                                read (memory :> bytes16(word_add conn
                                  (word
                                s2n_connection__max_outgoing_fragment_length)))
                                s =
                                word(EL (val m)
                                     s2n_mfl_code_to_length_gcc13_O2))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128);
                      memory :> bytes(word_add extension (word 24),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__negotiated_mfl_code),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__max_outgoing_fragment_length),2);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
