(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_hello_parse_raw(ch) in the image, with the contents of its     *)
(* message described exactly (the statement is assumed in this file and      *)
(* proved in s2n_client_hello_parse_raw_keep_proof.ml). The function is that *)
(* of s2n_client_hello_parse_raw_spec.ml, whose header describes it.         *)
(*                                                                           *)
(* WHAT IS ADDED to the committed statement. (a) For the result 0 the        *)
(* postcondition says what the message holds afterwards, S2N_CHV2_ERASED l:  *)
(* its bytes are those of l except the 32 bytes of the random (at offset 2), *)
(* which are zeros; the committed statement says only that the 32 bytes are  *)
(* zero. (b) The frame writes the message only at the 32 bytes of the random *)
(* (for a message of at least 34 bytes; else as before): the committed frame *)
(* covers the whole message.                                                 *)
(*                                                                           *)
(* WHY. The invariant of the top-level statement (s2n_int_ch) says that the  *)
(* stored ClientHello is the body of the message of the trace with the       *)
(* random zeroed, and the blobs of the struct point into it: a caller must   *)
(* know the bytes of the block to relate the connection to the trace (the    *)
(* statement of s2n_parse_client_hello_keep_spec.ml uses this one).          *)
(*                                                                           *)
(* THE PROOF (s2n_client_hello_parse_raw_keep_proof.ml, from the proof of    *)
(* s2n_client_hello_parse_raw_proof.ml: the same paths). The function writes *)
(* the message only through s2n_stuffer_erase_and_read_bytes (the 32 bytes   *)
(* of the random: the frame of that statement says which bytes) and reads it *)
(* through the other callees (s2n_stuffer_read_*, s2n_stuffer_raw_read,      *)
(* s2n_extension_list_parse), none of which writes it: their committed       *)
(* frames are the stack, the cursors, the output buffers, the list and the   *)
(* TLS block, so no callee statement is strengthened. The proof splits on 34 *)
(* <= val msz at the top (the frame is conditional); after the eraser it     *)
(* derives once the fact bytelist(md,val msz) = S2N_CHV2_ERASED l from the   *)
(* three parts that the simulation keeps (the two bytes before the random,   *)
(* the zeros, the tail), and the simulation carries it through all later     *)
(* calls.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_hello_parse_raw"; "s2n_connection__client_hello"];;

(* The message with the 32 bytes of the random erased (the version, 32       *)
(* zeros, the rest): what the function leaves in its message, and what the   *)
(* parse of the whole ClientHello leaves in the block of the raw message.    *)

let S2N_CHV2_ERASED = new_definition
 `S2N_CHV2_ERASED (l:byte list) : byte list =
    APPEND (SUB_LIST(0,2) l)
           (APPEND (REPLICATE 32 (word 0)) (SUB_LIST(34,LENGTH l - 34) l))`;;

let S2N_CLIENT_HELLO_PARSE_RAW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ch md msz l pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 352 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 352),352))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60; ea,el] /\
     (~(ch = word 0)
      ==> ~(md = word 0) /\ val md + val msz < 2 EXP 64 /\
          val ch + 840 <= 2 EXP 64 /\
          ALL (nonoverlapping (ch,840))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 352),352; tlsb,libs2n_tls_size;
            ea,el; md,val msz] /\
          ALL (nonoverlapping (md,val msz))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 352),352; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_parse_raw) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ch /\
               read (memory :> bytes64 ch) s = md /\
               read (memory :> bytes32(word_add ch (word 8))) s = msz /\
               read (memory :> bytelist(md,val msz)) s = l /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ch = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_get_client_hello_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word(s2n_client_hello_error_gcc13_O2 l)
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(word_add md (word 2),32)) s = 0 /\
                  read (memory :> bytelist(md,val msz)) s =
                  S2N_CHV2_ERASED l /\
                  !h rest. s2n_get_client_hello_gcc13_O2 l = SOME(h,rest)
                           ==> s2n_client_hello_fields_gcc13_O2 ch md h s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add ch (word 24),809);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if 34 <= val msz
            then MAYCHANGE [memory :> bytes(word_add md (word 2),32)]
            else MAYCHANGE [memory :> bytes(md,val msz)]) ,,
           MAYCHANGE
            [memory :> bytes(word_sub stackpointer (word 352),352)])`;;

let S2N_CLIENT_HELLO_PARSE_RAW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_HELLO_PARSE_RAW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
