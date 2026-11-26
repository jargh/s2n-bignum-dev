(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_server_name_recv(conn, extension) in the image: the receipt by *)
(* a server of the server_name extension of a ClientHello (RFC 6066, 3),     *)
(* whose data are in the struct s2n_stuffer at extension, into the buffer    *)
(* of 256 bytes for the server name in the struct s2n_connection at conn (at *)
(* s2n_connection__server_name; sn is its contents). If conn is NULL, the    *)
(* error S2N_ERR_NULL is reported and the result is -1. Otherwise the result *)
(* is 0 and: if the first byte of sn is not 0 (a name is set already),       *)
(* nothing else happens; otherwise the first host name h of the extension is *)
(* decoded by s2n_client_server_name_parse into a blob in the frame, as      *)
(* s2n_get_server_name_gcc13_O2 of s2n_client_server_name_parse_spec.ml      *)
(* describes it (with its relation to RFC 6066), and if that succeeds and h  *)
(* has 1 to 255 bytes, they are copied to the start of the buffer by         *)
(* s2n_ensure_memmove_trace (the other bytes are unchanged; there is no      *)
(* terminating zero). Errors of the decoding are not returned (the result is *)
(* still 0, but s2n_errno and the debug information are set, and the read    *)
(* cursor of the stuffer may have moved); a name that is empty or too long   *)
(* is ignored. It uses 64 bytes of stack for its frame and 160 more for its  *)
(* callees. The statement assumes what s2n_client_server_name_parse needs,   *)
(* and that the buffer does not wrap around the end of the address space.    *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_server_name_parse_spec.ml";;

let S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stuffer bdata bsize rc wc fl l sn pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 224),224))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection__server_name + 256 <= 2 EXP 64 /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__server_name),256))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 224),224; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(stuffer = word 0)
           ==> ~(bdata = word 0) /\
               val rc <= val wc /\ val wc <= val bsize /\
               val bdata + val bsize < 2 EXP 64 /\
               ALL (nonoverlapping (stuffer,40))
                [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
                 word(pc + got_memmove),8;
                 word(pc + data_s_s2n_stack_traces_enabled),1;
                 word_sub stackpointer (word 224),224; tlsb,libs2n_tls_size;
                 ea,el; bdata,val bsize;
                 word_add conn (word s2n_connection__server_name),256] /\
               ALL (nonoverlapping (bdata,val bsize))
                [word_sub stackpointer (word 224),224; tlsb,libs2n_tls_size;
                 word_add conn (word s2n_connection__server_name),256]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_server_name_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytelist
                      (word_add conn (word s2n_connection__server_name),256))
                    s = sn /\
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
                  (if stuffer = word 0 then
                     read (memory :> bytelist
                            (word_add conn (word s2n_connection__server_name),
                             256)) s = sn
                   else if ~(HD sn = word 0) then
                     read (memory :> bytelist
                            (word_add conn (word s2n_connection__server_name),
                             256)) s = sn /\
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     rc /\
                     read (memory :> bytes8(word_add stuffer (word 36))) s =
                     fl
                   else
                     (s2n_get_server_name_gcc13_O2 l = NONE
                      ==> read (memory :> bytelist
                                (word_add conn
                                  (word s2n_connection__server_name),256)) s =
                          sn) /\
                     (!h r. s2n_get_server_name_gcc13_O2 l = SOME(h,r)
                            ==> read (memory :> bytes32
                                       (word_add stuffer (word 24))) s =
                                word(val wc - LENGTH r) /\
                                read (memory :> bytes8
                                       (word_add stuffer (word 36))) s =
                                word_or fl (word 4) /\
                                read (memory :> bytelist
                                       (word_add conn
                                         (word s2n_connection__server_name),
                                        256)) s =
                                (if ~(h = []) /\ LENGTH h < 256
                                 then APPEND h (SUB_LIST(LENGTH h,
                                                         256 - LENGTH h) sn)
                                 else sn)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 224),224)] ,,
           (if conn = word 0 \/ stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                                    (word s2n_connection__server_name),256);
                   memory :> bytes(word_add stuffer (word 24),4);
                   memory :> bytes(word_add stuffer (word 36),1);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
