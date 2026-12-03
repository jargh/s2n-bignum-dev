(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_process(&s2n_client_server_name_extension, conn, parsed)    *)
(* in the image: the theorem of s2n_extension_process_spec.ml for the        *)
(* extension type of the server_name extension of a ClientHello (RFC 6066,   *)
(* 3), the data object data_s2n_client_server_name_extension of the library  *)
(* (40 bytes of its RELRO data). Its fields are the IANA value 0             *)
(* (tls_ext_server_name of common/tls13.ml, internal id 2, so that its entry *)
(* in the table at parsed is at parsed + 64), a request (bit 0 of the byte   *)
(* at s2n_extension_type__is_response clear) and no minimum version (0),     *)
(* and, in the slots that the loader relocates, the recv callback            *)
(* s2n_client_server_name_recv and the if_missing callback                   *)
(* s2n_extension_noop_if_missing; the statement has these contents as        *)
(* preconditions, the pointers as the values that reloc.py gives for the     *)
(* slots (s2n_tls_libs2n_gcc13_O2_relocated of relocs.ml).                   *)
(*                                                                           *)
(* So, with sn the 256 bytes of the buffer for the server name of the        *)
(* connection (at s2n_connection__server_name) and rcv the bitmap of the     *)
(* requests received, and the entry of the extension as in                   *)
(* s2n_extension_process_spec.ml (data pointer pdata, size psize, type       *)
(* ptype, processed flag in pproc, data d): for a NULL parsed the error      *)
(* S2N_ERR_NULL is reported and the result is -1; if the entry is processed  *)
(* already the result is 0; for an extension not received (pdata NULL) the   *)
(* result is 0 and the entry is marked processed (nothing else changes; the  *)
(* error is S2N_ERR_NULL for a NULL conn); otherwise the error is            *)
(* S2N_ERR_INVALID_PARSED_EXTENSIONS if the type of the entry is not 0, and  *)
(* S2N_ERR_NULL for a NULL conn, and else the data d are received by         *)
(* s2n_client_server_name_recv (see s2n_client_server_name_recv_spec.ml):    *)
(* the result is 0, the buffer becomes                                       *)
(* s2n_extension_process_server_name_gcc13_O2 sn d below (the first host     *)
(* name of the extension, if no name is set yet, the extension can be        *)
(* decoded and the name has 1 to 255 bytes), bit 2 of the bitmap of the      *)
(* requests received is set and the entry is marked processed.               *)
(*                                                                           *)
(* The contracts of the callbacks in s2n_extension_process_spec.ml are       *)
(* proved, from the theorems of the two functions, in                        *)
(* s2n_extension_process_server_name_proof.ml, for the buffer of the server  *)
(* name as the region that they may write. The statement assumes what        *)
(* s2n_extension_process and s2n_client_server_name_recv need. The table may *)
(* be inside the connection (the table of the ClientHello is, at             *)
(* s2n_connection__client_hello__extensions), but the entry of the extension *)
(* (at parsed + 64) must not overlap the bitmaps of the extensions (the 9    *)
(* bytes from s2n_connection__extension_requests_sent) or the buffer of the  *)
(* server name.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_server_name_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_noop_if_missing_spec.ml";;

let () = ignore(layout "data_s2n_client_server_name_extension");;
let () = ignore(layout "s2n_connection__server_name");;

(* ------------------------------------------------------------------------- *)
(* The buffer of the server name after the receipt of the extension data d,  *)
(* for its contents sn, as s2n_client_server_name_recv computes it.          *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_process_server_name_set_gcc13_O2 = define
 `(s2n_extension_process_server_name_set_gcc13_O2 (sn:byte list) NONE = sn) /\
  (s2n_extension_process_server_name_set_gcc13_O2 sn (SOME(h,r:byte list)) =
     if ~(h = []) /\ LENGTH h < 256
     then APPEND h (SUB_LIST(LENGTH h,256 - LENGTH h) sn) else sn)`;;

let s2n_extension_process_server_name_gcc13_O2 = new_definition
 `s2n_extension_process_server_name_gcc13_O2 (sn:byte list) d =
    if HD sn = word 0
    then s2n_extension_process_server_name_set_gcc13_O2 sn
          (s2n_get_server_name_gcc13_O2 d)
    else sn`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_SERVER_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn parsed sn rcv pdata psize ptype pproc d
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 672),672))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          word(pc + data_s2n_client_server_name_extension),40;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          word(pc + data_s2n_client_server_name_extension),40; ea,el] /\
     (~(parsed = word 0)
      ==> val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
          ALL (nonoverlapping (word_add parsed (word 64),32))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
            ea,el; word(pc + data_s2n_client_server_name_extension),40]) /\
     (~(conn = word 0) ==> val conn + s2n_connection_size <= 2 EXP 64) /\
     (~(parsed = word 0) /\ ~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
            ea,el; word(pc + data_s2n_client_server_name_extension),40] /\
          ALL (nonoverlapping (word_add parsed (word 64),32))
           [word_add conn (word s2n_connection__extension_requests_sent),9;
            word_add conn (word s2n_connection__server_name),256]) /\
     (~(parsed = word 0) /\ ~(pdata = word 0)
      ==> val pdata + val psize < 2 EXP 64 /\
          ALL (nonoverlapping (pdata,val psize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(conn = word 0)
           ==> nonoverlapping (pdata,val psize) (conn,s2n_connection_size)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word(pc + data_s2n_client_server_name_extension) /\
               read X1 s = conn /\ read X2 s = parsed /\
               read (memory :> bytes16
                      (word(pc + data_s2n_client_server_name_extension))) s =
               tls_ext_server_name /\
               read (memory :> bytes8
                      (word(pc + data_s2n_client_server_name_extension +
                            s2n_extension_type__is_response))) s = word 0 /\
               read (memory :> bytes16
                      (word(pc + data_s2n_client_server_name_extension +
                            s2n_extension_type__minimum_version))) s =
               word 0 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_client_server_name_extension +
                            s2n_extension_type__recv))) s =
               word(pc + s2n_client_server_name_recv) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_client_server_name_extension +
                            s2n_extension_type__if_missing))) s =
               word(pc + s2n_extension_noop_if_missing) /\
               read (memory :> bytelist
                      (word_add conn (word s2n_connection__server_name),256))
                    s = sn /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes64(word_add parsed (word 64))) s =
               pdata /\
               read (memory :> bytes32(word_add parsed (word 72))) s =
               psize /\
               read (memory :> bytes16(word_add parsed (word 88))) s =
               ptype /\
               read (memory :> bytes8(word_add parsed (word 92))) s =
               pproc /\
               read (memory :> bytelist(pdata,val psize)) s = d /\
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
               (if parsed = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if bit 0 pproc then
                  read X0 s = word 0 /\
                  read (memory :> bytes8(word_add parsed (word 92))) s = pproc
                else if pdata = word 0 then
                  (if conn = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytelist
                            (word_add conn (word s2n_connection__server_name),
                             256)) s = sn /\
                     read (memory :> bytes8(word_add parsed (word 92))) s =
                     word_or pproc (word 1))
                else if ~(ptype = tls_ext_server_name) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_PARSED_EXTENSIONS
                else if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytelist
                         (word_add conn (word s2n_connection__server_name),
                          256)) s =
                  s2n_extension_process_server_name_gcc13_O2 sn d /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_received),3))
                       s = s2n_extension_send_mark_gcc13_O2 rcv 2 /\
                  read (memory :> bytes8(word_add parsed (word 92))) s =
                  word_or pproc (word 1)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 672),672)] ,,
           (if parsed = word 0 \/
               ~bit 0 pproc /\ ~(pdata = word 0) /\
               ~(ptype = tls_ext_server_name)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if bit 0 pproc \/ conn = word 0
            then MAYCHANGE [memory :> bytes(word_add parsed (word 92),1);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else if pdata = word 0
            then MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__server_name),256);
                   memory :> bytes(word_add parsed (word 92),1);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__server_name),256);
                   memory :> bytes(word_add conn
                     (word s2n_connection__extension_requests_received),3);
                   memory :> bytes(word_add parsed (word 92),1);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_EXTENSION_PROCESS_SERVER_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_PROCESS_SERVER_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
