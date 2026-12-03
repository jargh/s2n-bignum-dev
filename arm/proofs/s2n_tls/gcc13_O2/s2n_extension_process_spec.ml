(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_process(ext, conn, parsed) in the image: the processing of  *)
(* the extension of the extension type at ext (the struct s2n_extension_type *)
(* of s2n_extension_send_spec.ml) in the table at parsed of the extensions   *)
(* received (the struct s2n_parsed_extensions_list of                        *)
(* s2n_extension_list_parse_spec.ml: an entry of 32 bytes for each internal  *)
(* id, with the struct s2n_blob of the data at 0, the 16-bit type at 24 and  *)
(* the processed flag in bit 0 of the byte at 28), for the struct            *)
(* s2n_connection at conn.                                                   *)
(*                                                                           *)
(* If parsed or ext is NULL, the error S2N_ERR_NULL is reported and the      *)
(* result is -1. The internal id of the type is computed by                  *)
(* s2n_extension_supported_iana_value_to_id (into a byte of the frame); for  *)
(* an unsupported type it fails (S2N_ERR_UNRECOGNIZED_EXTENSION) and the     *)
(* result is -1. Otherwise, for the entry p of the id (parsed + 32 * id):    *)
(* if it is processed already, the result is 0; if its data pointer is NULL  *)
(* (the extension was not received), s2n_extension_is_missing(ext, conn) is  *)
(* called; otherwise, if the type of the entry is not that of ext, the error *)
(* S2N_ERR_INVALID_PARSED_EXTENSIONS is reported and the result is -1, and   *)
(* if it is, a stuffer in the frame is set to the data of the entry, by      *)
(* s2n_stuffer_init with the blob of the entry and s2n_stuffer_skip_write of *)
(* its size (neither can fail here), and s2n_extension_recv(ext, conn,       *)
(* stuffer) is called. If the callee fails the result is -1 (with its        *)
(* errors); if it succeeds the entry is marked processed and the result is   *)
(* 0. The statement gives the results of the callees by their statements     *)
(* (s2n_extension_recv_spec.ml and s2n_extension_is_missing_spec.ml) for the *)
(* data d of the entry, with the contracts of the recv and if_missing        *)
(* callbacks of the type for the same region (wa,wl) that they may write:    *)
(* the callbacks succeed or not as b and mb say, leaving the contents cw' or *)
(* mw' in the region and the errors err or merr. On success of the recv      *)
(* callback the bit of the id is set in the bitmap of the responses received *)
(* (for a response) or of the requests received (otherwise), the 3 bytes at  *)
(* s2n_connection__extension_responses_received or                           *)
(* s2n_connection__extension_requests_received, by s2n_extension_recv.       *)
(*                                                                           *)
(* The function does not test conn for NULL (its callees do). The table may  *)
(* be inside the connection (the table of the extensions of the ClientHello  *)
(* is, at s2n_connection__client_hello__extensions), so that the callbacks   *)
(* can read the entry: the statement only requires the entry to be disjoint  *)
(* from the 9 bytes of the bitmaps of the extensions (from                   *)
(* s2n_connection__extension_requests_sent) and from the region (wa,wl). It  *)
(* assumes that the table at parsed and the data of a received extension do  *)
(* not reach the end of the address space, and the table of the ids as       *)
(* s2n_extension_type_init makes it (as s2n_extension_send_spec.ml). It uses *)
(* 112 bytes of stack for its frame and 560 more for its callees, and it     *)
(* assumes that the stack does not contain the address 0 (the range word 0,1 *)
(* among those disjoint from it), as the contract of the recv callbacks      *)
(* does.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/\
       s2n_extension_supported_iana_value_to_id_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_spec.ml";;

let () = ignore(layout "s2n_parsed_extension__processed");;
let () = ignore(layout "s2n_parsed_extensions_list_size");;
let () = ignore(layout "S2N_ERR_INVALID_PARSED_EXTENSIONS");;

let S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn parsed iana resp minv recvf mfn cc av snt rcv rsp wa wl cw
   pdata psize ptype pproc d b cw' err mb mw' merr
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_extension_recv_recv_contract_gcc13_O2 recvf 512 pc
           tga mmf msf tlsb ea el ev conn cc wa wl cw d b cw' err) /\
     (~(mfn = word 0)
      ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2 mfn 256 pc
           tga mmf msf tlsb ea el ev conn cc wa wl cw mb mw' merr) /\
     ALL (nonoverlapping (word_sub stackpointer (word 672),672))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60; ea,el] /\
     (~(parsed = word 0) /\ ~(ext = word 0)
      ==> val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
          ALL (nonoverlapping (ext,40))
           [word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size]) /\
     (~(parsed = word 0) /\ ~(ext = word 0) /\
      MEM iana s2n_supported_extensions_gcc13_O2
      ==> ALL (nonoverlapping
                (word_add parsed (word(32 * s2n_extension_id_gcc13_O2 iana)),
                 32))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
            ea,el; ext,40]) /\
     (~(parsed = word 0) /\ ~(ext = word 0) /\
      MEM iana s2n_supported_extensions_gcc13_O2 /\ ~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
            ea,el; ext,40] /\
          nonoverlapping
           (word_add parsed (word(32 * s2n_extension_id_gcc13_O2 iana)),32)
           (word_add conn (word s2n_connection__extension_requests_sent),9) /\
          ALL (nonoverlapping (wa,wl))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_extension_ianas_to_ids),60;
            word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
            ea,el; ext,40;
            word_add parsed (word(32 * s2n_extension_id_gcc13_O2 iana)),32;
            word_add conn (word s2n_connection__extension_requests_sent),9]) /\
     (~(parsed = word 0) /\ ~(ext = word 0) /\
      MEM iana s2n_supported_extensions_gcc13_O2 /\ ~(pdata = word 0)
      ==> val pdata + val psize < 2 EXP 64 /\
          ALL (nonoverlapping (pdata,val psize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(conn = word 0)
           ==> ALL (nonoverlapping (pdata,val psize))
                [conn,s2n_connection_size; wa,wl]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = parsed /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__recv))) s = recvf /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__if_missing))) s = mfn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_responses_received),3))
                    s = rsp /\
               read (memory :> bytes(wa,wl)) s = cw /\
               read (memory :> bytes64
                      (word_add parsed
                        (word(32 * s2n_extension_id_gcc13_O2 iana)))) s =
               pdata /\
               read (memory :> bytes32
                      (word_add (word_add parsed
                         (word(32 * s2n_extension_id_gcc13_O2 iana)))
                        (word 8))) s = psize /\
               read (memory :> bytes16
                      (word_add (word_add parsed
                         (word(32 * s2n_extension_id_gcc13_O2 iana)))
                        (word 24))) s = ptype /\
               read (memory :> bytes8
                      (word_add (word_add parsed
                         (word(32 * s2n_extension_id_gcc13_O2 iana)))
                        (word 28))) s = pproc /\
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
               (if parsed = word 0 \/ ext = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~MEM iana s2n_supported_extensions_gcc13_O2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNRECOGNIZED_EXTENSION
                else if bit 0 pproc then
                  read X0 s = word 0 /\
                  read (memory :> bytes8
                         (word_add (word_add parsed
                            (word(32 * s2n_extension_id_gcc13_O2 iana)))
                           (word 28))) s = pproc
                else if pdata = word 0 then
                  (if mfn = word 0 \/ conn = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else if bit 0 resp /\
                           ~ODD(snt DIV 2 EXP
                                s2n_extension_id_gcc13_O2 iana) \/
                           val av < val minv then
                     read X0 s = word 0 /\
                     read (memory :> bytes8
                            (word_add (word_add parsed
                               (word(32 * s2n_extension_id_gcc13_O2 iana)))
                              (word 28))) s = word_or pproc (word 1)
                   else if ~mb then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word merr /\
                     read (memory :> bytes(wa,wl)) s = mw'
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes(wa,wl)) s = mw' /\
                     read (memory :> bytes8
                            (word_add (word_add parsed
                               (word(32 * s2n_extension_id_gcc13_O2 iana)))
                              (word 28))) s = word_or pproc (word 1))
                else if ~(ptype = iana) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_PARSED_EXTENSIONS
                else if recvf = word 0 \/ conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if bit 0 resp /\
                        ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNSUPPORTED_EXTENSION
                else if val av < val minv then
                  read X0 s = word 0 /\
                  read (memory :> bytes8
                         (word_add (word_add parsed
                            (word(32 * s2n_extension_id_gcc13_O2 iana)))
                           (word 28))) s = word_or pproc (word 1)
                else if ~b then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err /\
                  read (memory :> bytes(wa,wl)) s = cw'
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(wa,wl)) s = cw' /\
                  (if bit 0 resp then
                     read (memory :> bytes(word_add conn
                       (word s2n_connection__extension_responses_received),3))
                          s =
                     s2n_extension_send_mark_gcc13_O2 rsp
                      (s2n_extension_id_gcc13_O2 iana)
                   else
                     read (memory :> bytes(word_add conn
                       (word s2n_connection__extension_requests_received),3))
                          s =
                     s2n_extension_send_mark_gcc13_O2 rcv
                      (s2n_extension_id_gcc13_O2 iana)) /\
                  read (memory :> bytes8
                         (word_add (word_add parsed
                            (word(32 * s2n_extension_id_gcc13_O2 iana)))
                           (word 28))) s = word_or pproc (word 1)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 672),672)] ,,
           (if parsed = word 0 \/ ext = word 0 \/
               ~MEM iana s2n_supported_extensions_gcc13_O2 \/
               ~bit 0 pproc /\ ~(pdata = word 0) /\ ~(ptype = iana)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if bit 0 pproc \/ conn = word 0 \/
                    (if pdata = word 0 then mfn = word 0
                     else recvf = word 0) \/
                    bit 0 resp /\
                    ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
                    val av < val minv
            then MAYCHANGE
                  [memory :> bytes(word_add (word_add parsed
                     (word(32 * s2n_extension_id_gcc13_O2 iana))) (word 28),1);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else if pdata = word 0
            then MAYCHANGE
                  [memory :> bytes(wa,wl);
                   memory :> bytes(word_add (word_add parsed
                     (word(32 * s2n_extension_id_gcc13_O2 iana))) (word 28),1);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else if bit 0 resp
            then MAYCHANGE
                  [memory :> bytes(wa,wl);
                   memory :> bytes(word_add conn
                     (word s2n_connection__extension_responses_received),3);
                   memory :> bytes(word_add (word_add parsed
                     (word(32 * s2n_extension_id_gcc13_O2 iana))) (word 28),1);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(wa,wl);
                   memory :> bytes(word_add conn
                     (word s2n_connection__extension_requests_received),3);
                   memory :> bytes(word_add (word_add parsed
                     (word(32 * s2n_extension_id_gcc13_O2 iana))) (word 28),1);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
