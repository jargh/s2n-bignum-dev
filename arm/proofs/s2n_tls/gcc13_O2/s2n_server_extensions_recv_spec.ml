(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_extensions_recv(conn, in) in the image: the receipt of the     *)
(* extensions of a ServerHello (RFC 8446, 4.1.3) or HelloRetryRequest for    *)
(* the struct s2n_connection at conn (whose bytes are cc), from the struct   *)
(* s2n_stuffer at in. As s2n_extension_list_recv does, the function puts a   *)
(* table of the parsed extensions in its frame, fills it with zeros (memset  *)
(* through the PLT) and parses the bytes l between the read and write        *)
(* cursors of the stuffer into it with s2n_extension_list_parse; if that     *)
(* fails the result is -1 (with its error). Then it processes the            *)
(* supported_versions extension first, with s2n_extension_process(svx, conn, *)
(* table) for the extension type at svx (the pointer in the GOT slot of      *)
(* s2n_server_supported_versions_extension), and fails (-1, with the error   *)
(* of the call) if that fails. Then it calls                                 *)
(* s2n_is_hello_retry_message(conn): for a HelloRetryRequest it processes    *)
(* the extensions with the list S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST, and  *)
(* otherwise with S2N_EXTENSION_LIST_SERVER_HELLO_TLS13 if the server        *)
(* protocol version of the connection (the byte at                           *)
(* s2n_connection__server_protocol_version, which the supported_versions     *)
(* extension sets) is above 33 (TLS 1.2) and with                            *)
(* S2N_EXTENSION_LIST_SERVER_HELLO_DEFAULT otherwise, by                     *)
(* s2n_extension_list_process(list, conn, table), whose result (0 or -1, by  *)
(* its sign) is the result.                                                  *)
(*                                                                           *)
(* The statement is in terms of the extensions es decoded from l (given with *)
(* the rest r as the result of the decoding when it succeeds), as            *)
(* s2n_extension_list_recv_spec.ml states it. The extension type at svx has  *)
(* the IANA value iana0 (a supported one), the response flag resp0, the      *)
(* minimum version minv0 and the callbacks recvf0 and mfn0, with contracts   *)
(* as in s2n_extension_process_spec.ml for the bytes cc of the connection,   *)
(* the region (conn + wo0,wl0) and the data of the extension in es; their    *)
(* call (s2n_elp_type_error_gcc13_O2 and s2n_elp_type_conn_gcc13_O2 of       *)
(* s2n_extension_list_process_spec.ml for an entry not processed, received   *)
(* if iana0 is a type of es) leaves the bytes s2n_ser_conn1_gcc13_O2 below   *)
(* in the connection or fails with s2n_ser_error1_gcc13_O2. The test of a    *)
(* HelloRetryRequest is that of s2n_is_hello_retry_message_spec.ml for the   *)
(* handshake of the connection (state machine sm, handshake type htype,      *)
(* message number mn, the table of the TLS 1.2 handshakes hs12), which the   *)
(* region of the callbacks must not overlap. The list chosen                 *)
(* (s2n_ser_list_gcc13_O2) then has, at its entry of data_extension_lists,   *)
(* the array arr of the n types tys j with their fields and callbacks, and   *)
(* the list is processed as s2n_extension_list_recv_spec.ml states it, for   *)
(* the bytes s2n_ser_conn1_gcc13_O2 of the connection and with the type      *)
(* iana0 processed before (its entry is marked processed). The contracts of  *)
(* the callbacks of the types of the list are needed only when the           *)
(* supported_versions extension is processed without error.                  *)
(*                                                                           *)
(* The result is -1 with S2N_ERR_NULL for a NULL in, with                    *)
(* S2N_ERR_DUPLICATE_EXTENSION or S2N_ERR_BAD_MESSAGE if the bytes are not   *)
(* decoded, and otherwise (with the read cursor and the tainted flag of the  *)
(* stuffer as s2n_extension_list_parse leaves them) -1 with the error of the *)
(* supported_versions extension or of the first call for the list that       *)
(* fails, or 0 with the bytes of the connection after the calls.             *)
(*                                                                           *)
(* The statement assumes the preconditions of                                *)
(* s2n_extension_list_recv_spec.ml (about the stuffer, the list and its      *)
(* types), that the type at svx is not NULL and disjoint from the stack, the *)
(* stuffer, the connection and the thread-local variables, that its region   *)
(* does not overlap the bitmaps of the extensions or the handshake, and      *)
(* those of s2n_is_hello_retry_message about the handshake (htype < 256, mn  *)
(* < 32). It uses 752 bytes of stack for its frame and 736 more for its      *)
(* callees, and assumes that the stack does not contain the address 0 (the   *)
(* range word 0,1 among those disjoint from it, as for the recv callbacks).  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_recv_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The call for the supported_versions extension, for its entry in the table *)
(* (not processed, received if iana0 is a type of es): the bytes of the      *)
(* connection after it succeeds and its error (NONE if it succeeds); and the *)
(* list chosen after it, for the result hrr of s2n_is_hello_retry_message    *)
(* and the bytes c1 of the connection (33 is the protocol version TLS 1.2).  *)
(* ------------------------------------------------------------------------- *)

let s2n_ser_conn1_gcc13_O2 = new_definition
 `s2n_ser_conn1_gcc13_O2 (iana0:int16) (resp0:byte) (minv0:int16) (wo0:num)
     (wl0:num) (cw0':num) (mw0':num) (cc:num) (es:tls_exts) =
    s2n_elp_type_conn_gcc13_O2 iana0 resp0 minv0 wo0 wl0 cw0' mw0' F
     (MEM iana0 (MAP FST es)) cc`;;

let s2n_ser_error1_gcc13_O2 = new_definition
 `s2n_ser_error1_gcc13_O2 (iana0:int16) (resp0:byte) (minv0:int16)
     (recvf0:int64) (mfn0:int64) (b0:bool) (err0:num) (mb0:bool)
     (merr0:num) (cc:num) (es:tls_exts) =
    s2n_elp_type_error_gcc13_O2 iana0 resp0 minv0 recvf0 mfn0 b0 err0 mb0
     merr0 F (MEM iana0 (MAP FST es)) T cc`;;

let s2n_ser_list_gcc13_O2 = new_definition
 `s2n_ser_list_gcc13_O2 (hrr:bool) (c1:num) =
    if hrr then S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST
    else if 33 < s2n_elp_bytes_gcc13_O2 c1
                  s2n_connection__server_protocol_version 1
    then S2N_EXTENSION_LIST_SERVER_HELLO_TLS13
    else S2N_EXTENSION_LIST_SERVER_HELLO_DEFAULT`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_extensions_recv"; "got_s2n_server_supported_versions_extension";
   "s2n_connection__server_protocol_version";
   "S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST";
   "S2N_EXTENSION_LIST_SERVER_HELLO_TLS13";
   "S2N_EXTENSION_LIST_SERVER_HELLO_DEFAULT"; "HELLO_RETRY_MSG"];;

let S2N_SERVER_EXTENSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stuffer svx iana0 resp0 minv0 recvf0 mfn0 wo0 wl0 b0 cw0' err0 mb0
   mw0' merr0 n arr tys iana resp minv recvf mfn wo wl b cw' err mb mw' merr
   cc sm htype mn hs12 bdata bsize rc wc fl l es r
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 1488 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (s2n_get_extension_list_gcc13_O2 l = NONE \/
      s2n_get_extension_list_gcc13_O2 l = SOME(es,r)) /\
     (s2n_get_extension_list_gcc13_O2 l = SOME(es,r)
      ==> (~(recvf0 = word 0)
           ==> s2n_extension_recv_recv_contract_gcc13_O2 recvf0 512 pc
                tga mmf msf tlsb ea el ev conn cc (word_add conn (word wo0))
                wl0 (s2n_elp_bytes_gcc13_O2 cc wo0 wl0)
                (s2n_elr_data_gcc13_O2 iana0 es) b0 cw0' err0) /\
          (~(mfn0 = word 0)
           ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2 mfn0
                256 pc tga mmf msf tlsb ea el ev conn cc
                (word_add conn (word wo0)) wl0
                (s2n_elp_bytes_gcc13_O2 cc wo0 wl0) mb0 mw0' merr0) /\
          (s2n_ser_error1_gcc13_O2 iana0 resp0 minv0 recvf0 mfn0 b0 err0 mb0
            merr0 cc es = NONE
           ==> !i. i < n /\ MEM (iana i) s2n_supported_extensions_gcc13_O2 /\
               s2n_elr_error_gcc13_O2 [iana0] iana resp minv recvf mfn wo
                wl b cw' err mb mw' merr
                (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0 wl0 cw0'
                  mw0' cc es)
                es i = NONE
               ==> (~(recvf i = word 0)
                    ==> s2n_extension_recv_recv_contract_gcc13_O2
                         (recvf i) 512 pc tga mmf msf tlsb ea el ev conn
                         (s2n_elr_conn_gcc13_O2 [iana0] iana resp minv wo
                           wl cw' mw'
                           (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0
                             wl0 cw0' mw0' cc es)
                           es i)
                         (word_add conn (word(wo i))) (wl i)
                         (s2n_elp_bytes_gcc13_O2
                           (s2n_elr_conn_gcc13_O2 [iana0] iana resp minv
                             wo wl cw' mw'
                             (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0
                               wo0 wl0 cw0' mw0' cc es)
                             es i)
                           (wo i) (wl i))
                         (s2n_elr_data_gcc13_O2 (iana i) es) (b i)
                         (cw' i) (err i)) /\
                   (~(mfn i = word 0)
                    ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
                         (mfn i) 256 pc tga mmf msf tlsb ea el ev conn
                         (s2n_elr_conn_gcc13_O2 [iana0] iana resp minv wo
                           wl cw' mw'
                           (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0
                             wl0 cw0' mw0' cc es)
                           es i)
                         (word_add conn (word(wo i))) (wl i)
                         (s2n_elp_bytes_gcc13_O2
                           (s2n_elr_conn_gcc13_O2 [iana0] iana resp minv
                             wo wl cw' mw'
                             (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0
                               wo0 wl0 cw0' mw0' cc es)
                             es i)
                           (wo i) (wl i))
                         (mb i) (mw' i) (merr i)))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(svx = word 0) /\ MEM iana0 s2n_supported_extensions_gcc13_O2 /\
     val htype < 256 /\ val mn < 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 1488),1488))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (svx,40))
         [word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
          conn,s2n_connection_size; stuffer,40] /\
     wo0 + wl0 <= s2n_connection_size /\
     (wo0 + wl0 <= s2n_connection__extension_requests_sent \/
      s2n_connection__extension_requests_sent + 9 <= wo0) /\
     (wo0 + wl0 <= s2n_connection__handshake__handshake_type \/
      s2n_connection__handshake__handshake_type + 8 <= wo0) /\
     (wo0 + wl0 <= s2n_connection__handshake__state_machine \/
      s2n_connection__handshake__state_machine + 4 <= wo0) /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
          conn,s2n_connection_size; stuffer,40] /\
     (!j. j < n
          ==> ~(tys j = word 0) /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 1488),1488;
                tlsb,libs2n_tls_size; conn,s2n_connection_size;
                stuffer,40] /\
              wo j + wl j <= s2n_connection_size /\
              (wo j + wl j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo j)) /\
     (~(stuffer = word 0)
      ==> ~(bdata = word 0) /\ val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          nonoverlapping (stuffer,40) (bdata,val bsize) /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 1488),1488; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_extensions_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\
               read (memory :> bytes64
                      (word(pc + got_s2n_server_supported_versions_extension)))
                    s = svx /\
               read (memory :> bytes16 svx) s = iana0 /\
               read (memory :> bytes8(word_add svx
                      (word s2n_extension_type__is_response))) s = resp0 /\
               read (memory :> bytes16(word_add svx
                      (word s2n_extension_type__minimum_version))) s =
               minv0 /\
               read (memory :> bytes64(word_add svx
                      (word s2n_extension_type__recv))) s = recvf0 /\
               read (memory :> bytes64(word_add svx
                      (word s2n_extension_type__if_missing))) s = mfn0 /\
               read (memory :> bytes64
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            s2n_ser_list_gcc13_O2
                             (s2n_conn_message_type_gcc13_O2 sm hs12
                               (val htype) (val mn) = HELLO_RETRY_MSG)
                             (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0
                               wl0 cw0' mw0' cc es) +
                            s2n_extension_type_list__extension_types))) s =
               arr /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            s2n_ser_list_gcc13_O2
                             (s2n_conn_message_type_gcc13_O2 sm hs12
                               (val htype) (val mn) = HELLO_RETRY_MSG)
                             (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0
                               wl0 cw0' mw0' cc es) +
                            s2n_extension_type_list__count))) s =
               word n /\
               (!j. j < n
                    ==> read (memory :> bytes64(word_add arr (word(8 * j))))
                             s = tys j /\
                        read (memory :> bytes16(tys j)) s = iana j /\
                        read (memory :> bytes8(word_add (tys j)
                               (word s2n_extension_type__is_response))) s =
                        resp j /\
                        read (memory :> bytes16(word_add (tys j)
                               (word s2n_extension_type__minimum_version)))
                             s = minv j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__recv))) s =
                        recvf j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__if_missing))) s =
                        mfn j) /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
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
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_get_extension_list_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(if s2n_extension_list_duplicate_gcc13_O2 l
                       then S2N_ERR_DUPLICATE_EXTENSION
                       else S2N_ERR_BAD_MESSAGE)
                else
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word(val wc - LENGTH r) /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word_or fl (word 4) /\
                  (if ~(s2n_ser_error1_gcc13_O2 iana0 resp0 minv0 recvf0 mfn0
                         b0 err0 mb0 merr0 cc es = NONE) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word(s2n_elp_code_gcc13_O2
                           (s2n_ser_error1_gcc13_O2 iana0 resp0 minv0 recvf0
                             mfn0 b0 err0 mb0 merr0 cc es))
                   else if ~(s2n_elr_error_gcc13_O2 [iana0] iana resp minv
                              recvf mfn wo wl b cw' err mb mw' merr
                              (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0
                                wl0 cw0' mw0' cc es)
                              es n = NONE) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word(s2n_elp_code_gcc13_O2
                           (s2n_elr_error_gcc13_O2 [iana0] iana resp minv
                             recvf mfn wo wl b cw' err mb mw' merr
                             (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0
                               wl0 cw0' mw0' cc es)
                             es n))
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes(conn,s2n_connection_size)) s =
                     s2n_elr_conn_gcc13_O2 [iana0] iana resp minv wo wl cw'
                      mw'
                      (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0 wl0 cw0'
                        mw0' cc es)
                      es n)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 1488),1488);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SERVER_EXTENSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_EXTENSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
