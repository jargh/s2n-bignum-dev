(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_extensions_send(conn, out) in the image writes the extensions  *)
(* of a ServerHello or a HelloRetryRequest (RFC 8446, 4.1.3 and 4.2) for the *)
(* struct s2n_connection at conn to the struct s2n_stuffer at out (its       *)
(* fields as in s2n_stuffer_write_bytes_spec.ml), which must not be NULL:    *)
(* either disjoint from the connection (ins false) or its stuffer            *)
(* handshake.io (ins true), as s2n_server_hello_send passes it; the bytes of *)
(* the connection are s2n_extension_send_io_gcc13_O2 ins cc wc hwm fl (cc,   *)
(* with the fields of the stuffer in the second case).                       *)
(*                                                                           *)
(* It chooses the list of extension types (s2n_server_extensions_list_gcc13_ *)
(* O2 below): if s2n_is_hello_retry_message(conn) (see its spec) is true,    *)
(* i.e. the current message of the handshake is a HelloRetryRequest, the     *)
(* list S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST (1); otherwise, if the actual *)
(* protocol version av of the connection is at most TLS 1.2 (33), the list   *)
(* S2N_EXTENSION_LIST_SERVER_HELLO_DEFAULT (2), and for TLS 1.3 the list     *)
(* S2N_EXTENSION_LIST_SERVER_HELLO_TLS13 (3). In this build, the entries 1,  *)
(* 2 and 3 of the table extension_lists point (by relocations) to            *)
(* hello_retry_request_extensions (supported_versions, cookie, key_share),   *)
(* tls12_server_hello_extensions (11 types, from supported_versions to npn)  *)
(* and tls13_server_hello_extensions (supported_versions, key_share and      *)
(* pre_shared_key); the statement is generic in the list, as that of         *)
(* s2n_extension_list_send is: the entry of the chosen list gives the array  *)
(* arr of the n types, the type j at tys j with its fields and callbacks,    *)
(* whose behaviour is given by the extended contracts of                     *)
(* s2n_extension_send_spec.ml, for the bytes of the connection at their      *)
(* calls (s2n_els_conn_gcc13_O2 of s2n_extension_list_send_spec.ml) and the  *)
(* second readable region (xa,xl) of contents xv (so that callbacks such as  *)
(* key_share's, whose data come from the key exchange, stay abstract), as    *)
(* preconditions and hypotheses.                                             *)
(*                                                                           *)
(* It calls s2n_extension_list_send(list, conn, out) (see its spec), whose   *)
(* errors are the result (-1, with its s2n_errno). If that succeeds and the  *)
(* data available in the stuffer grew by exactly 2 bytes (the length of an   *)
(* empty block of extensions: no type of the list was sent), it removes      *)
(* those 2 bytes with s2n_stuffer_wipe_n(out, 2) (see its spec), so that the *)
(* message has no extensions at all. The result is then 0. So the bytes     *)
(* written at the write cursor wc of the stuffer are tls_option             *)
(* tls_extensions (s2n_server_extensions_gcc13_O2 es) of common/tls13.ml,   *)
(* where es are the extensions written by the list (s2n_els_exts_gcc13_O2 of *)
(* s2n_extension_list_send_spec.ml) and s2n_server_extensions_gcc13_O2 es is *)
(* NONE for no extensions and SOME es otherwise, the extensions part of a    *)
(* ServerHello; the write cursor advances over them, the read cursor is      *)
(* unchanged, the high water mark becomes the larger of itself and the end   *)
(* of the block of extensions written by the list, the tainted flag is       *)
(* cleared if an extension was written, the bitmap of the requests sent has  *)
(* the bits of the requests sent (s2n_els_snt_gcc13_O2), and the rest of the *)
(* connection is unchanged.                                                  *)
(* The 2 bytes removed in the case of no extensions are overwritten with     *)
(* 0x77 (they are after the write cursor, in the frame).                     *)
(*                                                                           *)
(* The statement assumes, as those of the callees do, the invariants of a    *)
(* valid stuffer, that the extensions fit or the stuffer is not growable,    *)
(* that the indices of the handshake are in its table (htype < 256 and mn <  *)
(* 32) and that the connection does not wrap around the end of the address   *)
(* space. It uses 48 bytes of stack for its frame and 416 more for its       *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_n_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The ids of the lists of extensions that a server sends in its first       *)
(* message (the entries of extension_lists whose pointers the relocations   *)
(* set to the arrays hello_retry_request_extensions,                         *)
(* tls12_server_hello_extensions and tls13_server_hello_extensions).         *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST",1;
  "S2N_EXTENSION_LIST_SERVER_HELLO_DEFAULT",2;
  "S2N_EXTENSION_LIST_SERVER_HELLO_TLS13",3];;

let () = List.iter (fun n -> ignore(layout n))
  ["data_extension_lists"; "s2n_extension_type_list__extension_types";
   "s2n_extension_type_list__count"; "s2n_extension_type__should_send";
   "s2n_connection__actual_protocol_version"; "HELLO_RETRY_MSG"];;

(* ------------------------------------------------------------------------- *)
(* The list chosen, for the state machine sm, the table hs12 of TLS 1.2, the *)
(* handshake type htype, the message number mn and the actual protocol       *)
(* version av, and the extensions part of the message for the extensions es *)
(* written by the list.                                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_server_extensions_list_gcc13_O2 = new_definition
 `s2n_server_extensions_list_gcc13_O2 (sm:int32) (hs12:num) (htype:int32)
                                      (mn:int32) (av:byte) =
    if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
       HELLO_RETRY_MSG
    then S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST
    else if val av <= 33 then S2N_EXTENSION_LIST_SERVER_HELLO_DEFAULT
    else S2N_EXTENSION_LIST_SERVER_HELLO_TLS13`;;

let s2n_server_extensions_gcc13_O2 = new_definition
 `s2n_server_extensions_gcc13_O2 (es:tls_exts) =
    if es = [] then NONE else SOME es`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_connection__handshake__io");;
let () = ignore(layout "s2n_connection__extension_requests_sent");;

let S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out ins sm htype mn hs12 n arr tys iana resp minv sendf shouldf b d
   err cc av rcv snt bdata bsize rc wc hwm fl pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev xa xl xv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 464 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!j. j < n
          ==> s2n_extension_send_should_send_xcontract_gcc13_O2 (shouldf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv conn
               (s2n_els_conn_gcc13_O2 ins cc wc hwm fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 2)
               (b j) /\
              s2n_extension_send_send_xcontract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv ins conn
               (s2n_els_conn_gcc13_O2 ins cc wc hwm fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
               (d j) /\
              s2n_extension_send_send_error_xcontract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv ins conn
               (s2n_els_conn_gcc13_O2 ins cc wc hwm fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
               (d j) (err j) /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     ~(conn = word 0) /\ ~(out = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val htype < 256 /\ val mn < 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 464),464))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 464),464; tlsb,libs2n_tls_size;
          ea,el; xa,xl] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 464),464; tlsb,libs2n_tls_size;
          conn,s2n_connection_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 464),464;
                tlsb,libs2n_tls_size; conn,s2n_connection_size;
                out,40; bdata,val bsize]) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     (bdata = word 0 ==> val bsize = 0) /\
     (val bsize < val wc + 2 + s2n_els_room_gcc13_O2 d n ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 464),464; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; arr,8 * n; xa,xl] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 464),464; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size; arr,8 * n; xa,xl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_extensions_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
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
               read (memory :> bytes64
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            s2n_server_extensions_list_gcc13_O2
                             sm hs12 htype mn av +
                            s2n_extension_type_list__extension_types))) s =
               arr /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            s2n_server_extensions_list_gcc13_O2
                             sm hs12 htype mn av +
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
                               (word s2n_extension_type__send))) s =
                        sendf j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__should_send))) s =
                        shouldf j) /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_extension_send_io_gcc13_O2 ins cc wc hwm fl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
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
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = returnaddress /\
               (if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if ~(s2n_els_error_gcc13_O2 iana resp minv b d err av rcv
                           (val bsize) (val wc + 2) n = NONE) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_els_code_gcc13_O2
                        (s2n_els_error_gcc13_O2 iana resp minv b d err av rcv
                          (val bsize) (val wc + 2) n))
                else if 2 EXP 16 <=
                        LENGTH(tls_list tls_extension
                                (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                  rcv n)) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 24))) s = rc /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc
                   (word(LENGTH(tls_option tls_extensions
                          (s2n_server_extensions_gcc13_O2
                            (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                              n))))) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm)
                    (val wc + LENGTH(tls_extensions
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                            n)))) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n = []
                   then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(tls_option tls_extensions
                     (s2n_server_extensions_gcc13_O2
                       (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                         n))))) s =
                  tls_option tls_extensions
                   (s2n_server_extensions_gcc13_O2
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)) /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s =
                  s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 464),464);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 24),13);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
