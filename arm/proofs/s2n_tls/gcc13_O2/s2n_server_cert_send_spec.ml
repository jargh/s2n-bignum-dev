(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_cert_send(conn) in the image writes the body of the            *)
(* Certificate message of the server for the struct s2n_connection at conn   *)
(* to its stuffer handshake.io (at s2n_connection__handshake__io). It reads  *)
(* the pointer chk to the struct s2n_cert_chain_and_key of the connection    *)
(* (at s2n_connection__handshake_params__our_chain_and_key); if it is NULL,  *)
(* the error S2N_ERR_CERT_TYPE_UNSUPPORTED is reported and the result is -1. *)
(* Otherwise, if the actual protocol version av of the connection (the byte  *)
(* at s2n_connection__actual_protocol_version) is TLS 1.3 (34), it first     *)
(* writes the certificate_request_context of the message (RFC 8446, 4.4.2),  *)
(* empty in a message of the server, as the single byte 0 (its length in 1   *)
(* byte) with s2n_stuffer_write_uint8, and returns -1 if that fails. Then it *)
(* calls s2n_send_cert_chain(conn, &conn->handshake.io, chk) (with chk read  *)
(* again) and returns 0 if that succeeds and -1 otherwise.                   *)
(*                                                                           *)
(* So, with the chain at chk as in s2n_send_cert_chain_spec.ml (the list     *)
(* chain of the pointers p to the struct s2n_cert and the bytes c of their   *)
(* certificates, in the order of the linked list from the head of the        *)
(* chain), the extensions es = s2n_els_exts_gcc13_O2 iana resp minv b d av   *)
(* rcv n that the callbacks of the list S2N_EXTENSION_LIST_CERTIFICATE give  *)
(* for the leaf, and the fields of handshake.io as in                        *)
(* s2n_stuffer_write_bytes_spec.ml (bdata, bsize, rc, wc, hwm, fl): if the   *)
(* bytes fit, they are, at the write cursor wc, s2n_scs_message_gcc13_O2 av  *)
(* es chain below: in TLS 1.3 the message tls_certificate ([],entries) of    *)
(* common/tls13.ml, i.e. the empty certificate_request_context and the       *)
(* certificate_list of the CertificateEntry structures of the certificates   *)
(* (X.509, as cert_data) in the order of the chain, the leaf with the        *)
(* extensions es and the others with none; in TLS 1.2 and below the message  *)
(* tls12_certificate of the certificates of s2n_send_cert_chain_spec.ml (RFC *)
(* 5246, 7.4.2); and for a version above TLS 1.3, which s2n-tls does not     *)
(* negotiate, the certificate_list of TLS 1.3 alone. The write cursor        *)
(* advances over them, the high water mark becomes the larger of itself and  *)
(* the new write cursor, the tainted flag of the stuffer is cleared if an    *)
(* extension was written, in TLS 1.3 the bitmap of the requests sent of the  *)
(* connection becomes that of s2n_extension_list_send, and the result is 0.  *)
(* The errors are S2N_ERR_STUFFER_IS_FULL if the byte of the context does    *)
(* not fit, then those of s2n_send_cert_chain for the write cursor after the *)
(* context (S2N_ERR_NULL for a NULL chain pointer or an empty chain).        *)
(*                                                                           *)
(* The statement assumes a connection that is not NULL and does not wrap     *)
(* around the address space, the bytes of the connection with the fields of  *)
(* handshake.io (s2n_extension_send_io_gcc13_O2 T cc wc hwm fl), the         *)
(* invariants of a valid stuffer, that the bytes fit or the stuffer is not   *)
(* growable (with the room of s2n_send_cert_chain and the byte of the        *)
(* context as the bound), the hypotheses of s2n_send_cert_chain_spec.ml      *)
(* about the callbacks and the tables, and that the memory read is separate  *)
(* from the memory written. It uses 32 bytes of stack for its frame and 496  *)
(* more for its callees.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_send_cert_chain_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_cert_send"; "s2n_stuffer_write_uint8"; "s2n_send_cert_chain";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__extension_requests_received";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__growable";
   "s2n_cert_chain__head"; "s2n_cert_size"; "data_extension_lists";
   "S2N_EXTENSION_LIST_CERTIFICATE"; "S2N_EXTENSION_LIST_EMPTY";
   "S2N_ERR_CERT_TYPE_UNSUPPORTED"; "S2N_ERR_STUFFER_IS_FULL";
   "S2N_ERR_NULL"; "S2N_ERR_SIZE_MISMATCH"];;

(* ------------------------------------------------------------------------- *)
(* The body of the Certificate message of the server for the actual          *)
(* protocol version av (34 for TLS 1.3, 33 for TLS 1.2), the extensions es   *)
(* of the leaf and the chain.                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_scs_message_gcc13_O2 = new_definition
 `s2n_scs_message_gcc13_O2 (av:byte) (es:tls_exts)
                           (chain:(int64#byte list)list) =
    if val av = 34
    then tls_certificate ([],s2n_scc_entries_gcc13_O2 es chain)
    else if 33 < val av
    then tls_vector 3 (s2n_scc_list_gcc13_O2 T es chain)
    else tls12_certificate (MAP SND chain)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_CERT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn chk cch chain cdata n arr tys iana resp minv sendf shouldf b d err
   cc av rcv snt bdata bsize rc wc hwm fl pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev xa xl xv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 528 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (33 < val av
      ==> !w h j.
            j < n
            ==> s2n_extension_send_should_send_xcontract_gcc13_O2 (shouldf j)
                 256 pc tga mmf msf tlsb ea el ev xa xl xv conn
                 (s2n_els_conn_gcc13_O2 T cc w h fl
                   (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                   (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 2)
                 (b j) /\
                s2n_extension_send_send_xcontract_gcc13_O2 (sendf j)
                 256 pc tga mmf msf tlsb ea el ev xa xl xv T conn
                 (s2n_els_conn_gcc13_O2 T cc w h fl
                   (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                   (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
                 (d j) /\
                s2n_extension_send_send_error_xcontract_gcc13_O2 (sendf j)
                 256 pc tga mmf msf tlsb ea el ev xa xl xv T conn
                 (s2n_els_conn_gcc13_O2 T cc w h fl
                   (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                   (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
                 (d j) (err j) /\
                ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
                ~(sendf j = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 528),528))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size;
          ea,el; xa,xl] /\
     (~(chk = word 0)
      ==> val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
          (bdata = word 0 ==> val bsize = 0) /\
          val bdata + val bsize <= 2 EXP 64 /\
          (val bsize <
           val wc + (if val av = 34 then 1 else 0) + 3 +
           s2n_scc_room_gcc13_O2 (33 < val av) chain +
           (if 33 < val av then s2n_els_room_gcc13_O2 d n else 0)
           ==> ~bit 1 fl) /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size; xa,xl] /\
          ALL (nonoverlapping (chk,8))
           [word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; bdata,val bsize] /\
          (~(cch = word 0)
           ==> ALL (nonoverlapping
                     (word_add cch (word s2n_cert_chain__head),8))
                [word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; bdata,val bsize]) /\
          ALL (nonoverlapping (arr,8 * n))
           [word_sub stackpointer (word 528),528; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; bdata,val bsize] /\
          (!j. j < n
               ==> ALL (nonoverlapping (tys j,40))
                    [word_sub stackpointer (word 528),528;
                     tlsb,libs2n_tls_size; conn,s2n_connection_size;
                     bdata,val bsize]) /\
          ALL (\(p,c). LENGTH c < 2 EXP 32 /\ (cdata p = word 0 ==> c = []) /\
                       ALL (nonoverlapping (p,s2n_cert_size))
                        [word_sub stackpointer (word 528),528;
                         tlsb,libs2n_tls_size; conn,s2n_connection_size;
                         bdata,val bsize] /\
                       ALL (nonoverlapping (cdata p,LENGTH c))
                        [word_sub stackpointer (word 528),528;
                         tlsb,libs2n_tls_size; conn,s2n_connection_size;
                         bdata,val bsize])
              chain)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_cert_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                 (word s2n_connection__handshake_params__our_chain_and_key)))
                    s = chk /\
               read (memory :> bytes64 chk) s = cch /\
               (~(chk = word 0) /\ ~(cch = word 0)
                ==> s2n_scc_chain_gcc13_O2 cdata
                     (word_add cch (word s2n_cert_chain__head)) chain s) /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_extension_send_io_gcc13_O2 T cc wc hwm fl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes64
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_CERTIFICATE +
                            s2n_extension_type_list__extension_types))) s =
               arr /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_CERTIFICATE +
                            s2n_extension_type_list__count))) s =
               word n /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_EMPTY +
                            s2n_extension_type_list__count))) s =
               word 0 /\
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
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               rc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__growable))) s =
               fl /\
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
               (if chk = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_CERT_TYPE_UNSUPPORTED
                else if val av = 34 /\ val bsize < val wc + 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if cch = word 0 \/ chain = [] then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(s2n_scc_error_gcc13_O2 (33 < val av)
                           (s2n_scc_list_error_gcc13_O2 iana resp minv b d err
                             av rcv n (val bsize))
                           (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                           (val bsize)
                           (val wc + (if val av = 34 then 1 else 0))
                           chain = NONE) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_els_code_gcc13_O2
                        (s2n_scc_error_gcc13_O2 (33 < val av)
                          (s2n_scc_list_error_gcc13_O2 iana resp minv b d err
                            av rcv n (val bsize))
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                          (val bsize)
                          (val wc + (if val av = 34 then 1 else 0))
                          chain))
                else if 2 EXP 24 <=
                        LENGTH(s2n_scc_list_gcc13_O2 (33 < val av)
                                (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                  rcv n)
                                chain) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                       s =
                  word_add wc
                   (word(LENGTH(s2n_scs_message_gcc13_O2 av
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                          chain))) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s =
                  word(MAX (val hwm)
                    (val wc + LENGTH(s2n_scs_message_gcc13_O2 av
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                          chain))) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__handshake__io__growable))) s =
                  (if 33 < val av /\
                      ~(s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n = [])
                   then word_and fl (word 251) else fl) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(s2n_scs_message_gcc13_O2 av
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                     chain))) s =
                  s2n_scs_message_gcc13_O2 av
                   (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                   chain /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s =
                  (if 33 < val av
                   then s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n
                   else snt)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 528),528)] ,,
           (if chk = word 0 \/ val av = 34 /\ val bsize < val wc + 1
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val bsize - val wc);
                            memory :> bytes(word_add conn (word
                              s2n_connection__handshake__io__write_cursor),9);
                            memory :> bytes(word_add conn
                              (word s2n_connection__extension_requests_sent),
                              3);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_CERT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SERVER_CERT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
