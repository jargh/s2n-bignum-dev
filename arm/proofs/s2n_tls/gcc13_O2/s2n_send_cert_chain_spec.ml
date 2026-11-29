(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_send_cert_chain(conn, out, chk) in the image writes the certificate   *)
(* chain of the struct s2n_cert_chain_and_key at chk for the struct          *)
(* s2n_connection at conn to the struct s2n_stuffer at out (its fields as in *)
(* s2n_stuffer_write_bytes_spec.ml), as the certificate_list of a            *)
(* Certificate message: in TLS 1.3 (RFC 8446, 4.4.2) a vector with a length  *)
(* of 3 bytes of CertificateEntry structures, each the data of an X.509      *)
(* certificate (cert_data, a vector with a length of 3 bytes) and its        *)
(* extensions (a vector with a length of 2 bytes); in TLS 1.2 and below      *)
(* (RFC 5246, 7.4.2) a vector with a length of 3 bytes of certificates, each *)
(* a vector with a length of 3 bytes.                                        *)
(*                                                                           *)
(* The chain is the linked list of the struct s2n_cert from the head of the  *)
(* struct s2n_cert_chain at cch, the pointer at chk (s2n_cert_chain__head is *)
(* the head, s2n_cert__next the next certificate, NULL at the end, and the   *)
(* blob s2n_cert__raw the bytes of the certificate). The precondition gives  *)
(* it as the list chain of the pairs (p, c) of the pointer p to a struct     *)
(* s2n_cert and the bytes c of its certificate, in the order of the list;    *)
(* the data pointer of the blob of the certificate at p is cdata p           *)
(* (s2n_scc_chain_gcc13_O2 below).                                           *)
(*                                                                           *)
(* If conn, out, chk, the chain pointer cch or the head of the chain is      *)
(* NULL, the error S2N_ERR_NULL is reported and the result is -1. Otherwise  *)
(* the function reserves 3 bytes for the length of the list with             *)
(* s2n_stuffer_reserve_uint24 (a reservation in its frame), then, for each   *)
(* certificate c of the chain, writes its length in 3 bytes with             *)
(* s2n_stuffer_write_uint24 and its bytes with s2n_stuffer_write_bytes, and, *)
(* if the actual protocol version av of the connection (the byte at          *)
(* s2n_connection__actual_protocol_version, read for each certificate) is    *)
(* above TLS 1.2 (33), writes the extensions of the entry with               *)
(* s2n_extension_list_send(list, conn, out): for the first certificate (the  *)
(* leaf) the list S2N_EXTENSION_LIST_CERTIFICATE, and for the others the     *)
(* list S2N_EXTENSION_LIST_EMPTY (whose count is 0: the empty block of       *)
(* extensions, 2 zero bytes); at the end it writes the length of the list    *)
(* with s2n_stuffer_write_vector_size. The result is 0, or -1 as soon as a   *)
(* callee fails (with the callee's error).                                   *)
(*                                                                           *)
(* In this build the entry S2N_EXTENSION_LIST_CERTIFICATE of the table       *)
(* extension_lists points (by a relocation) to the array                     *)
(* certificate_extensions of the two types status_request (5) and            *)
(* signed_certificate_timestamp (18), both responses; the statement is       *)
(* generic in that list, as the statement of s2n_extension_list_send is: the *)
(* entry gives the array arr of the n types, the type j at tys j with its    *)
(* fields and callbacks, whose behaviour is given by the extended contracts  *)
(* of s2n_extension_send_spec.ml (for the bytes of the connection at their   *)
(* calls with any cursors of the stuffer, and the second readable region     *)
(* (xa,xl) of contents xv). The extensions of the leaf are then es =         *)
(* s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n of                      *)
(* s2n_extension_list_send_spec.ml, the extensions of the types sent with    *)
(* the data of their send callbacks.                                         *)
(*                                                                           *)
(* So, if the bytes fit: the bytes written at the write cursor wc are        *)
(* tls_vector 3 (s2n_scc_list_gcc13_O2 (33 < val av) es chain), i.e. in TLS  *)
(* 1.3 the certificate_list of tls_certificate of common/tls13.ml for the    *)
(* entries s2n_scc_entries_gcc13_O2 es chain (the certificates in the order  *)
(* of the chain, the leaf with the extensions es and the others with none),  *)
(* and in TLS 1.2 tls12_certificate (MAP SND chain) below; the write cursor  *)
(* advances over them, the high water mark becomes the larger of itself and  *)
(* the new write cursor, the tainted flag of the stuffer is cleared if an    *)
(* extension was written, and in TLS 1.3 the bitmap of the requests sent is  *)
(* that of s2n_extension_list_send (s2n_els_snt_gcc13_O2). The errors, in    *)
(* the order of the code, are those of s2n_scc_error_gcc13_O2 (the room for  *)
(* the reservation, then for each certificate a length of 2 EXP 24 bytes or  *)
(* more, the room for its length and bytes, and the error of its extensions: *)
(* s2n_scc_list_error_gcc13_O2 for the leaf, the room for the 2 bytes of an  *)
(* empty block for the others), and S2N_ERR_SIZE_MISMATCH if the list has 2  *)
(* EXP 24 bytes or more.                                                     *)
(*                                                                           *)
(* The stuffer out is either disjoint from the connection (ins false) or its *)
(* stuffer handshake.io (ins true), as the callers pass it; the bytes of the *)
(* connection are s2n_extension_send_io_gcc13_O2 ins cc wc hwm fl (as in     *)
(* s2n_extension_list_send_spec.ml). As for the callees, the statement       *)
(* covers only the cases where the bytes fit or the stuffer is not growable  *)
(* (bit 1 of fl clear), with the room of s2n_scc_room_gcc13_O2 and of the    *)
(* extensions of the list as the bound; it assumes the invariants of a valid *)
(* stuffer and of the blobs of the certificates (NULL data only for no       *)
(* bytes), certificates of fewer than 2 EXP 32 bytes, the tables of the      *)
(* extension lists and of the ids as in the image, and that the memory read  *)
(* is separate from the memory written. It uses 80 bytes of stack for its    *)
(* frame and 416 more for its callees.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_uint24_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint24_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_vector_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_sig_scheme_valid_for_auth_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the struct s2n_cert that the code reads, which offsets.ml   *)
(* does not have (from gen_offsets.py with the structure added); the fields  *)
(* s2n_cert_chain_and_key__cert_chain, s2n_cert_chain__head and the size     *)
(* s2n_cert_size are installed by s2n_is_sig_scheme_valid_for_auth_spec.ml.  *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_cert__raw__data",80;
  "s2n_cert__raw__data_size",8;
  "s2n_cert__raw__size",88;
  "s2n_cert__raw__size_size",4;
  "s2n_cert__next",104;
  "s2n_cert__next_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_send_cert_chain"; "s2n_cert_chain_and_key__cert_chain";
   "s2n_cert_chain__head"; "s2n_cert_size"; "data_extension_lists";
   "s2n_extension_type_list_size"; "s2n_extension_type_list__count";
   "s2n_extension_type_list__extension_types";
   "S2N_EXTENSION_LIST_CERTIFICATE"; "S2N_EXTENSION_LIST_EMPTY";
   "s2n_extension_type__should_send";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__extension_requests_received";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__io"; "S2N_ERR_NULL";
   "S2N_ERR_STUFFER_IS_FULL"; "S2N_ERR_INTEGER_OVERFLOW";
   "S2N_ERR_SIZE_MISMATCH"];;

(* ------------------------------------------------------------------------- *)
(* The Certificate message of TLS 1.2 (RFC 5246, 7.4.2): the                 *)
(* certificate_list, a vector with a length of 3 bytes of the certificates   *)
(* (ASN.1Cert, each a vector with a length of 3 bytes), with the floor 1 and *)
(* the ceiling 2 EXP 24 - 1 of a certificate and the ceiling 2 EXP 24 - 1 of *)
(* the list. (The Certificate message of TLS 1.3, RFC 8446, 4.4.2, is        *)
(* tls_certificate of common/tls13.ml, with tls_certificate_entry for its    *)
(* CertificateEntry structures and the conditions tls_certificate_wf and     *)
(* tls_certificate_entry_wf.)                                                *)
(* ------------------------------------------------------------------------- *)

let tls12_certificate = new_definition
 `tls12_certificate (cs:(byte list)list) =
    tls_vector 3 (tls_list (tls_vector 3) cs)`;;

let tls12_certificate_wf = new_definition
 `tls12_certificate_wf (cs:(byte list)list) <=>
    ALL (tls_bounded 1 (2 EXP 24 - 1)) cs /\
    tls_bounded 0 (2 EXP 24 - 1) (tls_list (tls_vector 3) cs)`;;

(* ------------------------------------------------------------------------- *)
(* The entries of TLS 1.3 for the chain: the certificates in the order of    *)
(* the chain, the first (the leaf) with the extensions es and the others     *)
(* with no extensions; and the contents of the certificate_list (in TLS 1.3, *)
(* if tls13, the CertificateEntry structures, otherwise the certificates as  *)
(* vectors).                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_scc_entries_gcc13_O2 = define
 `s2n_scc_entries_gcc13_O2 (es:tls_exts) [] = [] /\
  s2n_scc_entries_gcc13_O2 es (CONS (p:int64,c:byte list) l) =
    CONS (c,es) (s2n_scc_entries_gcc13_O2 [] l)`;;

let s2n_scc_list_gcc13_O2 = new_definition
 `s2n_scc_list_gcc13_O2 (tls13:bool) (es:tls_exts)
                        (chain:(int64#byte list)list) =
    if tls13
    then tls_list tls_certificate_entry (s2n_scc_entries_gcc13_O2 es chain)
    else tls_list (tls_vector 3) (MAP SND chain)`;;

(* ------------------------------------------------------------------------- *)
(* The chain in memory: the pointer at link is the first pointer p of the    *)
(* list, or NULL for the empty list, and the struct s2n_cert at p (not NULL) *)
(* has the data pointer cdata p and the size LENGTH c of its blob, the bytes *)
(* c at cdata p, and the rest of the list from its pointer to the next.      *)
(* ------------------------------------------------------------------------- *)

let s2n_scc_chain_gcc13_O2 = define
 `(s2n_scc_chain_gcc13_O2 (cdata:int64->int64) (link:int64) [] s <=>
     read (memory :> bytes64 link) s = word 0) /\
  (s2n_scc_chain_gcc13_O2 cdata link (CONS (p,c) l) s <=>
     read (memory :> bytes64 link) s = p /\ ~(p = word 0) /\
     read (memory :> bytes64(word_add p (word s2n_cert__raw__data))) s =
     cdata p /\
     read (memory :> bytes32(word_add p (word s2n_cert__raw__size))) s =
     word(LENGTH c) /\
     read (memory :> bytelist(cdata p,LENGTH c)) s = c /\
     s2n_scc_chain_gcc13_O2 cdata (word_add p (word s2n_cert__next)) l s)`;;

(* ------------------------------------------------------------------------- *)
(* The room that the entries of the chain can take, besides the extensions   *)
(* of the leaf: for each certificate its length, its bytes and, in TLS 1.3,  *)
(* the 2 bytes of the length of its extensions.                              *)
(* ------------------------------------------------------------------------- *)

let s2n_scc_room_gcc13_O2 = define
 `s2n_scc_room_gcc13_O2 (tls13:bool) [] = 0 /\
  s2n_scc_room_gcc13_O2 tls13 (CONS (p:int64,c:byte list) l) =
    3 + LENGTH c + (if tls13 then 2 else 0) + s2n_scc_room_gcc13_O2 tls13 l`;;

(* ------------------------------------------------------------------------- *)
(* The errors. s2n_scc_list_error_gcc13_O2 is the error of                   *)
(* s2n_extension_list_send for the list of the n types (as in               *)
(* s2n_extension_list_send_spec.ml) when the write cursor is w and the size  *)
(* of the blob bsize, or NONE. s2n_scc_rest_error_gcc13_O2 is the error of   *)
(* the entries after the leaf when the write cursor is w at the first of     *)
(* them: a length of 2 EXP 24 or more, or no room for its length, its bytes  *)
(* and (in TLS 1.3) the 2 bytes of its empty block of extensions.            *)
(* s2n_scc_error_gcc13_O2 is the error of the function after its tests for  *)
(* NULL, with xe w the error of the extensions of the leaf at the write      *)
(* cursor w and es those extensions, when the write cursor is w at the start *)
(* (the list is not empty).                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_scc_list_error_gcc13_O2 = new_definition
 `s2n_scc_list_error_gcc13_O2 (iana:num->int16) (resp:num->byte)
     (minv:num->int16) (b:num->bool) (d:num->byte list) (err:num->num)
     (av:byte) (rcv:num) (n:num) (bsize:num) (w:num) =
    if bsize < w + 2 then SOME S2N_ERR_STUFFER_IS_FULL
    else if ~(s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize
               (w + 2) n = NONE)
    then s2n_els_error_gcc13_O2 iana resp minv b d err av rcv bsize (w + 2) n
    else if 2 EXP 16 <=
            LENGTH(tls_list tls_extension
                    (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n))
    then SOME S2N_ERR_SIZE_MISMATCH
    else NONE`;;

let s2n_scc_rest_error_gcc13_O2 = define
 `s2n_scc_rest_error_gcc13_O2 (tls13:bool) (bsize:num) (w:num) [] = NONE /\
  s2n_scc_rest_error_gcc13_O2 tls13 bsize w (CONS (p:int64,c:byte list) l) =
    if 2 EXP 24 <= LENGTH c then SOME S2N_ERR_INTEGER_OVERFLOW
    else if bsize < w + 3 + LENGTH c + (if tls13 then 2 else 0)
    then SOME S2N_ERR_STUFFER_IS_FULL
    else s2n_scc_rest_error_gcc13_O2 tls13 bsize
          (w + 3 + LENGTH c + (if tls13 then 2 else 0)) l`;;

let s2n_scc_error_gcc13_O2 = define
 `s2n_scc_error_gcc13_O2 (tls13:bool) (xe:num->num option) (es:tls_exts)
     (bsize:num) (w:num) [] = NONE /\
  s2n_scc_error_gcc13_O2 tls13 xe es bsize w (CONS (p:int64,c:byte list) l) =
    if bsize < w + 3 then SOME S2N_ERR_STUFFER_IS_FULL
    else if 2 EXP 24 <= LENGTH c then SOME S2N_ERR_INTEGER_OVERFLOW
    else if bsize < w + 6 + LENGTH c then SOME S2N_ERR_STUFFER_IS_FULL
    else if tls13 /\ ~(xe (w + 6 + LENGTH c) = NONE)
    then xe (w + 6 + LENGTH c)
    else s2n_scc_rest_error_gcc13_O2 tls13 bsize
          (w + 6 + LENGTH c + (if tls13 then LENGTH(tls_extensions es) else 0))
          l`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SEND_CERT_CHAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out chk ins cch chain cdata n arr tys iana resp minv sendf shouldf
   b d err cc av rcv snt bdata bsize rc wc hwm fl pc returnaddress
   stackpointer tga mmf msf tlsb ea el ev xa xl xv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 496 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (33 < val av
      ==> !w h j.
            j < n
            ==> s2n_extension_send_should_send_xcontract_gcc13_O2 (shouldf j)
                 256 pc tga mmf msf tlsb ea el ev xa xl xv conn
                 (s2n_els_conn_gcc13_O2 ins cc w h fl
                   (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                   (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 2)
                 (b j) /\
                s2n_extension_send_send_xcontract_gcc13_O2 (sendf j)
                 256 pc tga mmf msf tlsb ea el ev xa xl xv ins conn
                 (s2n_els_conn_gcc13_O2 ins cc w h fl
                   (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                   (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
                 (d j) /\
                s2n_extension_send_send_error_xcontract_gcc13_O2 (sendf j)
                 256 pc tga mmf msf tlsb ea el ev xa xl xv ins conn
                 (s2n_els_conn_gcc13_O2 ins cc w h fl
                   (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                   (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
                 (d j) (err j) /\
                ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
                ~(sendf j = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 496),496))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     (~(chk = word 0)
      ==> nonoverlapping (chk,8) (word_sub stackpointer (word 496),496) /\
          (~(cch = word 0)
           ==> nonoverlapping (word_add cch (word s2n_cert_chain__head),8)
                (word_sub stackpointer (word 496),496))) /\
     (~(conn = word 0) /\ ~(out = word 0) /\ ~(chk = word 0) /\
      ~(cch = word 0) /\ ~(chain = [])
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 496),496; tlsb,libs2n_tls_size;
            ea,el; xa,xl] /\
          val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
          (bdata = word 0 ==> val bsize = 0) /\
          val bdata + val bsize <= 2 EXP 64 /\
          (val bsize <
           val wc + 3 + s2n_scc_room_gcc13_O2 (33 < val av) chain +
           (if 33 < val av then s2n_els_room_gcc13_O2 d n else 0)
           ==> ~bit 1 fl) /\
          (if ins then out = word_add conn (word s2n_connection__handshake__io)
           else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 496),496; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; xa,xl] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 496),496; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size; xa,xl] /\
          (33 < val av
           ==> ALL (nonoverlapping (arr,8 * n))
                [word_sub stackpointer (word 496),496; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; out,40; bdata,val bsize] /\
               (!j. j < n
                    ==> ALL (nonoverlapping (tys j,40))
                         [word_sub stackpointer (word 496),496;
                          tlsb,libs2n_tls_size; conn,s2n_connection_size;
                          out,40; bdata,val bsize])) /\
          ALL (\(p,c). LENGTH c < 2 EXP 32 /\ (cdata p = word 0 ==> c = []) /\
                       ALL (nonoverlapping (p,s2n_cert_size))
                        [word_sub stackpointer (word 496),496;
                         tlsb,libs2n_tls_size; conn,s2n_connection_size;
                         out,40; bdata,val bsize] /\
                       ALL (nonoverlapping (cdata p,LENGTH c))
                        [word_sub stackpointer (word 496),496;
                         tlsb,libs2n_tls_size; conn,s2n_connection_size;
                         out,40; bdata,val bsize])
              chain)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_send_cert_chain) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\ read X2 s = chk /\
               read (memory :> bytes64 chk) s = cch /\
               (~(chk = word 0) /\ ~(cch = word 0)
                ==> s2n_scc_chain_gcc13_O2 cdata
                     (word_add cch (word s2n_cert_chain__head)) chain s) /\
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
               (if conn = word 0 \/ out = word 0 \/ chk = word 0 \/
                   cch = word 0 \/ chain = [] then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(s2n_scc_error_gcc13_O2 (33 < val av)
                           (s2n_scc_list_error_gcc13_O2 iana resp minv b d err
                             av rcv n (val bsize))
                           (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                           (val bsize) (val wc) chain = NONE) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_els_code_gcc13_O2
                        (s2n_scc_error_gcc13_O2 (33 < val av)
                          (s2n_scc_list_error_gcc13_O2 iana resp minv b d err
                            av rcv n (val bsize))
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                          (val bsize) (val wc) chain))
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
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc
                   (word(LENGTH(tls_vector 3
                          (s2n_scc_list_gcc13_O2 (33 < val av)
                            (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                              n)
                            chain)))) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm)
                    (val wc + LENGTH(tls_vector 3
                          (s2n_scc_list_gcc13_O2 (33 < val av)
                            (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                              n)
                            chain)))) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  (if 33 < val av /\
                      ~(s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n = [])
                   then word_and fl (word 251) else fl) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(tls_vector 3
                     (s2n_scc_list_gcc13_O2 (33 < val av)
                       (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                       chain)))) s =
                  tls_vector 3
                   (s2n_scc_list_gcc13_O2 (33 < val av)
                     (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n)
                     chain) /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s =
                  (if 33 < val av
                   then s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n
                   else snt)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 496),496)] ,,
           (if conn = word 0 \/ out = word 0 \/ chk = word 0 \/
               cch = word 0 \/ chain = []
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val bsize - val wc);
                            memory :> bytes(word_add out (word 28),9);
                            memory :> bytes(word_add conn
                              (word s2n_connection__extension_requests_sent),
                              3);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SEND_CERT_CHAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SEND_CERT_CHAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
