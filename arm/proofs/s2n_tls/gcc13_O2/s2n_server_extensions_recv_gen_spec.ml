(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_extensions_recv(conn, in) in the image with the generalized    *)
(* contract of the recv callbacks (s2n_extension_recv_gen_spec.ml), in place *)
(* of the narrow contract of s2n_server_extensions_recv_spec.ml, whose       *)
(* function it computes: the extensions of a ServerHello or                  *)
(* HelloRetryRequest are decoded from the bytes l between the read and       *)
(* write cursors of the stuffer at in into a table of the parsed extensions  *)
(* in the frame (s2n_extension_list_parse: -1 with S2N_ERR_NULL for a NULL   *)
(* in, -1 with S2N_ERR_DUPLICATE_EXTENSION or S2N_ERR_BAD_MESSAGE for bytes  *)
(* that are not decoded); then the supported_versions extension is           *)
(* processed first, with s2n_extension_process(svx, conn, table) for the     *)
(* extension type at svx (the pointer in the GOT slot of                     *)
(* s2n_server_supported_versions_extension), and the result is -1 (with the  *)
(* error of the call) if that fails; then s2n_is_hello_retry_message(conn)   *)
(* chooses the list, from the handshake of the connection after that call:   *)
(* S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST for a HelloRetryRequest,           *)
(* S2N_EXTENSION_LIST_SERVER_HELLO_TLS13 if it is not one and the server     *)
(* protocol version of the connection (the byte at                           *)
(* s2n_connection__server_protocol_version, which the supported_versions     *)
(* extension sets) is above 33 (TLS 1.2), S2N_EXTENSION_LIST_SERVER_HELLO_   *)
(* DEFAULT otherwise, and s2n_extension_list_process(list, conn, table)      *)
(* processes the types of that list, its result (0 or -1) being the result.  *)
(*                                                                           *)
(* As in s2n_extension_list_process_gen_spec.ml and                          *)
(* s2n_extension_list_recv_gen_spec.ml the outcome of a callback is not a    *)
(* function of the state: the statement threads the states (m,c) of          *)
(* AWS-LC's region and of the bytes of the connection that the calls can     *)
(* leave. The supported_versions extension has the type at svx (the IANA     *)
(* value iana0, response flag resp0, minimum version minv0, callbacks recvf0 *)
(* and mfn0, which are not NULL, and the contracts and the outcome relations *)
(* R0 and E0 and the results mb0, mw0' and merr0 of the generalized contract *)
(* and of s2n_extension_is_missing_spec.ml for the bytes cc of the           *)
(* connection and the contents ma of AWS-LC's region at the call, as for any *)
(* call of s2n_extension_process_gen_spec.ml with its entry of the table not *)
(* processed and received if iana0 is a type of the extensions es, with the  *)
(* data s2n_elr_data_gcc13_O2): s2n_sgr_ok_gcc13_O2 is the relation of its   *)
(* success (the state m1, c1 afterwards) and s2n_sgr_err_gcc13_O2 that of    *)
(* its failure. The list is the value of s2n_sgr_list_gcc13_O2 for the       *)
(* bytes c1                                                                  *)
(* of the connection after that call (and the TLS 1.2 handshakes hs12), and  *)
(* is one of the three lists of the library, whose data (the array arrk of   *)
(* the nk types tysk j with their fields and callbacks, for k = 1 for the    *)
(* HelloRetryRequest, 2 for the default list and 3 for TLS 1.3) are the      *)
(* constant data of the image, given as preconditions of the state for all   *)
(* three. The processing of the list is that of                              *)
(* s2n_extension_list_recv_gen_spec.ml (the relations s2n_elrg_reach and     *)
(* s2n_elrg_error) with the                                                  *)
(* type iana0 processed before (its entry of the table is marked): the       *)
(* callbacks of the types of the list k are given for every state that can   *)
(* be reached from m1, c1 when the list is the one chosen, and the           *)
(* handshake type and message number after the first call are in the range   *)
(* of the table of handshakes (the precondition of                           *)
(* s2n_is_hello_retry_message_spec.ml).                                      *)
(*                                                                           *)
(* The result is -1 with S2N_ERR_NULL for a NULL in, with                    *)
(* S2N_ERR_DUPLICATE_EXTENSION or S2N_ERR_BAD_MESSAGE if the bytes are not   *)
(* decoded (the contents of AWS-LC's region are unchanged in both cases);    *)
(* otherwise the read cursor of the stuffer is after the block of the        *)
(* extensions and its tainted flag is set (as s2n_extension_list_parse       *)
(* leaves them), and the result is -1 with the error of the supported_       *)
(* versions extension, -1 with the error of the call i of the chosen list    *)
(* that fails (a state m, c that the first i calls of the list can leave),   *)
(* or 0 with a state m', c2 that its n calls can leave. The allocator is in  *)
(* some state that represents the memory afterwards and in which the blocks  *)
(* of the caller are live with their contents; AWS-LC's region keeps the     *)
(* value of the decoder ko.                                                  *)
(*                                                                           *)
(* The statement assumes the preconditions of s2n_extension_list_recv_gen_   *)
(* spec.ml about the stuffer, the lists and their types, and the same of the *)
(* type at svx (not NULL, disjoint from the stack, the stuffer, the          *)
(* connection, AWS-LC's region, the allocator's regions and the thread-local *)
(* variables); it uses 752 bytes of stack for its frame and 65760 more for   *)
(* its callees, and assumes that the stack does not contain the address 0.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_recv_gen_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_extensions_recv"; "got_s2n_server_supported_versions_extension";
   "s2n_connection__server_protocol_version";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine";
   "S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST";
   "S2N_EXTENSION_LIST_SERVER_HELLO_TLS13";
   "S2N_EXTENSION_LIST_SERVER_HELLO_DEFAULT"; "HELLO_RETRY_MSG";
   "data_extension_lists"; "data_tls13_handshakes"; "data_handshakes"];;

(* ------------------------------------------------------------------------- *)
(* The list that the function chooses, from the bytes c1 of the connection   *)
(* after the supported_versions extension and the contents hs12 of the table *)
(* of the TLS 1.2 handshakes: for a HelloRetryRequest (the test of           *)
(* s2n_is_hello_retry_message_spec.ml for the state machine, handshake type  *)
(* and message number of c1) the list for it, otherwise the list for TLS 1.3 *)
(* if the server protocol version (the byte at                               *)
(* s2n_connection__server_protocol_version) is above 33 (TLS 1.2), and the   *)
(* default list otherwise.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_sgr_list_gcc13_O2 = new_definition
 `s2n_sgr_list_gcc13_O2 (hs12:num) (c1:num) =
    if s2n_conn_message_type_gcc13_O2
        (word(s2n_elp_bytes_gcc13_O2 c1
               s2n_connection__handshake__state_machine 4):int32) hs12
        (s2n_elp_bytes_gcc13_O2 c1 s2n_connection__handshake__handshake_type 4)
        (s2n_elp_bytes_gcc13_O2 c1 s2n_connection__handshake__message_number
          4) = HELLO_RETRY_MSG
    then S2N_EXTENSION_LIST_HELLO_RETRY_REQUEST
    else if 33 < s2n_elp_bytes_gcc13_O2 c1
                  s2n_connection__server_protocol_version 1
    then S2N_EXTENSION_LIST_SERVER_HELLO_TLS13
    else S2N_EXTENSION_LIST_SERVER_HELLO_DEFAULT`;;

(* ------------------------------------------------------------------------- *)
(* The call for the supported_versions extension, whose entry in the table   *)
(* is not processed and has data if iana0 is a type of es: its relation of   *)
(* success (from the bytes cc and the contents ma to c1 and m1) and failure  *)
(* (the error e, the contents m' afterwards), those of s2n_epg_ok_gcc13_O2   *)
(* and s2n_epg_err_gcc13_O2 for a table outside the connection.              *)
(* ------------------------------------------------------------------------- *)

let s2n_sgr_ok_gcc13_O2 = new_definition
 `s2n_sgr_ok_gcc13_O2 (es:tls_exts) (iana0:int16) (resp0:byte)
    (minv0:int16) (wo0:num) (wl0:num) (mw0':num) (mb0:bool)
    (R0:num->num->num->bool) (cc:num) (ma:num) (m1:num) (c1:num) <=>
    s2n_epg_ok_gcc13_O2 F iana0 resp0 minv0 (s2n_elp_av_gcc13_O2 cc)
     (s2n_elp_bytes_gcc13_O2 cc s2n_connection__extension_requests_sent 3)
     (s2n_elp_bytes_gcc13_O2 cc s2n_connection__extension_requests_received 3)
     (s2n_elp_bytes_gcc13_O2 cc s2n_connection__extension_responses_received
       3)
     (word 0) wo0 wl0 mw0' mb0 R0 (MEM iana0 (MAP FST es)) T ma m1 cc c1`;;

let s2n_sgr_err_gcc13_O2 = new_definition
 `s2n_sgr_err_gcc13_O2 (es:tls_exts) (iana0:int16) (resp0:byte)
    (minv0:int16) (merr0:num) (mb0:bool) (E0:num->num->num->bool)
    (cc:num) (ma:num) (m':num) (e:num) <=>
    s2n_epg_err_gcc13_O2 iana0 resp0 minv0 (s2n_elp_av_gcc13_O2 cc)
     (s2n_elp_bytes_gcc13_O2 cc s2n_connection__extension_requests_sent 3)
     (word 0) merr0 mb0 E0 (MEM iana0 (MAP FST es)) T ma m' e`;;

(* ------------------------------------------------------------------------- *)
(* The processing of a list, with the type iana0 processed before it, from   *)
(* the state m1, c1: the failure of its call i, for the error e and the      *)
(* contents m' of AWS-LC's region afterwards, and its success, with the      *)
(* contents m' and the bytes c2.                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_sgr_lerr_gcc13_O2 = new_definition
 `s2n_sgr_lerr_gcc13_O2 (es:tls_exts) (iana0:int16) (n:num)
    (iana:num->int16) (resp:num->byte) (minv:num->int16) (wo:num->num)
    (wl:num->num) (mw':num->num->num) (mb:num->num->bool)
    (R:num->num->num->num->num->bool) (merr:num->num->num)
    (E:num->num->num->num->num->bool) (c1:num) (m1:num) (m':num) (e:num) <=>
    ?i m c. i < n /\
            s2n_elrg_reach_gcc13_O2 [iana0] es iana resp minv wo wl mw' mb R
             c1 m1 i m c /\
            s2n_elrg_error_gcc13_O2 [iana0] es iana resp minv merr mb E i m c
             m' e`;;

let s2n_sgr_lok_gcc13_O2 = new_definition
 `s2n_sgr_lok_gcc13_O2 (es:tls_exts) (iana0:int16) (n:num)
    (iana:num->int16) (resp:num->byte) (minv:num->int16) (wo:num->num)
    (wl:num->num) (mw':num->num->num) (mb:num->num->bool)
    (R:num->num->num->num->num->bool) (c1:num) (m1:num) (m':num)
    (c2:num) <=>
    s2n_elrg_reach_gcc13_O2 [iana0] es iana resp minv wo wl mw' mb R c1 m1 n
     m' c2`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_EXTENSIONS_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stuffer svx iana0 resp0 minv0 recvf0 mfn0 wo0 wl0
   (R0:num->num->num->bool) (E0:num->num->num->bool) mb0 mw0' merr0
   n1 arr1 tys1 iana1 resp1 minv1 recvf1 mfn1 wo1 wl1
   (R1:num->num->num->num->num->bool)
   (E1:num->num->num->num->num->bool) (mb1:num->num->bool)
   (mw1:num->num->num) (merr1:num->num->num)
   n2 arr2 tys2 iana2 resp2 minv2 recvf2 mfn2 wo2 wl2
   (R2:num->num->num->num->num->bool)
   (E2:num->num->num->num->num->bool) (mb2:num->num->bool)
   (mw2:num->num->num) (merr2:num->num->num)
   n3 arr3 tys3 iana3 resp3 minv3 recvf3 mfn3 wo3 wl3
   (R3:num->num->num->num->num->bool)
   (E3:num->num->num->num->num->bool) (mb3:num->num->bool)
   (mw3:num->num->num) (merr3:num->num->num)
   cc hs12 bdata bsize rc wc fl l es r h blocks cont ma
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl
   (ko:num->K) regions align (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 66512 <= val stackpointer /\
     n1 < 256 /\ n2 < 256 /\ n3 < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (s2n_get_extension_list_gcc13_O2 l = NONE \/
      s2n_get_extension_list_gcc13_O2 l = SOME(es,r)) /\
     (s2n_get_extension_list_gcc13_O2 l = SOME(es,r)
      ==> (MEM iana0 (MAP FST es)
           ==> s2n_extension_recv_recv_gcontract_gcc13_O2 recvf0 65536 pc tga
                mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr
                live conn cc (s2n_elr_data_gcc13_O2 iana0 es) R0 E0) /\
          (~(MEM iana0 (MAP FST es))
           ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2 mfn0 256
                pc tga mmf msf tlsb ea el ev conn cc
                (word_add conn (word wo0)) wl0
                (s2n_elp_bytes_gcc13_O2 cc wo0 wl0) mb0 mw0' merr0)) /\
     (!m1 c1.
        s2n_get_extension_list_gcc13_O2 l = SOME(es,r) /\
        s2n_sgr_ok_gcc13_O2 es iana0 resp0 minv0 wo0 wl0 mw0' mb0 R0 cc ma
         m1 c1
        ==> s2n_elp_bytes_gcc13_O2 c1
             s2n_connection__handshake__handshake_type 4 < 256 /\
            s2n_elp_bytes_gcc13_O2 c1
             s2n_connection__handshake__message_number 4 < 32) /\
     (!m1 c1.
        s2n_get_extension_list_gcc13_O2 l = SOME(es,r) /\
        s2n_sgr_ok_gcc13_O2 es iana0 resp0 minv0 wo0 wl0 mw0' mb0 R0 cc ma
         m1 c1 /\ s2n_sgr_list_gcc13_O2 hs12 c1 = 1
        ==> !i m c.
              i < n1 /\
              s2n_elrg_reach_gcc13_O2 [iana0] es iana1 resp1 minv1
               wo1 wl1 mw1 mb1 R1 c1 m1 i m c
              ==> (MEM (iana1 i) (MAP FST es)
                   ==> s2n_extension_recv_recv_gcontract_gcc13_O2
                        (recvf1 i) 65536 pc tga mmf msf tlsb ea el ev xa
                        xl xv dv ka kl ko regions heap_repr live conn c
                        (s2n_elr_data_gcc13_O2 (iana1 i) es) (R1 i c)
                        (E1 i c)) /\
                  (~(MEM (iana1 i) (MAP FST es))
                   ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
                        (mfn1 i) 256 pc tga mmf msf tlsb ea el ev conn c
                        (word_add conn (word(wo1 i))) (wl1 i)
                        (s2n_elp_bytes_gcc13_O2 c (wo1 i) (wl1 i))
                        (mb1 i c) (mw1 i c) (merr1 i c))) /\
     (!m1 c1.
        s2n_get_extension_list_gcc13_O2 l = SOME(es,r) /\
        s2n_sgr_ok_gcc13_O2 es iana0 resp0 minv0 wo0 wl0 mw0' mb0 R0 cc ma
         m1 c1 /\ s2n_sgr_list_gcc13_O2 hs12 c1 = 2
        ==> !i m c.
              i < n2 /\
              s2n_elrg_reach_gcc13_O2 [iana0] es iana2 resp2 minv2
               wo2 wl2 mw2 mb2 R2 c1 m1 i m c
              ==> (MEM (iana2 i) (MAP FST es)
                   ==> s2n_extension_recv_recv_gcontract_gcc13_O2
                        (recvf2 i) 65536 pc tga mmf msf tlsb ea el ev xa
                        xl xv dv ka kl ko regions heap_repr live conn c
                        (s2n_elr_data_gcc13_O2 (iana2 i) es) (R2 i c)
                        (E2 i c)) /\
                  (~(MEM (iana2 i) (MAP FST es))
                   ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
                        (mfn2 i) 256 pc tga mmf msf tlsb ea el ev conn c
                        (word_add conn (word(wo2 i))) (wl2 i)
                        (s2n_elp_bytes_gcc13_O2 c (wo2 i) (wl2 i))
                        (mb2 i c) (mw2 i c) (merr2 i c))) /\
     (!m1 c1.
        s2n_get_extension_list_gcc13_O2 l = SOME(es,r) /\
        s2n_sgr_ok_gcc13_O2 es iana0 resp0 minv0 wo0 wl0 mw0' mb0 R0 cc ma
         m1 c1 /\ s2n_sgr_list_gcc13_O2 hs12 c1 = 3
        ==> !i m c.
              i < n3 /\
              s2n_elrg_reach_gcc13_O2 [iana0] es iana3 resp3 minv3
               wo3 wl3 mw3 mb3 R3 c1 m1 i m c
              ==> (MEM (iana3 i) (MAP FST es)
                   ==> s2n_extension_recv_recv_gcontract_gcc13_O2
                        (recvf3 i) 65536 pc tga mmf msf tlsb ea el ev xa
                        xl xv dv ka kl ko regions heap_repr live conn c
                        (s2n_elr_data_gcc13_O2 (iana3 i) es) (R3 i c)
                        (E3 i c)) /\
                  (~(MEM (iana3 i) (MAP FST es))
                   ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
                        (mfn3 i) 256 pc tga mmf msf tlsb ea el ev conn c
                        (word_add conn (word(wo3 i))) (wl3 i)
                        (s2n_elp_bytes_gcc13_O2 c (wo3 i) (wl3 i))
                        (mb3 i c) (mw3 i c) (merr3 i c))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(svx = word 0) /\ ~(recvf0 = word 0) /\ ~(mfn0 = word 0) /\
     MEM iana0 s2n_supported_extensions_gcc13_O2 /\
     wo0 + wl0 <= s2n_connection_size /\
     (wo0 + wl0 <= s2n_connection__extension_requests_sent \/
      s2n_connection__extension_requests_sent + 9 <= wo0) /\
     (wo0 + wl0 <= s2n_connection__client_hello__extensions \/
      s2n_connection__client_hello__extensions +
      s2n_parsed_extensions_list_size <= wo0) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 66512),66512;
       conn,s2n_connection_size; stuffer,40]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 66512),66512))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; stuffer,40] /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ALL (nonoverlapping (svx,40))
      [word_sub stackpointer (word 66512),66512; tlsb,libs2n_tls_size;
       ka,kl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (svx,40)) regions /\
     ALL (nonoverlapping (arr1,8 * n1))
      [word_sub stackpointer (word 66512),66512; tlsb,libs2n_tls_size;
       ka,kl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (arr1,8 * n1)) regions /\
     (!j. j < n1
          ==> ~(tys1 j = word 0) /\ ~(recvf1 j = word 0) /\
              ~(mfn1 j = word 0) /\
              MEM (iana1 j) s2n_supported_extensions_gcc13_O2 /\
              ALL (nonoverlapping (tys1 j,40))
               [word_sub stackpointer (word 66512),66512;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                stuffer,40] /\
              ALL (nonoverlapping (tys1 j,40)) regions /\
              wo1 j + wl1 j <= s2n_connection_size /\
              (wo1 j + wl1 j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo1 j) /\
              (wo1 j + wl1 j <= s2n_connection__client_hello__extensions \/
               s2n_connection__client_hello__extensions +
               s2n_parsed_extensions_list_size <= wo1 j)) /\
     ALL (nonoverlapping (arr2,8 * n2))
      [word_sub stackpointer (word 66512),66512; tlsb,libs2n_tls_size;
       ka,kl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (arr2,8 * n2)) regions /\
     (!j. j < n2
          ==> ~(tys2 j = word 0) /\ ~(recvf2 j = word 0) /\
              ~(mfn2 j = word 0) /\
              MEM (iana2 j) s2n_supported_extensions_gcc13_O2 /\
              ALL (nonoverlapping (tys2 j,40))
               [word_sub stackpointer (word 66512),66512;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                stuffer,40] /\
              ALL (nonoverlapping (tys2 j,40)) regions /\
              wo2 j + wl2 j <= s2n_connection_size /\
              (wo2 j + wl2 j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo2 j) /\
              (wo2 j + wl2 j <= s2n_connection__client_hello__extensions \/
               s2n_connection__client_hello__extensions +
               s2n_parsed_extensions_list_size <= wo2 j)) /\
     ALL (nonoverlapping (arr3,8 * n3))
      [word_sub stackpointer (word 66512),66512; tlsb,libs2n_tls_size;
       ka,kl; conn,s2n_connection_size; stuffer,40] /\
     ALL (nonoverlapping (arr3,8 * n3)) regions /\
     (!j. j < n3
          ==> ~(tys3 j = word 0) /\ ~(recvf3 j = word 0) /\
              ~(mfn3 j = word 0) /\
              MEM (iana3 j) s2n_supported_extensions_gcc13_O2 /\
              ALL (nonoverlapping (tys3 j,40))
               [word_sub stackpointer (word 66512),66512;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                stuffer,40] /\
              ALL (nonoverlapping (tys3 j,40)) regions /\
              wo3 j + wl3 j <= s2n_connection_size /\
              (wo3 j + wl3 j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo3 j) /\
              (wo3 j + wl3 j <= s2n_connection__client_hello__extensions \/
               s2n_connection__client_hello__extensions +
               s2n_parsed_extensions_list_size <= wo3 j)) /\
     (~(stuffer = word 0)
      ==> nonoverlapping (svx,40) (bdata,val bsize) /\
          (!j. j < n1
               ==> nonoverlapping (tys1 j,40) (bdata,val bsize)) /\ (!j. j < n2
               ==> nonoverlapping (tys2 j,40) (bdata,val bsize)) /\ (!j. j < n3
               ==> nonoverlapping (tys3 j,40) (bdata,val bsize)) /\
          ~(bdata = word 0) /\ val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          nonoverlapping (stuffer,40) (bdata,val bsize) /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 66512),66512; tlsb,libs2n_tls_size;
            ea,el; xa,xl; ka,kl; conn,s2n_connection_size] /\
          ALL (nonoverlapping (bdata,val bsize)) regions)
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
                            s2n_extension_type_list_size * 1 +
                            s2n_extension_type_list__extension_types))) s =
               arr1 /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size * 1 +
                            s2n_extension_type_list__count))) s = word n1 /\
               (!j. j < n1
                    ==> read (memory :> bytes64(word_add arr1 (word(8 * j))))
                             s = tys1 j /\
                        read (memory :> bytes16(tys1 j)) s = iana1 j /\
                        read (memory :> bytes8(word_add (tys1 j)
                               (word s2n_extension_type__is_response))) s =
                        resp1 j /\
                        read (memory :> bytes16(word_add (tys1 j)
                               (word s2n_extension_type__minimum_version)))
                             s = minv1 j /\
                        read (memory :> bytes64(word_add (tys1 j)
                               (word s2n_extension_type__recv))) s =
                        recvf1 j /\
                        read (memory :> bytes64(word_add (tys1 j)
                               (word s2n_extension_type__if_missing))) s =
                        mfn1 j) /\
               read (memory :> bytes64
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size * 2 +
                            s2n_extension_type_list__extension_types))) s =
               arr2 /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size * 2 +
                            s2n_extension_type_list__count))) s = word n2 /\
               (!j. j < n2
                    ==> read (memory :> bytes64(word_add arr2 (word(8 * j))))
                             s = tys2 j /\
                        read (memory :> bytes16(tys2 j)) s = iana2 j /\
                        read (memory :> bytes8(word_add (tys2 j)
                               (word s2n_extension_type__is_response))) s =
                        resp2 j /\
                        read (memory :> bytes16(word_add (tys2 j)
                               (word s2n_extension_type__minimum_version)))
                             s = minv2 j /\
                        read (memory :> bytes64(word_add (tys2 j)
                               (word s2n_extension_type__recv))) s =
                        recvf2 j /\
                        read (memory :> bytes64(word_add (tys2 j)
                               (word s2n_extension_type__if_missing))) s =
                        mfn2 j) /\
               read (memory :> bytes64
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size * 3 +
                            s2n_extension_type_list__extension_types))) s =
               arr3 /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size * 3 +
                            s2n_extension_type_list__count))) s = word n3 /\
               (!j. j < n3
                    ==> read (memory :> bytes64(word_add arr3 (word(8 * j))))
                             s = tys3 j /\
                        read (memory :> bytes16(tys3 j)) s = iana3 j /\
                        read (memory :> bytes8(word_add (tys3 j)
                               (word s2n_extension_type__is_response))) s =
                        resp3 j /\
                        read (memory :> bytes16(word_add (tys3 j)
                               (word s2n_extension_type__minimum_version)))
                             s = minv3 j /\
                        read (memory :> bytes64(word_add (tys3 j)
                               (word s2n_extension_type__recv))) s =
                        recvf3 j /\
                        read (memory :> bytes64(word_add (tys3 j)
                               (word s2n_extension_type__if_missing))) s =
                        mfn3 j) /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s = num_of_wordlist tls13_handshakes_gcc13_O2 /\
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
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = ma /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko ma /\
                     (if stuffer = word 0 then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL /\ m' = ma
                      else if s2n_get_extension_list_gcc13_O2 l = NONE then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word(if s2n_extension_list_duplicate_gcc13_O2 l
                             then S2N_ERR_DUPLICATE_EXTENSION
                             else S2N_ERR_BAD_MESSAGE) /\ m' = ma
                      else
                        read (memory :> bytes32(word_add stuffer (word 24)))
                             s = word(val wc - LENGTH r) /\
                        read (memory :> bytes8(word_add stuffer (word 36)))
                             s = word_or fl (word 4) /\
                        (read X0 s = word 0xffffffff /\
                         (?e. read (memory :> bytes32
                                     (word_add tlsb (word tls_s2n_errno))) s =
                              word e /\
                              s2n_sgr_err_gcc13_O2 es iana0 resp0 minv0 merr0
                               mb0 E0 cc ma m' e) \/
                         ?m1 c1.
                           s2n_sgr_ok_gcc13_O2 es iana0 resp0 minv0 wo0 wl0
                            mw0' mb0 R0 cc ma m1 c1 /\
                           (read X0 s = word 0xffffffff /\
                            (?e. read (memory :> bytes32
                                        (word_add tlsb
                                          (word tls_s2n_errno))) s =
                                 word e /\
                                 (s2n_sgr_list_gcc13_O2 hs12 c1 = 1 /\
                                  s2n_sgr_lerr_gcc13_O2 es iana0 n1 iana1
                                   resp1 minv1 wo1 wl1 mw1 mb1 R1 merr1 E1 c1
                                   m1 m' e \/
                                  s2n_sgr_list_gcc13_O2 hs12 c1 = 2 /\
                                  s2n_sgr_lerr_gcc13_O2 es iana0 n2 iana2
                                   resp2 minv2 wo2 wl2 mw2 mb2 R2 merr2 E2 c1
                                   m1 m' e \/
                                  s2n_sgr_list_gcc13_O2 hs12 c1 = 3 /\
                                  s2n_sgr_lerr_gcc13_O2 es iana0 n3 iana3
                                   resp3 minv3 wo3 wl3 mw3 mb3 R3 merr3 E3 c1
                                   m1 m' e)) \/
                            read X0 s = word 0 /\
                            (?c2. read (memory :> bytes
                                         (conn,s2n_connection_size)) s = c2 /\
                                  (s2n_sgr_list_gcc13_O2 hs12 c1 = 1 /\
                                   s2n_sgr_lok_gcc13_O2 es iana0 n1 iana1
                                    resp1 minv1 wo1 wl1 mw1 mb1 R1 c1 m1 m'
                                    c2 \/
                                   s2n_sgr_list_gcc13_O2 hs12 c1 = 2 /\
                                   s2n_sgr_lok_gcc13_O2 es iana0 n2 iana2
                                    resp2 minv2 wo2 wl2 mw2 mb2 R2 c1 m1 m'
                                    c2 \/
                                   s2n_sgr_list_gcc13_O2 hs12 c1 = 3 /\
                                   s2n_sgr_lok_gcc13_O2 es iana0 n3 iana3
                                    resp3 minv3 wo3 wl3 mw3 mb3 R3 c1 m1 m'
                                    c2)))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 66512),
                                      66512);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_SERVER_EXTENSIONS_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_EXTENSIONS_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
