(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_parse_client_hello(conn) in the image: the server's parsing of a      *)
(* ClientHello (RFC 8446, 4.1.2) from the handshake stuffer of the struct    *)
(* s2n_connection at conn (conn->handshake.io, whose read cursor is after    *)
(* the handshake header) into the struct s2n_client_hello at                 *)
(* ch = conn + s2n_connection__client_hello (as in                           *)
(* s2n_client_hello_parse_raw_spec.ml). Let hrr be whether the handshake is  *)
(* a TLS 1.3 handshake with a HelloRetryRequest (s2n_pch_hrr_gcc13_O2        *)
(* below, as s2n_is_hello_retry_handshake computes it), so that this         *)
(* ClientHello is the second one. The function                               *)
(*                                                                           *)
(*  - reports S2N_ERR_NULL for a NULL conn, and S2N_ERR_BAD_MESSAGE if hrr   *)
(*    and the sslv2 flag of ch is set (a second ClientHello in the SSLv2     *)
(*    format);                                                               *)
(*  - copies the 840 bytes of ch (the first ClientHello's, for hrr) to its   *)
(*    stack frame (memcpy) and its random to a buffer there                  *)
(*    (s2n_ensure_memmove_trace); for hrr it then fills ch with zeros        *)
(*    (memset);                                                              *)
(*  - copies the unread bytes l of the stuffer into the raw message of ch    *)
(*    (s2n_collect_client_hello): with no unread bytes the error is          *)
(*    S2N_ERR_BAD_MESSAGE, and if the allocation of a block of               *)
(*    m = wc - rc bytes fails it is S2N_ERR_ALLOC; otherwise the raw message *)
(*    becomes the growable blob of the new block (p,m) holding l, and the    *)
(*    read cursor of the stuffer becomes its write cursor wc;                *)
(*  - parses the raw message (s2n_client_hello_parse_raw): if                *)
(*    s2n_get_client_hello_gcc13_O2 l is NONE, the error is                  *)
(*    s2n_client_hello_error_gcc13_O2 l; otherwise the fields of ch are as   *)
(*    s2n_client_hello_fields_gcc13_O2 describes them for the decoded        *)
(*    ClientHello (the version number, the random, the session id, cipher    *)
(*    suites and compression methods, and the table of the extensions,       *)
(*    pointing into the message), the random is erased in the message, and   *)
(*    every blob of ch with a nonzero size is inside the message;            *)
(*  - sets conn's session id length to the length of the legacy_session_id,  *)
(*    copies the session id to conn's session id (from the message), and    *)
(*    sets conn's client protocol version to the version number of ch, or    *)
(*    TLS 1.2 (33) if that is higher (s2n_pch_conn_gcc13_O2);                *)
(*  - for hrr, compares the second ClientHello with the first, by            *)
(*    s2n_pch_retry_ok_gcc13_O2 on their views (s2n_pch_view_gcc13_O2, the  *)
(*    fields that the code reads and the bytes their blobs point at), with   *)
(*    S2N_ERR_BAD_MESSAGE at the first difference;                           *)
(*  - and on every path after the copy, frees the raw message of the copy    *)
(*    (s2n_free, whose result it ignores): for hrr, the block of the first   *)
(*    ClientHello's message, (cdata,calloc), is zeroed and freed.            *)
(*                                                                           *)
(* The result is 0 if the message is decoded (and, for hrr, the comparison   *)
(* succeeds) and -1 with the error in s2n_errno otherwise. The function does *)
(* not look at what s2n_client_hello_parse_raw leaves unread: as             *)
(* s2n_get_client_hello_gcc13_O2 l = SOME(h,rest) with any rest is accepted, *)
(* bytes after the block of extensions and a single byte after the          *)
(* compression methods (taken as no extensions) are not rejected here, and   *)
(* since all the unread bytes of the stuffer are consumed, they are not left *)
(* to a caller either (see FINDINGS.md, 9 and 13).                           *)
(*                                                                           *)
(* The comparison (RFC 8446, 4.1.2 lists what a client may change in the     *)
(* second ClientHello: the key_share, removing early_data, adding a cookie,  *)
(* updating the pre_shared_key, and the padding). The code compares the      *)
(* version number of ch (so legacy_version through 10 * major + minor), the *)
(* legacy_compression_methods, and each of the 21 entries of the table of    *)
(* extensions (the extension types s2n-tls supports; padding is not among    *)
(* them, so it is not compared, nor is any other unsupported type): an entry *)
(* counts as present when the size of its data is not zero. A present        *)
(* entry of the first ClientHello of type early_data (42) must be absent in  *)
(* the second, one of type pre_shared_key (41), supported_versions (43),     *)
(* cookie (44) or key_share (51) may change, and any other must be present   *)
(* with the same data; an entry absent from the first may be present in the *)
(* second only for types 41, 43, 44 and 51. So the code also accepts a       *)
(* changed supported_versions, and it does not notice an extension with      *)
(* empty data that is added or removed, such as an early_data extension      *)
(* (whose data in a ClientHello is empty, RFC 8446, 4.2.10). The random,     *)
(* legacy_session_id and cipher_suites, which RFC 8446 requires to be        *)
(* unchanged, are compared only when s2n_in_test() is true (the unit-test    *)
(* or integration-test flags, test below).                                   *)
(*                                                                           *)
(* The statement covers server connections (mode not S2N_CLIENT, 1, so that  *)
(* hrr does not depend on the client protocol version that the function     *)
(* writes) and ClientHellos in TLS records: the SSLv2-format path            *)
(* (s2n_sslv2_client_hello_parse, taken when the sslv2 flag is set and not   *)
(* hrr) is excluded by a precondition. It assumes the heap as in             *)
(* s2n_collect_client_hello_spec.ml (the allocator interface of              *)
(* utils/alloc_contract.ml, with the owned regions ending below the top of   *)
(* the address space): for a first ClientHello the raw message of ch owns no *)
(* memory (as in a new or wiped connection), and for hrr it is empty or the  *)
(* growable blob of a live block, inside which every blob of ch with a       *)
(* nonzero size lies; the stuffer's unread bytes lie in a live block. The    *)
(* connection is outside the owned regions. The ids of the extension types   *)
(* are as in s2n_client_hello_parse_raw_spec.ml. With alloc h m = (p,h1),    *)
(* the allocator ends in state h2, and the live blocks other than the first  *)
(* ClientHello's keep their contents cont. The function uses 944 bytes of    *)
(* stack for its frame and, below it, at most sk + 352 for its callees.      *)
(*                                                                           *)
(* Note: the postcondition of s2n_client_hello_parse_raw does not say that   *)
(* the bytes of the message other than the random are unchanged (its frame  *)
(* is the whole message), so the bytes that the blobs of ch point at are     *)
(* stated here as they are in memory at the end, not as the bytes of l.      *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_handshake_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_collect_client_hello_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_in_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_parse_client_hello"; "s2n_connection__client_hello";
   "s2n_connection__handshake__io"; "s2n_connection__session_id";
   "s2n_connection__session_id_len"; "s2n_connection__client_protocol_version";
   "s2n_connection__client_hello__sslv2"; "s2n_client_hello__random";
   "s2n_client_hello__legacy_version"; "s2n_client_hello__session_id";
   "s2n_client_hello__cipher_suites"; "s2n_client_hello__compression_methods";
   "s2n_client_hello__extensions"; "libs2n_data"; "libs2n_data_size";
   "data_s2n_in_unit_test_value"; "data_s2n_in_integ_test_value";
   "got_memcpy"; "S2N_ERR_NULL"; "S2N_ERR_BAD_MESSAGE"; "S2N_ERR_ALLOC"];;

(* ------------------------------------------------------------------------- *)
(* Whether the handshake has a HelloRetryRequest (as in                      *)
(* s2n_is_hello_retry_handshake_spec.ml, for a connection that is not NULL). *)
(* ------------------------------------------------------------------------- *)

let s2n_pch_hrr_gcc13_O2 = new_definition
 `s2n_pch_hrr_gcc13_O2 (actual:byte) (mode:int32) (cv:byte) (sv:byte)
                       (htype:int32) <=>
    33 < val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv) /\
    bit 4 htype`;;

(* ------------------------------------------------------------------------- *)
(* The view of a struct s2n_client_hello at ch in the memory m that the      *)
(* comparison uses: the version number (the byte at 832), the 32 bytes of    *)
(* the random, the session id, the cipher suites and the compression methods *)
(* (each the size and the bytes of its blob, s2n_pch_blob_gcc13_O2), and the *)
(* 21 entries of the table of extensions (each the size and bytes of its     *)
(* blob and its 16-bit type).                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_pch_blob_gcc13_O2 = new_definition
 `s2n_pch_blob_gcc13_O2 (b:int64) (m:int64->byte) =
    (read (bytes32(word_add b (word 8))) m,
     read (bytelist(read (bytes64 b) m,
                    val(read (bytes32(word_add b (word 8))) m))) m)`;;

let s2n_pch_view_gcc13_O2 = new_definition
 `s2n_pch_view_gcc13_O2 (ch:int64) (m:int64->byte) =
    (read (bytes8(word_add ch (word s2n_client_hello__legacy_version))) m,
     read (bytelist(word_add ch (word s2n_client_hello__random),32)) m,
     s2n_pch_blob_gcc13_O2
      (word_add ch (word s2n_client_hello__session_id)) m,
     s2n_pch_blob_gcc13_O2
      (word_add ch (word s2n_client_hello__cipher_suites)) m,
     s2n_pch_blob_gcc13_O2
      (word_add ch (word s2n_client_hello__compression_methods)) m,
     (\k. if k < 21
          then s2n_pch_blob_gcc13_O2
                (word_add ch (word(s2n_client_hello__extensions + 32 * k))) m,
               read (bytes16(word_add ch
                      (word(s2n_client_hello__extensions + 24 + 32 * k)))) m
          else (word 0,[]),word 0))`;;

(* ------------------------------------------------------------------------- *)
(* The comparison of the views of the first and the second ClientHello: the  *)
(* version numbers and the compression methods are equal, with test also the *)
(* randoms, session ids and cipher suites, and each pair of entries is       *)
(* accepted by s2n_pch_entry_ok_gcc13_O2 (see the header).                   *)
(* ------------------------------------------------------------------------- *)

let s2n_pch_entry_ok_gcc13_O2 = define
 `s2n_pch_entry_ok_gcc13_O2 (((os:int32),(ob:byte list)),(ot:int16))
                            (((ns:int32),(nb:byte list)),(nt:int16)) <=>
    if ~(os = word 0) then
      (if val ot = 42 then ns = word 0
       else MEM (val ot) [41; 43; 44; 51] \/ os = ns /\ ob = nb)
    else ns = word 0 \/ MEM (val nt) [41; 43; 44; 51]`;;

let s2n_pch_retry_ok_gcc13_O2 = define
 `s2n_pch_retry_ok_gcc13_O2 test
    ((lv0:byte),(r0:byte list),(sid0:int32#byte list),(cs0:int32#byte list),
     (cm0:int32#byte list),(e0:num->(int32#byte list)#int16))
    (lv1,r1,sid1,cs1,cm1,e1) <=>
    lv0 = lv1 /\ cm0 = cm1 /\
    (test ==> r0 = r1 /\ sid0 = sid1 /\ cs0 = cs1) /\
    !k. k < 21 ==> s2n_pch_entry_ok_gcc13_O2 (e0 k) (e1 k)`;;

(* ------------------------------------------------------------------------- *)
(* Every blob of the struct at ch (in the memory m) whose size is not zero   *)
(* lies inside the range (md,n).                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_pch_blob_in_gcc13_O2 = new_definition
 `s2n_pch_blob_in_gcc13_O2 (b:int64) (md:int64) n (m:int64->byte) <=>
    ~(read (bytes32(word_add b (word 8))) m = word 0)
    ==> contained (read (bytes64 b) m,
                   val(read (bytes32(word_add b (word 8))) m)) (md,n)`;;

let s2n_pch_in_gcc13_O2 = new_definition
 `s2n_pch_in_gcc13_O2 (ch:int64) (md:int64) n (m:int64->byte) <=>
    s2n_pch_blob_in_gcc13_O2
     (word_add ch (word s2n_client_hello__session_id)) md n m /\
    s2n_pch_blob_in_gcc13_O2
     (word_add ch (word s2n_client_hello__cipher_suites)) md n m /\
    s2n_pch_blob_in_gcc13_O2
     (word_add ch (word s2n_client_hello__compression_methods)) md n m /\
    !k. k < 21
        ==> s2n_pch_blob_in_gcc13_O2
             (word_add ch (word(s2n_client_hello__extensions + 32 * k)))
             md n m`;;

(* ------------------------------------------------------------------------- *)
(* The fields of the connection after the decoding of the ClientHello h from *)
(* the message at md: the session id length, the client protocol version     *)
(* (the version number, at most TLS 1.2, 33) and the session id, copied from *)
(* the message.                                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_pch_version_gcc13_O2 = new_definition
 `s2n_pch_version_gcc13_O2 (v:int16) =
    word(10 * (val v DIV 256) + val v MOD 256):byte`;;

let s2n_pch_conn_gcc13_O2 = define
 `s2n_pch_conn_gcc13_O2 (conn:int64) (md:int64)
                        (ClientHello v r sid cs m e) s <=>
    read (memory :> bytes8(word_add conn
           (word s2n_connection__session_id_len))) s = word(LENGTH sid) /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__client_protocol_version))) s =
    (if val(s2n_pch_version_gcc13_O2 v) <= 33
     then s2n_pch_version_gcc13_O2 v else word 33) /\
    read (memory :> bytes(word_add conn (word s2n_connection__session_id),
                          LENGTH sid)) s =
    read (memory :> bytes(word_add md (word 35),LENGTH sid)) s`;;

(* ------------------------------------------------------------------------- *)
(* The statement. ch is conn + 2752 (s2n_connection__client_hello), the      *)
(* stuffer is at conn + 1872 (s2n_connection__handshake__io), and the flags  *)
(* of ch, chflags (sslv2 is bit 5), are the byte at conn + 3586.             *)
(* ------------------------------------------------------------------------- *)

let S2N_PARSE_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual mode cv sv htype chflags cdata csize calloc cg
   bdata bsize rc wc l u v lv0 r0 sid0 cs0 cm0 e0
   h cont p h1 h2 pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk
   tga mcf msf mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memcpy_contract mcf ea el ev /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     alloc h (val(word_sub wc rc)) = (p,h1) /\
     h2 = (if cdata = word 0 then (if wc = rc then h else h1)
           else free (if wc = rc then h else h1) cdata) /\
     ALL (\(a,n). val a + n < 2 EXP 64) regions /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 1296)),sk + 1296]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1296)),sk + 1296))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(conn = word 0)
      ==> ~(mode = word 1) /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 1296)),sk + 1296] /\
          (~s2n_pch_hrr_gcc13_O2 actual mode cv sv htype ==> ~bit 5 chflags) /\
          (cdata = word 0 ==> csize = word 0 /\ calloc = word 0) /\
          (~(cdata = word 0)
           ==> s2n_pch_hrr_gcc13_O2 actual mode cv sv htype /\ bit 0 cg /\
               MEM (cdata,val calloc) (live h) /\ val csize <= val calloc) /\
          (~(wc = rc)
           ==> val rc <= val wc /\ val wc <= val bsize /\
               val bdata + val bsize <= 2 EXP 64 /\
               EX (contained (bdata,val bsize)) (live h)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_parse_client_hello) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_hello__sslv2))) s =
                    chflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__client_hello))) s = cdata /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__client_hello + 8)))) s =
                    csize /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__client_hello + 12)))) s =
                    calloc /\
                    read (memory :> bytes8(word_add conn
                           (word(s2n_connection__client_hello + 16)))) s =
                    cg /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__handshake__io))) s = bdata /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__handshake__io + 8)))) s =
                    bsize /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__handshake__io + 24)))) s =
                    rc /\
                    read (memory :> bytes32(word_add conn
                           (word(s2n_connection__handshake__io + 28)))) s =
                    wc /\
                    read (memory :> bytelist(word_add bdata (word(val rc)),
                                             val(word_sub wc rc))) s = l /\
                    (s2n_pch_hrr_gcc13_O2 actual mode cv sv htype
                     ==> s2n_pch_view_gcc13_O2
                          (word_add conn (word s2n_connection__client_hello))
                          (read memory s) = (lv0,r0,sid0,cs0,cm0,e0) /\
                         s2n_pch_in_gcc13_O2
                          (word_add conn (word s2n_connection__client_hello))
                          cdata (val csize) (read memory s))) /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_unit_test_value))) s = u /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_integ_test_value))) s = v /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)
                else if s2n_pch_hrr_gcc13_O2 actual mode cv sv htype /\
                        bit 5 chflags
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE /\
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)
                else
                  heap_repr h2 s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (FILTER (\(q,n). ~(q = cdata)) (live h)) /\
                  (if wc = rc \/ p = word 0 then
                     live h2 = FILTER (\(q,n). ~(q = cdata)) (live h) /\
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word(if wc = rc then S2N_ERR_BAD_MESSAGE
                          else S2N_ERR_ALLOC)
                   else
                     live h2 =
                     CONS (p,val(word_sub wc rc))
                          (FILTER (\(q,n). ~(q = cdata)) (live h)) /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__client_hello))) s = p /\
                     read (memory :> bytes32(word_add conn
                            (word(s2n_connection__client_hello + 8)))) s =
                     word_sub wc rc /\
                     read (memory :> bytes32(word_add conn
                            (word(s2n_connection__client_hello + 12)))) s =
                     word_sub wc rc /\
                     bit 0 (read (memory :> bytes8(word_add conn
                                   (word(s2n_connection__client_hello + 16))))
                                 s) /\
                     read (memory :> bytes32(word_add conn
                            (word(s2n_connection__handshake__io + 24)))) s =
                     wc /\
                     (if s2n_get_client_hello_gcc13_O2 l = NONE then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word(s2n_client_hello_error_gcc13_O2 l)
                      else
                        read (memory :> bytes(word_add p (word 2),32)) s = 0 /\
                        (!h rest.
                           s2n_get_client_hello_gcc13_O2 l = SOME(h,rest)
                           ==> s2n_client_hello_fields_gcc13_O2
                                (word_add conn
                                  (word s2n_connection__client_hello))
                                p h s /\
                               s2n_pch_conn_gcc13_O2 conn p h s) /\
                        s2n_pch_in_gcc13_O2
                         (word_add conn (word s2n_connection__client_hello))
                         p (val(word_sub wc rc)) (read memory s) /\
                        (if ~s2n_pch_hrr_gcc13_O2 actual mode cv sv htype \/
                            s2n_pch_retry_ok_gcc13_O2 (bit 0 u \/ bit 0 v)
                             (lv0,r0,sid0,cs0,cm0,e0)
                             (s2n_pch_view_gcc13_O2
                               (word_add conn
                                 (word s2n_connection__client_hello))
                               (read memory s))
                         then read X0 s = word 0
                         else
                           read X0 s = word 0xffffffff /\
                           read (memory :> bytes32
                                  (word_add tlsb (word tls_s2n_errno))) s =
                           word S2N_ERR_BAD_MESSAGE)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 1296)),sk + 1296)]
            else MAYCHANGE [memory :> bytes(word_add conn
                                             (word s2n_connection__session_id),
                                            34);
                            memory :> bytes(word_add conn
                                    (word(s2n_connection__handshake__io + 24)),
                                            4);
                            memory :> bytes(word_add conn
                                     (word s2n_connection__client_hello),840);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 1296)),sk + 1296)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PARSE_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PARSE_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
