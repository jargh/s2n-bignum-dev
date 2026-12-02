(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_list_send(list_type, conn, out) in the image (see           *)
(* s2n_extension_list_send_spec.ml) with the generalized contracts of the    *)
(* callbacks of s2n_extension_send_gen_spec.ml, for the lists whose          *)
(* callbacks, such as the send callback of key_share, choose their data per  *)
(* call, may fail for reasons of their own, and change the allocator's state *)
(* and AWS-LC's region (ka,kl) and the kex_params of the connection.         *)
(*                                                                           *)
(* As there, the entry list_type of the table data_extension_lists gives the *)
(* array arr of the n types of the list, the type j at tys j with its IANA   *)
(* value iana j, its response flag resp j, its minimum version minv j and    *)
(* its callbacks sendf j and shouldf j. Their generalized contracts are      *)
(* stated for the bytes cc of the connection with the bitmap of the requests *)
(* sent before the call (s2n_els_snt_gcc13_O2), any fields of the stuffer    *)
(* when it is handshake.io (ins), and the kex_params of PS j: the property   *)
(* PS j of the kex_params before the call j, which the callback leaves in    *)
(* PS (SUC j) (and PS j implies PS (SUC j), for a type that is not sent).    *)
(* The should_send callback gives the result b j; the send callback writes   *)
(* data d of D j of length l j, or fails.                                    *)
(*                                                                           *)
(* The statement is for lists of supported types whose extensions all fit    *)
(* after the 2 bytes of the length of the block (with the room               *)
(* s2n_elsg_room_gcc13_O2 l n of the lengths of all the types, below         *)
(* 2 EXP 16), and for non-NULL pointers. The result is the error             *)
(* S2N_ERR_SAFETY for list_type 10 or more; otherwise -1 if a callback       *)
(* fails, and else 0 with the extensions es = s2n_els_exts_gcc13_O2 of the   *)
(* types sent written as tls_extensions es at the write cursor, for some     *)
(* data d with d j in D j of length l j for each type j sent, the cursors    *)
(* advanced over them and the bitmap of the requests sent with the bits of   *)
(* the requests sent. In every case the allocator's live blocks keep their   *)
(* contents and some state of it represents the memory afterwards, and the  *)
(* kex_params satisfy PS n. The flags of the stuffer are not specified       *)
(* afterwards. It uses 80 bytes of stack for its frame and 65616 more for    *)
(* its callees. The statement with the keeping contracts of the send        *)
(* callbacks, S2N_EXTENSION_LIST_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT *)
(* at the end, keeps the decoder ko of AWS-LC's region as well.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The room that the extensions of the first i types can take, from their   *)
(* lengths l.                                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_elsg_room_gcc13_O2 = new_recursive_definition num_RECURSION
 `s2n_elsg_room_gcc13_O2 (l:num->num) 0 = 0 /\
  s2n_elsg_room_gcc13_O2 l (SUC i) = s2n_elsg_room_gcc13_O2 l i + 4 + l i`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["data_extension_lists"; "s2n_extension_type_list__count";
   "s2n_extension_type__should_send";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__io"; "s2n_connection__kex_params";
   "s2n_connection__kex_params_size"];;

let S2N_EXTENSION_LIST_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!list_type conn out ins n arr tys iana resp minv sendf shouldf b PS l D
   cc kx av rcv snt bdata bsize rc wc hwm fl h blocks cont pc returnaddress
   stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65696 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!j. j < n
          ==> s2n_extension_send_should_send_gcontract_gcc13_O2 (shouldf j)
               pc tga mmf msf tlsb ea el ev xa xl xv ins conn
               (s2n_extension_send_put_gcc13_O2 cc
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (b j) /\
              s2n_extension_send_send_gcontract_gcc13_O2 (sendf j) 65536 pc
               tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions heap_repr
               live ins conn
               (s2n_extension_send_put_gcc13_O2 cc
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (PS (SUC j)) (l j) (D j) /\
              (!x. PS j x ==> PS (SUC j) x) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     PS 0 kx /\ kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + 2 + s2n_elsg_room_gcc13_O2 l n <= val bsize /\
     s2n_elsg_room_gcc13_O2 l n < 2 EXP 16 /\
     val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65696),65696;
       conn,s2n_connection_size; out,40; bdata,val bsize; arr,8 * n]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65696),65696))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; out,40;
       bdata,val bsize; arr,8 * n] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; out,40; bdata,val bsize; arr,8 * n] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; out,40; bdata,val bsize;
       arr,8 * n] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; arr,8 * n] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; bdata,val bsize; arr,8 * n] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; arr,8 * n] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40)) regions /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 65696),65696;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                out,40; bdata,val bsize])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = list_type /\ read X1 s = conn /\ read X2 s = out /\
               (val list_type < S2N_EXTENSION_LIST_IDS_COUNT
                ==> read (memory :> bytes64
                       (word(pc + data_extension_lists +
                             s2n_extension_type_list_size * val list_type +
                             s2n_extension_type_list__extension_types))) s =
                    arr /\
                    read (memory :> bytes8
                       (word(pc + data_extension_lists +
                             s2n_extension_type_list_size * val list_type +
                             s2n_extension_type_list__count))) s =
                    word n) /\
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
               s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl /\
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
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?kx'. read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s = kx' /\
                      PS n kx') /\
               (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  (?d. (!j. j < n /\
                            s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j)
                             (b j) av rcv
                            ==> D j (d j) /\ LENGTH(d j) = l j) /\
                       read X0 s = word 0 /\
                       read (memory :> bytes32(word_add out (word 28))) s =
                       word_add wc
                        (word(LENGTH(tls_extensions
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n)))) /\
                       read (memory :> bytes32(word_add out (word 32))) s =
                       word(MAX (val hwm)
                         (val wc + LENGTH(tls_extensions
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n)))) /\
                       read (memory :> bytelist(word_add bdata (word(val wc)),
                         LENGTH(tls_extensions
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                            n)))) s =
                       tls_extensions
                        (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n) /\
                       read (memory :> bytes(word_add conn
                              (word s2n_connection__extension_requests_sent),
                              3)) s =
                       s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65696),
                                      65696);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_LIST_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_LIST_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement with the keeping contracts of the send callbacks (see       *)
(* s2n_extension_send_gen_spec.ml): as the statement above, and in every     *)
(* case the contents m' of AWS-LC's region afterwards have the value         *)
(* ko m' = ko m of their contents m at the start. The statement above        *)
(* follows from it for the decoder \m. T.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!list_type conn out ins n arr tys iana resp minv sendf shouldf b PS l D
   cc kx av rcv snt bdata bsize rc wc hwm fl h blocks cont pc returnaddress
   stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) m
   regions align (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65696 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!j. j < n
          ==> s2n_extension_send_should_send_gcontract_gcc13_O2 (shouldf j)
               pc tga mmf msf tlsb ea el ev xa xl xv ins conn
               (s2n_extension_send_put_gcc13_O2 cc
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (b j) /\
              s2n_extension_send_send_kcontract_gcc13_O2 (sendf j) 65536 pc
               tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr
               live ins conn
               (s2n_extension_send_put_gcc13_O2 cc
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (PS (SUC j)) (l j) (D j) /\
              (!x. PS j x ==> PS (SUC j) x) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     PS 0 kx /\ kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + 2 + s2n_elsg_room_gcc13_O2 l n <= val bsize /\
     s2n_elsg_room_gcc13_O2 l n < 2 EXP 16 /\
     val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65696),65696;
       conn,s2n_connection_size; out,40; bdata,val bsize; arr,8 * n]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65696),65696))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; out,40;
       bdata,val bsize; arr,8 * n] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; out,40; bdata,val bsize; arr,8 * n] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; out,40; bdata,val bsize;
       arr,8 * n] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; arr,8 * n] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; bdata,val bsize; arr,8 * n] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; arr,8 * n] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40)) regions /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 65696),65696;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                out,40; bdata,val bsize])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = list_type /\ read X1 s = conn /\ read X2 s = out /\
               (val list_type < S2N_EXTENSION_LIST_IDS_COUNT
                ==> read (memory :> bytes64
                       (word(pc + data_extension_lists +
                             s2n_extension_type_list_size * val list_type +
                             s2n_extension_type_list__extension_types))) s =
                    arr /\
                    read (memory :> bytes8
                       (word(pc + data_extension_lists +
                             s2n_extension_type_list_size * val list_type +
                             s2n_extension_type_list__count))) s =
                    word n) /\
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
               s2n_esg_conn_gcc13_O2 ins cc kx wc hwm fl /\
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
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?kx'. read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s = kx' /\
                      PS n kx') /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko m) /\
               (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  (?d. (!j. j < n /\
                            s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j)
                             (b j) av rcv
                            ==> D j (d j) /\ LENGTH(d j) = l j) /\
                       read X0 s = word 0 /\
                       read (memory :> bytes32(word_add out (word 28))) s =
                       word_add wc
                        (word(LENGTH(tls_extensions
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n)))) /\
                       read (memory :> bytes32(word_add out (word 32))) s =
                       word(MAX (val hwm)
                         (val wc + LENGTH(tls_extensions
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n)))) /\
                       read (memory :> bytelist(word_add bdata (word(val wc)),
                         LENGTH(tls_extensions
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                            n)))) s =
                       tls_extensions
                        (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n) /\
                       read (memory :> bytes(word_add conn
                              (word s2n_connection__extension_requests_sent),
                              3)) s =
                       s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65696),
                                      65696);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_LIST_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_LIST_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
