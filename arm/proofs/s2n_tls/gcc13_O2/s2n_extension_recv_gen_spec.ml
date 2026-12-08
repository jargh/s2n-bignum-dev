(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The generalized contract of the receive callbacks of the extension types  *)
(* of s2n_extension_recv_spec.ml, which the recv callback of the key_share   *)
(* extension of a server, s2n_client_key_share_recv, can meet (as the        *)
(* generalized contracts of s2n_extension_send_gen_spec.ml are those of the  *)
(* send callbacks), and the statement of s2n_extension_recv(ext, conn, in)   *)
(* in the image with it.                                                     *)
(*                                                                           *)
(* The contract of s2n_extension_recv_spec.ml gives a callback 512 bytes of  *)
(* stack, one region (wa,wl) of memory that it may write, no allocator and   *)
(* no AWS-LC, and fixes its outcome (the result b, the contents cw' of the   *)
(* region and the error err) for the bytes of the connection. The recv       *)
(* callbacks of key_share, pre_shared_key, quic_transport_parameters and     *)
(* session_ticket allocate (a KEM key, the list of the PSKs, the blob of     *)
(* the peer's QUIC parameters, the ticket), call AWS-LC (the key share and   *)
(* the binder), use thousands of bytes of stack, write several fields of the *)
(* connection and may fail whenever the library or the allocator fails, so   *)
(* their outcome is not a function of the state that the callers fix.        *)
(*                                                                           *)
(* The generalized contract (gcontract) for a callback at f, with the bytes  *)
(* cc of the connection at conn, the data d between the cursors of a valid   *)
(* stuffer, and two relations R and E on the contents of AWS-LC's region:    *)
(* from any state with them, the allocator in a state h with some live       *)
(* blocks (blocks) whose contents are cont, AWS-LC's region (ka,kl) with the *)
(* contents m, the library's data (the GOT, the tables and the relocated     *)
(* objects) with the contents dv, and a second region (xa,xl) with the       *)
(* contents xv (the structures that the callback reads through the           *)
(* connection: the configuration and the policy), the callback returns       *)
(* either a non-negative result, with the bytes c' of the connection and the *)
(* contents m' of AWS-LC's region afterwards in R m c' m', or a negative one *)
(* (bit 31 of w0), with s2n_errno set to some e and the contents m' of       *)
(* AWS-LC's region afterwards in E m e m'; and in both cases the allocator   *)
(* is in some state that represents the memory and in which the blocks of    *)
(* the caller are live (with their contents kept), and ko m' = ko m for the  *)
(* decoder ko (the objects that the decoder reads, such as the digest        *)
(* contexts of the transcript, are as they were: the keeping form of the     *)
(* contracts of s2n_extension_send_gen_spec.ml, with ko = \m. T for no       *)
(* constraint). R and E carry what the callback does to AWS-LC's objects     *)
(* (the key objects that key_share creates for the client's share, the       *)
(* others kept) besides what it does to the connection. It may change only:  *)
(* 65536 bytes of stack below the stack                                      *)
(* pointer (n = 65536 as for the send callbacks; the callbacks proved have   *)
(* 2528 bytes), the cursors and flags of the stuffer (13 bytes from 24),     *)
(* AWS-LC's region, the thread-local block, the regions that the allocator   *)
(* owns, and the connection except the 9 bytes of the bitmaps of the         *)
(* extensions (s2n_connection__extension_requests_sent, ..._received and     *)
(* responses_received: only s2n_extension_recv writes them) and the table of *)
(* the parsed extensions of the ClientHello inside the connection            *)
(* (s2n_connection__client_hello__extensions, 704 bytes: only                *)
(* s2n_extension_process writes it). What it does to the other bytes is the  *)
(* content of R: a callback that fixes its outcome (the narrow contract)     *)
(* has R m c' m' as c' = s2n_elp_put cc wo wl cw' and m' = m, and E m e m'   *)
(* as e = err and m' = m; key_share's R says which bytes it keeps            *)
(* (s2n_erg_keeps), the fields that it writes and the key objects.           *)
(*                                                                           *)
(* The lifting lemma S2N_ERG_NARROW_LIFT: a callback that meets the narrow   *)
(* contract for a region (conn + wo,wl) of the connection (disjoint from     *)
(* the 9 bytes of the bitmaps and from the table) meets the generalized one, *)
(* for every allocator model, second region, state of AWS-LC and decoder,    *)
(* with that R and E (so that no callback proof is redone).                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__extension_requests_sent";
   "s2n_connection__extension_requests_received";
   "s2n_connection__extension_responses_received";
   "s2n_connection__client_hello__extensions";
   "s2n_parsed_extensions_list_size";
   "libs2n_data"; "libs2n_data_size"];;

let () = assert (layout "s2n_connection__extension_requests_sent" = 80 &&
                 layout "s2n_connection__client_hello__extensions" = 2808 &&
                 layout "s2n_parsed_extensions_list_size" = 704 &&
                 layout "s2n_connection_size" = 4280);;

(* ------------------------------------------------------------------------- *)
(* The generalized contract of a recv callback at f.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_recv_recv_gcontract_gcc13_O2 = new_definition
 `s2n_extension_recv_recv_gcontract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (xa:int64) (xl:num) (xv:num)
    (dv:num) (ka:int64) (kl:num) (ko:num->K) (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (conn:int64) (cc:num) (d:byte list) (R:num->num->num->bool)
    (E:num->num->num->bool) <=>
  !stuffer bdata bsize rc wc hwm fl h blocks cont m returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ n <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word n),n;
       conn,s2n_connection_size; stuffer,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; stuffer,40;
       bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = d /\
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
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko m /\
                     (~bit 31 (read W0 s) /\
                      (?c'. read (memory :> bytes(conn,s2n_connection_size))
                                 s = c' /\ R m c' m') \/
                      bit 31 (read W0 s) /\
                      (?e. read (memory :> bytes32
                                 (word_add tlsb (word tls_s2n_errno))) s =
                           word e /\ E m e m'))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add stuffer (word 24),13);
                      memory :> bytes(conn,80);
                      memory :> bytes(word_add conn (word 89),2719);
                      memory :> bytes(word_add conn (word 3512),768);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection that stay as they were: for a list k of       *)
(* pieces (offset,length), the bytes of c' at each piece are those of c.     *)
(* ------------------------------------------------------------------------- *)

let s2n_erg_keeps_gcc13_O2 = new_definition
 `s2n_erg_keeps_gcc13_O2 (k:(num#num)list) (c:num) (c':num) <=>
    ALL (\(p,l). s2n_elp_bytes_gcc13_O2 c' p l =
                 s2n_elp_bytes_gcc13_O2 c p l) k`;;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma (proved in s2n_extension_recv_gen_proof.ml).            *)
(* ------------------------------------------------------------------------- *)

let S2N_ERG_NARROW_LIFT_STMT =
 `!f pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc wo wl d b cw' err.
    allocator_model regions align heap_repr live alloc free /\
    wo + wl <= s2n_connection_size /\
    (wo + wl <= 80 \/ 89 <= wo) /\ (wo + wl <= 2808 \/ 3512 <= wo) /\
    s2n_extension_recv_recv_contract_gcc13_O2 f 512 pc tga mmf msf tlsb ea el
     ev conn cc (word_add conn (word wo)) wl (s2n_elp_bytes_gcc13_O2 cc wo wl)
     d b cw' err
    ==> s2n_extension_recv_recv_gcontract_gcc13_O2 f 65536 pc tga mmf msf
         tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live conn cc d
         (\m c' m'. b /\ c' = s2n_elp_put_gcc13_O2 cc wo wl cw' /\ m' = m)
         (\m e m'. ~b /\ e = err /\ m' = m)`;;

let S2N_ERG_NARROW_LIFT = assume_spec S2N_ERG_NARROW_LIFT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection that the callbacks leave: the 9 bytes of the  *)
(* bitmaps of the extensions and the 704 bytes of the table of the parsed    *)
(* extensions of the ClientHello are as they were.                           *)
(* ------------------------------------------------------------------------- *)

let s2n_erg_same_gcc13_O2 = new_definition
 `s2n_erg_same_gcc13_O2 (c:num) (c':num) <=>
    s2n_elp_bytes_gcc13_O2 c' 80 9 = s2n_elp_bytes_gcc13_O2 c 80 9 /\
    s2n_elp_bytes_gcc13_O2 c' 2808 704 = s2n_elp_bytes_gcc13_O2 c 2808 704`;;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_extension_recv with the generalized contract.        *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_extension_type__recv");;
let () = ignore(layout "s2n_connection__extension_requests_received");;
let () = ignore(layout "s2n_connection__extension_responses_received");;

let S2N_EXTENSION_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn stuffer iana resp minv recvf cc av snt rcv rsp d
   (R:num->num->num->bool) (E:num->num->num->bool) bdata bsize rc wc hwm
   fl h blocks cont mka
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl
   (ko:num->K) regions align (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65584 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_recv_recv_gcontract_gcc13_O2 recvf 65536 pc tga mmf msf
      tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live conn cc d
      R E /\
     ~(ext = word 0) /\ ~(recvf = word 0) /\ ~(conn = word 0) /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65584),65584;
       ext,40; conn,s2n_connection_size; stuffer,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65584),65584))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; ext,40; conn,s2n_connection_size;
       stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       ext,40; conn,s2n_connection_size; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40] /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = stuffer /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__recv))) s = recvf /\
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
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = d /\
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
               read (memory :> bytes(ka,kl)) s = mka /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko mka /\
                     (if ~MEM iana s2n_supported_extensions_gcc13_O2 then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_UNRECOGNIZED_EXTENSION /\ m' = mka
                      else if bit 0 resp /\
                              ~ODD(snt DIV 2 EXP
                                   s2n_extension_id_gcc13_O2 iana) then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_UNSUPPORTED_EXTENSION /\ m' = mka
                      else if val av < val minv then
                        read X0 s = word 0 /\
                        read (memory :> bytes(conn,s2n_connection_size)) s =
                        cc /\ m' = mka
                      else
                        (read X0 s = word 0 /\
                         (?c'. R mka c' m' /\ s2n_erg_same_gcc13_O2 cc c' /\
                               read (memory :> bytes
                                      (conn,s2n_connection_size)) s =
                               s2n_elp_put_gcc13_O2 c'
                                (if bit 0 resp
                                 then
                                  s2n_connection__extension_responses_received
                                 else
                                  s2n_connection__extension_requests_received)
                                3
                                (s2n_extension_send_mark_gcc13_O2
                                  (if bit 0 resp then rsp else rcv)
                                  (s2n_extension_id_gcc13_O2 iana))) \/
                         read X0 s = word 0xffffffff /\
                         (?e. read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                              word e /\ E mka e m')))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65584),
                                      65584);
                      memory :> bytes(conn,80);
                      memory :> bytes(word_add conn (word 83),2725);
                      memory :> bytes(word_add conn (word 3512),768);
                      memory :> bytes(word_add stuffer (word 24),13);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTENSION_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
