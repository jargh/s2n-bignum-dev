(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_extensions_send(conn, out) in the image with the key-carrying  *)
(* contracts (jcontract of s2n_hssh_kx_spec.ml) of the send callbacks of     *)
(* the list that it chooses: the statement of                                *)
(* s2n_server_extensions_send_spec.ml                                        *)
(* with the keeping contracts (kcontract) replaced by the jcontracts, with a *)
(* relation J j for the type j, and, in the outcome of the success, the      *)
(* chained relation s2n_elsj_gcc13_O2 of the types that the list sent (see   *)
(* s2n_extension_list_send_jgen_spec.ml) from the kex_params kx and the      *)
(* contents m of AWS-LC's region at the start to those that the function     *)
(* leaves: the block header around the list and the removal of the empty     *)
(* block of extensions write neither of them. The flags byte of the stuffer  *)
(* (at out + 36) is that of the list: fl when no extension is written and    *)
(* word_and fl 251 otherwise. The rest of the statement is that of the       *)
(* keeping statement.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_spec.ml";;

let S2N_SERVER_EXTENSIONS_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out ins sm htype mn hs12 n arr tys iana resp minv sendf shouldf b PS
   l D J cc kx av rcv snt bdata bsize rc wc hwm fl h blocks cont pc
   returnaddress stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl
   (ko:num->K) m regions align (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65744 <= val stackpointer /\ n < 256 /\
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
              s2n_extension_send_send_jcontract_gcc13_O2 (sendf j) 65536 pc
               tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr
               live ins conn
               (s2n_extension_send_put_gcc13_O2 cc
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (PS (SUC j)) (l j) (D j) (J j) /\
              (!x. PS j x ==> PS (SUC j) x) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     PS 0 kx /\ kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(out = word 0) /\ ~(bdata = word 0) /\
     val htype < 256 /\ val mn < 32 /\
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
       word_sub stackpointer (word 65744),65744;
       conn,s2n_connection_size; out,40; bdata,val bsize; arr,8 * n]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65744),65744))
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
               [word_sub stackpointer (word 65744),65744;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                out,40; bdata,val bsize])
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
               ((?d. (!j. j < n /\
                          s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j)
                           (b j) av rcv
                          ==> D j (d j) /\ LENGTH(d j) = l j) /\
                     s2n_elsj_gcc13_O2 J iana resp minv b d av rcv n kx m
                      (read (memory :> bytes(word_add conn
                         (word s2n_connection__kex_params),
                         s2n_connection__kex_params_size)) s)
                      (read (memory :> bytes(ka,kl)) s) /\
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add out (word 24))) s = rc /\
                     read (memory :> bytes32(word_add out (word 28))) s =
                     word_add wc
                      (word(LENGTH(tls_option tls_extensions
                             (s2n_server_extensions_gcc13_O2
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n))))) /\
                     read (memory :> bytes32(word_add out (word 32))) s =
                     word(MAX (val hwm)
                       (val wc + LENGTH(tls_extensions
                             (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                               n)))) /\
                     read (memory :> bytes8(word_add out (word 36))) s =
                     (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n =
                         [] then fl else word_and fl (word 251)) /\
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
                     s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65744),
                                      65744);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 24),13);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_SERVER_EXTENSIONS_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_EXTENSIONS_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
