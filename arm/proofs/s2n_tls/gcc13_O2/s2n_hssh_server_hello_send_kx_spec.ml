(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE KEY-CARRYING STATEMENT of s2n_server_hello_send(conn): the theorem of *)
(* s2n_server_hello_send_spec.ml with what the lift of the handler to its    *)
(* contract of the top-level statement needs of AWS-LC's region and of the   *)
(* kex_params. STATUS: AN ASSUMED SPEC, TO BE PROVED (the key-carrying       *)
(* chain: KEYCHAIN.md of the lift says what each function of the chain must  *)
(* forward). The committed theorem implies everything below that does not    *)
(* mention J, kko, rko or m (no change of the statement but those).          *)
(*                                                                           *)
(* The differences from s2n_server_hello_send_spec.ml:                       *)
(*                                                                           *)
(*  - the decoder of AWS-LC's region that the random generator keeps is rko  *)
(*    (it was ko), and the key agreement functions of the callbacks keep     *)
(*    the decoder kko of the objects of the other groups (crypto_kex_        *)
(*    contracts.ml): the callbacks' hypotheses are the key-carrying          *)
(*    contracts of s2n_hssh_kx_spec.ml (jcontract) for the decoder kko, with *)
(*    a relation J j of the data and the states for the type j of the list;  *)
(*  - the precondition has the contents m of AWS-LC's region (ka,kl);        *)
(*  - the postcondition (the outcome of the success) has, besides the        *)
(*    witnesses rnd and d, the contents m1 of the region after the random    *)
(*    generator (which keeps rko: rko m1 = rko m), and, at the end, the      *)
(*    decoder kko of the region unchanged since (kko m' = kko m1) and the    *)
(*    chained relations J of the types that the list sent (s2n_elsj_gcc13_O2 *)
(*    of s2n_hssh_kx_spec.ml) from the kex_params and the region m1 before   *)
(*    the extensions to those at the end, whose data are d.                  *)
(*                                                                           *)
(* In words: for the list of the TLS 1.3 ServerHello (the callbacks lemma    *)
(* of s2n_hssh_server_hello_send_kx_callbacks_spec.ml), the server's key     *)
(* object of the kex_params is a new key pair (g,k) of AWS-LC whose public   *)
(* value is the one in the key_share extension that was written, the         *)
(* client's key and every other kex object of the region are as before, the  *)
(* other decoders of the region (digests and AEAD contexts, by the ties of   *)
(* the environment; signing keys, by s2n_hssh_pkv_tie) are as before, and    *)
(* the kex_params differ from before only in the pointer of the server's     *)
(* key.                                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_spec.ml";;

let S2N_SERVER_HELLO_SEND_KX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure cs sv av sidlen sid c bdata bsize rc wc hwm fl cc
   sm htype mn hs12 n arr tys iana resp minv sendf shouldf b PS l D J rcv snt
   h blocks cont pc returnaddress stackpointer tga mmf msf rpf sk
   (rko:num->R) (kko:num->M) tlsb ea el ev xa xl xv dv ka kl m regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65888 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     rand_public_bytes_contract rpf ea el ev sk ka kl rko /\
     sk + 16 <= 65744 /\
     (!j r. j < n /\ LENGTH r = 32
            ==> s2n_extension_send_should_send_gcontract_gcc13_O2 (shouldf j)
                 pc tga mmf msf tlsb ea el ev xa xl xv T conn
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r)
                   s2n_connection__extension_requests_sent 3
                   (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
                 (PS j) (b j) /\
                s2n_extension_send_send_jcontract_gcc13_O2 (sendf j) 65536 pc
                 tga mmf msf tlsb ea el ev xa xl xv dv ka kl kko regions
                 heap_repr live T conn
                 (s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r)
                   s2n_connection__extension_requests_sent 3
                   (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
                 (PS j) (PS (SUC j)) (l j) (D j) (J j)) /\
     (!j. j < n
          ==> (!x. PS j x ==> PS (SUC j) x) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     PS 0 (s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__kex_params
            s2n_connection__kex_params_size) /\
     cc < 2 EXP (8 * s2n_connection_size) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65888),65888]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65888),65888))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          val htype < 256 /\ val mn < 32 /\
          ALLPAIRS nonoverlapping [conn,s2n_connection_size; arr,8 * n]
           regions /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 65888),65888; tlsb,libs2n_tls_size;
            ea,el; xa,xl; ka,kl; arr,8 * n] /\
          ALL (nonoverlapping (arr,8 * n))
           [word_sub stackpointer (word 65888),65888; tlsb,libs2n_tls_size;
            ka,kl] /\
          (!j. j < n
               ==> ALL (nonoverlapping (tys j,40)) regions /\
                   ALL (nonoverlapping (tys j,40))
                    [word_sub stackpointer (word 65888),65888;
                     tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(secure = word 0)
           ==> val cs + s2n_cipher_suite_size <= 2 EXP 64 /\
               ALL (nonoverlapping (secure,8))
                [word_sub stackpointer (word 65888),65888;
                 tlsb,libs2n_tls_size; conn,s2n_connection_size;
                 bdata,val bsize; ka,kl] /\
               ALL (nonoverlapping
                     (word_add cs (word s2n_cipher_suite__iana_value),2))
                [word_sub stackpointer (word 65888),65888;
                 tlsb,libs2n_tls_size; conn,s2n_connection_size;
                 bdata,val bsize; ka,kl] /\
               ~(bdata = word 0) /\
               val rc <= val wc /\ val wc <= val hwm /\
               val hwm <= val bsize /\
               val wc + 38 + val sidlen + 2 + s2n_elsg_room_gcc13_O2 l n <=
               val bsize /\
               s2n_elsg_room_gcc13_O2 l n < 2 EXP 16 /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping (bdata,val bsize)) regions /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word 65888),65888;
                 tlsb,libs2n_tls_size; ea,el; xa,xl; ka,kl;
                 conn,s2n_connection_size; arr,8 * n] /\
               (!j. j < n
                    ==> nonoverlapping (tys j,40) (bdata,val bsize))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_hello_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64
                      (word_add conn (word s2n_connection__secure))) s =
               secure /\
               read (memory :> bytes64 secure) s = cs /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               sv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes8
                      (word_add conn (word s2n_connection__session_id_len)))
                    s = sidlen /\
               read (memory :> bytelist
                      (word_add conn (word s2n_connection__session_id),
                       val sidlen)) s = sid /\
               read (memory :> bytelist
                      (word_add cs (word s2n_cipher_suite__iana_value),2)) s =
               tls_u16 c /\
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
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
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
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (?rnd d m1.
                     LENGTH rnd = 32 /\
                     rko m1 = rko m /\
                     kko (read (memory :> bytes(ka,kl)) s) = kko m1 /\
                     s2n_elsj_gcc13_O2 J iana resp minv b d av rcv n
                      (s2n_extension_send_bytes_gcc13_O2 cc
                        s2n_connection__kex_params
                        s2n_connection__kex_params_size)
                      m1
                      (read (memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size)) s)
                      (read (memory :> bytes(ka,kl)) s) /\
                     (!j. j < n /\
                          s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j)
                           (b j) av rcv
                          ==> D j (d j) /\ LENGTH(d j) = l j) /\
                     read X0 s = word 0 /\
                     read (memory :> bytelist(word_add conn (word
                            s2n_connection__handshake_params__server_random),
                            32)) s =
                     s2n_server_hello_random_gcc13_O2 sv av rnd /\
                     read (memory :> bytes8(word_add conn (word
                       s2n_connection__actual_protocol_version_established)))
                          s = word 1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__handshake__io__read_cursor)))
                          s = rc /\
                     read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__io__write_cursor)))
                          s =
                     word(val wc +
                          LENGTH(tls_server_hello
                           (ServerHello
                             (word(256 * (MIN (val av) 33 DIV 10) +
                                   MIN (val av) 33 MOD 10))
                             (s2n_server_hello_random_gcc13_O2 sv av rnd) sid c
                             (word 0)
                             (s2n_server_extensions_gcc13_O2
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n))))) /\
                     read (memory :> bytes32(word_add conn (word
                            s2n_connection__handshake__io__high_water_mark)))
                          s =
                     word(MAX (val hwm)
                           (val wc + 38 + val sidlen +
                            LENGTH(tls_extensions
                             (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                               n)))) /\
                     read (memory :> bytes8(word_add conn (word
                            s2n_connection__handshake__io__growable))) s =
                     (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n = []
                      then fl else word_and fl (word 251)) /\
                     read (memory :> bytelist(word_add bdata (word(val wc)),
                       LENGTH(tls_server_hello
                        (ServerHello
                          (word(256 * (MIN (val av) 33 DIV 10) +
                                MIN (val av) 33 MOD 10))
                          (s2n_server_hello_random_gcc13_O2 sv av rnd) sid c
                          (word 0)
                          (s2n_server_extensions_gcc13_O2
                            (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                              n)))))) s =
                     tls_server_hello
                      (ServerHello
                        (word(256 * (MIN (val av) 33 DIV 10) +
                              MIN (val av) 33 MOD 10))
                        (s2n_server_hello_random_gcc13_O2 sv av rnd) sid c
                        (word 0)
                        (s2n_server_extensions_gcc13_O2
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                            n))) /\
                     read (memory :> bytes(word_add conn
                            (word s2n_connection__extension_requests_sent),3))
                          s =
                     s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n /\
                     (?kx'. read (memory :> bytes(word_add conn
                              (word s2n_connection__kex_params),
                              s2n_connection__kex_params_size)) s = kx' /\
                            PS n kx')) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65888),
                                      65888);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake_params__server_random),32);
                      memory :> bytes(word_add conn (word
                        s2n_connection__actual_protocol_version_established),
                        1);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake__io__read_cursor),13);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_SERVER_HELLO_SEND_KX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_HELLO_SEND_KX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
