(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_encrypted_extensions_send(conn) in the image writes the body of the   *)
(* EncryptedExtensions message (RFC 8446, 4.3.1) of the struct               *)
(* s2n_connection at conn to its stuffer handshake.io (at                    *)
(* s2n_connection__handshake__io). For a NULL conn the error S2N_ERR_NULL is *)
(* reported and the result is -1. If the actual protocol version av of the   *)
(* connection (the byte at s2n_connection__actual_protocol_version) is at    *)
(* most TLS 1.2 (33), the message does not exist and the error               *)
(* S2N_ERR_BAD_MESSAGE is reported (result -1). Otherwise it calls           *)
(* s2n_extension_list_send(S2N_EXTENSION_LIST_ENCRYPTED_EXTENSIONS, conn,    *)
(* &conn->handshake.io) and returns 0 if that succeeds and -1 otherwise.     *)
(*                                                                           *)
(* The statement has the theorem of s2n_extension_list_send of               *)
(* s2n_extension_list_send_gen_spec.ml for that call (with ins true: the     *)
(* bytes of the connection are s2n_esg_conn_gcc13_O2 T cc kx wc hwm fl, the  *)
(* base cc with the kex_params kx and the fields of handshake.io), so its    *)
(* hypotheses are those of that theorem: the entry 4 of the table of the     *)
(* lists gives the array arr of the n types, the type j at tys j with its    *)
(* fields and callbacks, whose behaviour is given by the generalized         *)
(* contracts of s2n_extension_send_gen_spec.ml (data of D j of length l j,   *)
(* failures allowed, the kex_params from PS j to PS (SUC j), the allocator   *)
(* and AWS-LC's region (ka,kl) as parameters). In this build the array is    *)
(* that of the five types server_name, max_fragment_length,                  *)
(* application_layer_protocol_negotiation, quic_transport_parameters and     *)
(* early_data; the lemma S2N_EES_GCALLBACKS_GCC13_O2 at the end gives their  *)
(* generalized contracts from the theorems of the callbacks.                 *)
(*                                                                           *)
(* So, with the fields of handshake.io as in s2n_stuffer_write_bytes_spec.ml *)
(* (bdata, bsize, rc, wc, hwm, fl): for TLS 1.3 the result is -1 (a          *)
(* callback failed), or 0, and then for some data d of the types sent the    *)
(* bytes at the write cursor are tls_extensions es (the extensions with      *)
(* their length in 2 bytes, the body of tls_encrypted_extensions es of       *)
(* common/tls13.ml) for the extensions es that the list writes               *)
(* (s2n_els_exts_gcc13_O2), the write cursor advances over them, the high    *)
(* water mark becomes the larger of itself and the end of the bytes written, *)
(* the bitmap of the requests sent has the bits of the requests sent         *)
(* (s2n_els_snt_gcc13_O2), and the kex_params satisfy PS n. In every case    *)
(* the allocator's live blocks keep their contents and some state of it      *)
(* represents the memory. The statement assumes, as that of the list does,   *)
(* the invariants of a valid stuffer, that all the extensions of the list    *)
(* fit (s2n_elsg_room_gcc13_O2 of the lengths l, below 2 EXP 16), and that   *)
(* the memory read is separate from the memory written. It uses 16 bytes of  *)
(* stack for its frame and 65696 more for its callee.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_name_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_name_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_max_fragment_length_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_max_fragment_length_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_alpn_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_early_data_indication_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_early_data_indication_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_encrypted_extensions_send"; "s2n_extension_list_send";
   "S2N_EXTENSION_LIST_ENCRYPTED_EXTENSIONS";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__growable";
   "S2N_ERR_NULL"; "S2N_ERR_BAD_MESSAGE"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["data_extension_lists"; "s2n_extension_type_list_size";
   "s2n_extension_type_list__extension_types";
   "s2n_extension_type_list__count";
   "s2n_connection__extension_requests_received";
   "s2n_connection__kex_params"; "s2n_connection__kex_params_size"];;

let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn n arr tys iana resp minv sendf shouldf b PS l D cc kx av rcv snt
   bdata bsize rc wc hwm fl h blocks cont pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65712 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!j. j < n
          ==> s2n_extension_send_should_send_gcontract_gcc13_O2 (shouldf j)
               pc tga mmf msf tlsb ea el ev xa xl xv T conn
               (s2n_extension_send_put_gcc13_O2 cc
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (b j) /\
              s2n_extension_send_send_gcontract_gcc13_O2 (sendf j) 65536 pc
               tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions heap_repr
               live T conn
               (s2n_extension_send_put_gcc13_O2 cc
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (PS (SUC j)) (l j) (D j) /\
              (!x. PS j x ==> PS (SUC j) x) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     PS 0 kx /\ kx < 2 EXP (8 * s2n_connection__kex_params_size) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65712),65712]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65712),65712))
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
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 65712),65712;
            tlsb,libs2n_tls_size; ea,el] /\
          (33 < val av
           ==> ~(bdata = word 0) /\
               val rc <= val wc /\ val wc <= val hwm /\
               val hwm <= val bsize /\
               val wc + 2 + s2n_elsg_room_gcc13_O2 l n <= val bsize /\
               s2n_elsg_room_gcc13_O2 l n < 2 EXP 16 /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALLPAIRS nonoverlapping
                [conn,s2n_connection_size; bdata,val bsize; arr,8 * n]
                regions /\
               ALL (nonoverlapping (conn,s2n_connection_size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word 65712),65712;
                 tlsb,libs2n_tls_size; ea,el; xa,xl; ka,kl; arr,8 * n] /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word 65712),65712;
                 tlsb,libs2n_tls_size; ea,el; xa,xl; ka,kl;
                 conn,s2n_connection_size; arr,8 * n] /\
               ALL (nonoverlapping (arr,8 * n))
                [word_sub stackpointer (word 65712),65712;
                 tlsb,libs2n_tls_size; ka,kl] /\
               (!j. j < n
                    ==> ALL (nonoverlapping (tys j,40)) regions /\
                        ALL (nonoverlapping (tys j,40))
                         [word_sub stackpointer (word 65712),65712;
                          tlsb,libs2n_tls_size; ka,kl;
                          conn,s2n_connection_size; bdata,val bsize])))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_encrypted_extensions_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_esg_conn_gcc13_O2 T cc kx wc hwm fl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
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
               read (memory :> bytes64
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_ENCRYPTED_EXTENSIONS +
                            s2n_extension_type_list__extension_types))) s =
               arr /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            S2N_EXTENSION_LIST_ENCRYPTED_EXTENSIONS +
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
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val av <= 33 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else
                  (?d. (!j. j < n /\
                            s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j)
                             (b j) av rcv
                            ==> D j (d j) /\ LENGTH(d j) = l j) /\
                       read X0 s = word 0 /\
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                            s =
                       word_add wc
                        (word(LENGTH(tls_extensions
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n)))) /\
                       read (memory :> bytes32(word_add conn (word
                              s2n_connection__handshake__io__high_water_mark)))
                            s =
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
                       s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n /\
                       (?kx'. read (memory :> bytes(word_add conn
                                (word s2n_connection__kex_params),
                                s2n_connection__kex_params_size)) s = kx' /\
                              PS n kx')) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65712),
                                      65712);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake__io__write_cursor),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(word_add conn
                        (word s2n_connection__kex_params),
                        s2n_connection__kex_params_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The callbacks of the five extension types of the list (the array          *)
(* data_encrypted_extensions: server_name, max_fragment_length, ALPN,        *)
(* quic_transport_parameters and early_data, the objects                     *)
(* data_s2n_server_server_name_extension and the others, whose send and      *)
(* should_send slots the loader sets to these functions), the results of     *)
(* their should_send callbacks and the data of their send callbacks for the  *)
(* bytes cc of the connection (the flags fflags of the configuration and     *)
(* the transport parameters qv as in the specs of the QUIC callbacks).       *)
(* ------------------------------------------------------------------------- *)

let s2n_ees_should_send_gcc13_O2 = new_definition
 `s2n_ees_should_send_gcc13_O2 (pc:num) (j:num):int64 =
    word(pc + EL j [s2n_server_name_should_send;
                    s2n_max_fragment_length_should_send;
                    s2n_server_alpn_should_send;
                    s2n_quic_transport_params_should_send;
                    s2n_server_early_data_indication_should_send])`;;

let s2n_ees_send_gcc13_O2 = new_definition
 `s2n_ees_send_gcc13_O2 (pc:num) (j:num):int64 =
    word(pc + EL j [s2n_server_name_send; s2n_max_fragment_length_send;
                    s2n_alpn_send; s2n_quic_transport_params_send;
                    s2n_server_early_data_indication_send])`;;

let s2n_ees_b_gcc13_O2 = new_definition
 `s2n_ees_b_gcc13_O2 (cc:num) (fflags:byte) (j:num) <=>
    EL j
     [bit 5 (word(cc DIV 2 EXP (8 * s2n_connection__server_name_used)):
             byte) /\
      (bit 1 (word(cc DIV 2 EXP
               (8 * s2n_connection__handshake__handshake_type)):int32) \/
       ~bit 0 (word(cc DIV 2 EXP
                (8 * s2n_connection__handshake__handshake_type)):int32));
      ~(word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code)):byte =
        word 0);
      ~(word(cc DIV 2 EXP (8 * s2n_connection__application_protocol)):byte =
        word 0);
      bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):byte) \/
      ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 = word 0) /\
      bit 1 fflags;
      word(cc DIV 2 EXP (8 * s2n_connection__early_data_state)):int32 =
      word 3]`;;

let s2n_ees_d_gcc13_O2 = new_definition
 `s2n_ees_d_gcc13_O2 (cc:num) (qv:byte list) (j:num) =
    EL j
     [[];
      s2n_mfls_tls_max_fragment_length
       (word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code)));
      s2n_alpns_tls_protocol_name_list [s2n_alpns_protocol_gcc13_O2 cc];
      qv;
      []]`;;

(* ------------------------------------------------------------------------- *)
(* A lemma: the contracts of s2n_extension_send_spec.ml for the callbacks of *)
(* the five types, as the hypothesis of s2n_extension_list_send_spec.ml has  *)
(* them for a list (with the error S2N_ERR_STUFFER_IS_FULL of a send that    *)
(* does not fit), from the theorems of the callbacks and the assumptions     *)
(* that those of ALPN and QUIC make (strlen, the slot of the GOT, the        *)
(* configuration and the transport parameters in the environment, a NUL in   *)
(* the buffer of the protocol).                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_CALLBACKS_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc slf fflags qv.
     s2n_alpns_strlen_contract slf ea el ev /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_strlen))) s = slf) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
          MOD 256 = 0) /\
     (~bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):byte) /\
      ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 = word 0)
      ==> !s. read (memory :> bytes(ea,el)) s = ev
              ==> read (memory :> bytes8
                     (word(cc DIV 2 EXP (8 * s2n_connection__config)))) s =
                  fflags) /\
     LENGTH qv = val(s2n_qtps_size_gcc13_O2 cc) /\
     (~(val(s2n_qtps_size_gcc13_O2 cc) = 0)
      ==> ~(s2n_qtps_data_gcc13_O2 cc = word 0) /\
          contained
           (s2n_qtps_data_gcc13_O2 cc,val(s2n_qtps_size_gcc13_O2 cc))
           (ea,el) /\
          (!s. read (memory :> bytes(ea,el)) s = ev
               ==> read (memory :> bytelist(s2n_qtps_data_gcc13_O2 cc,
                                            val(s2n_qtps_size_gcc13_O2 cc)))
                        s = qv))
     ==> !j. j < 5
             ==> s2n_extension_send_should_send_contract_gcc13_O2
                  (s2n_ees_should_send_gcc13_O2 pc j) 256 pc
                  tga mmf msf tlsb ea el ev conn cc
                  (s2n_ees_b_gcc13_O2 cc fflags j) /\
                 s2n_extension_send_send_contract_gcc13_O2
                  (s2n_ees_send_gcc13_O2 pc j) 256 pc
                  tga mmf msf tlsb ea el ev conn cc
                  (s2n_ees_d_gcc13_O2 cc qv j) /\
                 s2n_extension_send_send_error_contract_gcc13_O2
                  (s2n_ees_send_gcc13_O2 pc j) 256 pc
                  tga mmf msf tlsb ea el ev conn cc
                  (s2n_ees_d_gcc13_O2 cc qv j) S2N_ERR_STUFFER_IS_FULL`;;

let S2N_EES_CALLBACKS_GCC13_O2 =
  assume_spec S2N_EES_CALLBACKS_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* A lemma: the generalized contracts of s2n_extension_send_gen_spec.ml for  *)
(* the callbacks of the five types, as the hypothesis of the statement has   *)
(* them for this list (handshake.io, ins true), with no constraint on the    *)
(* kex_params (PS j = \x. T), the results s2n_ees_b_gcc13_O2 and the data    *)
(* s2n_ees_d_gcc13_O2 of the bytes cc of the connection (none of the fields  *)
(* that the callbacks read is in the bitmap of the requests sent v, the      *)
(* kex_params or the fields of handshake.io), from the extended contracts of *)
(* the callbacks and the assumptions that those of ALPN and QUIC make.       *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_GCALLBACKS_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free conn cc slf fflags qv v.
     allocator_model regions align heap_repr live alloc free /\
     s2n_alpns_strlen_contract slf ea el ev /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_strlen))) s = slf) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
          MOD 256 = 0) /\
     (~bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):byte) /\
      ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 = word 0)
      ==> !s. read (memory :> bytes(ea,el)) s = ev
              ==> read (memory :> bytes8
                     (word(cc DIV 2 EXP (8 * s2n_connection__config)))) s =
                  fflags) /\
     LENGTH qv = val(s2n_qtps_size_gcc13_O2 cc) /\
     (~(val(s2n_qtps_size_gcc13_O2 cc) = 0)
      ==> ~(s2n_qtps_data_gcc13_O2 cc = word 0) /\
          contained
           (s2n_qtps_data_gcc13_O2 cc,val(s2n_qtps_size_gcc13_O2 cc))
           (ea,el) /\
          (!s. read (memory :> bytes(ea,el)) s = ev
               ==> read (memory :> bytelist(s2n_qtps_data_gcc13_O2 cc,
                                            val(s2n_qtps_size_gcc13_O2 cc)))
                        s = qv))
     ==> !j. j < 5
             ==> s2n_extension_send_should_send_gcontract_gcc13_O2
                  (s2n_ees_should_send_gcc13_O2 pc j) pc
                  tga mmf msf tlsb ea el ev xa xl xv T conn
                  (s2n_extension_send_put_gcc13_O2 cc
                    s2n_connection__extension_requests_sent 3 v)
                  (\x. T) (s2n_ees_b_gcc13_O2 cc fflags j) /\
                 s2n_extension_send_send_gcontract_gcc13_O2
                  (s2n_ees_send_gcc13_O2 pc j) 65536 pc
                  tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions
                  heap_repr live T conn
                  (s2n_extension_send_put_gcc13_O2 cc
                    s2n_connection__extension_requests_sent 3 v)
                  (\x. T) (\x. T) (LENGTH(s2n_ees_d_gcc13_O2 cc qv j))
                  (\d. d = s2n_ees_d_gcc13_O2 cc qv j)`;;

let S2N_EES_GCALLBACKS_GCC13_O2 =
  assume_spec S2N_EES_GCALLBACKS_GCC13_O2_STMT;;
