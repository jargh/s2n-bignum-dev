(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_flush(conn, blocked) in the image sends the pending bytes p of the    *)
(* output stuffer out of the struct s2n_connection at conn (those between    *)
(* its read cursor orc and its write cursor owc, in its buffer odata) to the *)
(* peer, and then a pending warning alert. If conn or blocked is NULL, the   *)
(* error S2N_ERR_NULL is reported and the result is -1. Otherwise the 32-bit *)
(* s2n_blocked_status at blocked becomes 2 (S2N_BLOCKED_ON_WRITE), and:      *)
(*                                                                           *)
(*  - while out has bytes left to read, errno is set to 0 and                *)
(*    s2n_connection_send_stuffer(&out, conn, wc - rc) sends some of them    *)
(*    through the send callback of the connection (see                       *)
(*    s2n_connection_send_stuffer_spec.ml, whose contract of the callback    *)
(*    is a hypothesis here); its result, sign-extended, is checked by        *)
(*    s2n_io_check_write_result, so that a failure gives the result -1 with  *)
(*    s2n_errno S2N_ERR_IO_BLOCKED if errno is EAGAIN and S2N_ERR_IO         *)
(*    otherwise; the bytes sent are added to the 64-bit counter              *)
(*    wire_bytes_out (wbo);                                                  *)
(*  - s2n_stuffer_rewrite(&out) then sets both cursors of out to 0;          *)
(*  - if the byte reader_warning_out (w) is not 0, s2n_alerts_write_warning  *)
(*    writes the warning alert [1; w] as a record into out (nothing for a    *)
(*    connection with QUIC enabled), reader_warning_out becomes 0, and       *)
(*    s2n_flush(conn, blocked) is called again to send the record;           *)
(*  - finally *blocked becomes 0 (S2N_NOT_BLOCKED) and the result is 0.      *)
(*                                                                           *)
(* The records are those of s2n_record_write_spec.ml: for a list of          *)
(* fragments (content type, data), s2n_records_gcc13_O2 below gives the      *)
(* bytes of their records, written from the state sv of the record layer     *)
(* (sa,sl), and s2n_record_state_gcc13_O2 the state after them. The alert    *)
(* is the list of fragments s2n_flush_alerts_gcc13_O2 q w, empty if w is 0   *)
(* or QUIC is enabled (q: bit 2 of the 32-bit word of flags cfl of the       *)
(* connection, or bit 1 of the byte fflags of its configuration cfg if that  *)
(* is not NULL). On success the output of the callback (outp of its state,   *)
(* as in s2n_connection_send_stuffer_spec.ml) has p and then the record of   *)
(* the alert appended. On failure *blocked is 2 and some prefix of those     *)
(* bytes has been sent; s2n_errno is then set from errno as above, unless    *)
(* the failure is that of the writing of the alert (after p is sent), whose  *)
(* error code is not given (s2n_record_writev fails, or the alert does not   *)
(* fit in a record of mx bytes).                                             *)
(*                                                                           *)
(* The statement assumes that the regions (the stack, the TLS block, the     *)
(* connection, the buffer of out, the crypto parameters of the record layer  *)
(* and AWS-LC's region, the region of the callback, errno and *blocked) are  *)
(* separate, that out is a valid stuffer whose buffer is allocated and has   *)
(* room for the alert (24 bytes) if one is pending, and that the stack does  *)
(* not wrap around the end of the address space. For the record of the alert *)
(* it takes what s2n_record_write_spec.ml does: TLS 1.3 with kernel TLS off  *)
(* (bit 17 of cfl clear), the contract                                       *)
(* s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_writev for the   *)
(* content type TLS_ALERT, and an AEAD context in AWS-LC's state mst for an  *)
(* AEAD cipher. The record layer sv is the sequence number at sa, as there.  *)
(* It uses 64 bytes of stack for its frame and 4208 more for its callees     *)
(* (s2n_alerts_write_warning).                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_check_write_result_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_rewrite_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alerts_write_warning_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_flush"; "s2n_flush_loop1"; "s2n_flush_join2";
   "s2n_connection__config"; "s2n_connection__send";
   "s2n_connection__send_io_context"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor"; "s2n_connection__client";
   "s2n_connection__reader_warning_out"; "s2n_connection__wire_bytes_out";
   "TLS_ALERT"; "S2N_TLS_ALERT_LEVEL_WARNING"; "S2N_ERR_NULL";
   "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO"];;

(* ------------------------------------------------------------------------- *)
(* The bytes of the records of a list of fragments (t,d), from the state sv  *)
(* of the record layer, and the state after them; the fragments of a pending *)
(* warning alert w for q (QUIC enabled).                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_records_gcc13_O2 = define
 `(s2n_records_gcc13_O2 (rcd:num->byte->byte list->byte list)
    (nxt:num->byte->byte list->num) sv [] = []) /\
  (s2n_records_gcc13_O2 rcd nxt sv (CONS (t,d) fs) =
   APPEND (rcd sv t d) (s2n_records_gcc13_O2 rcd nxt (nxt sv t d) fs))`;;

let s2n_record_state_gcc13_O2 = define
 `(s2n_record_state_gcc13_O2 (nxt:num->byte->byte list->num) sv [] = sv) /\
  (s2n_record_state_gcc13_O2 nxt sv (CONS (t,d) fs) =
   s2n_record_state_gcc13_O2 nxt (nxt sv t d) fs)`;;

let s2n_flush_alerts_gcc13_O2 = new_definition
 `s2n_flush_alerts_gcc13_O2 (q:bool) (w:byte) =
    if q \/ w = word 0 then []
    else [word TLS_ALERT:byte,[word S2N_TLS_ALERT_LEVEL_WARNING:byte; w]]`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl cfg fflags w odata osize orc owc p wbo sendf ctx
   cv1 mx rcd nxt sa sl sv st ovr mfl htype mode spv ip cp spp cpar cs ra c
   flg cty fiv riv tag ivp ivb keyp actx encf a k mst ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer tga errf eloc mmf slf tlsb ea el ev io iol
   outp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4272 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn (word TLS_ALERT) cfg ovr mfl htype mode
      spv ip cp spp cpar cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k
      cv1 mx rcd nxt sa sl /\
     ALL (nonoverlapping (word_sub stackpointer (word 4272),4272))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0) /\ ~(blocked = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          (~(w = word 0)
           ==> ~(odata = word 0) /\ 24 <= val osize /\
               val odata + 5 < 2 EXP 64) /\
          ~bit 17 cfl /\
          (~(c = word(pc + data_s2n_null_cipher))
           ==> aeadv mst actx = SOME(a,k)) /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word 4272),4272; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize;
            cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size] /\
          ALLPAIRS nonoverlapping
           [word_sub stackpointer (word 4272),4272; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize;
            cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl]
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el] /\
          ALLPAIRS nonoverlapping
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size]
           [word 0,1; word pc,libs2n_size; ea,el] /\
          (~(cfg = word 0)
           ==> ALL (nonoverlapping (cfg,s2n_config_size))
                [word_sub stackpointer (word 4272),4272; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; odata,val osize;
                 cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
                 ka,kl; cs,s2n_cipher_suite_size;
                 ra,s2n_record_algorithm_size; c,s2n_cipher_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_flush) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s = w /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = ctx /\
               read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
               read (memory :> bytes16(word_add conn
                 (word s2n_connection__max_outgoing_fragment_length))) s =
               mfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytelist(word_add odata (word(val orc)),
                                        val owc - val orc)) s = p /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_out))) s = wbo /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64 cpar) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__stream__encrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes32 c) s = cty /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__encrypt))) s = encf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes64(word_add keyp
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = mst)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ blocked = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (read X0 s = word 0 /\
                   read (memory :> bytes32 blocked) s = word 0 /\
                   outp(read (memory :> bytes(io,iol)) s) =
                   APPEND (outp st)
                    (APPEND p
                      (s2n_records_gcc13_O2 rcd nxt sv
                        (s2n_flush_alerts_gcc13_O2
                          (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                          w))) /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s =
                   word 0 /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__wire_bytes_out))) s =
                   word_add wbo
                    (word(LENGTH p +
                          LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                                  (s2n_flush_alerts_gcc13_O2
                                    (bit 2 cfl \/
                                     ~(cfg = word 0) /\ bit 1 fflags)
                                    w)))) /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__reader_warning_out))) s =
                   word 0 /\
                   read (memory :> bytes32 conn) s = cfl /\
                   read (memory :> bytes(word_add conn (word 4),1748)) s =
                   cv1 /\
                   read (memory :> bytes(sa,sl)) s =
                   s2n_record_state_gcc13_O2 nxt sv
                    (s2n_flush_alerts_gcc13_O2
                      (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags) w) /\
                   (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         aead_frame aeadv blkv cipv ko mst {actx} {} {} m' /\
                         (~(c = word(pc + data_s2n_null_cipher))
                          ==> aeadv m' actx = SOME(a,k)))) \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32 blocked) s = word 2 /\
                   ?m. m <= LENGTH p +
                            LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                                    (s2n_flush_alerts_gcc13_O2
                                      (bit 2 cfl \/
                                       ~(cfg = word 0) /\ bit 1 fflags)
                                      w)) /\
                       outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st)
                        (SUB_LIST(0,m)
                          (APPEND p
                            (s2n_records_gcc13_O2 rcd nxt sv
                              (s2n_flush_alerts_gcc13_O2
                                (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                                w)))) /\
                       (read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        (if read (memory :> bytes32 eloc) s = word 11
                         then word S2N_ERR_IO_BLOCKED else word S2N_ERR_IO) \/
                        m = LENGTH p /\
                        ~(s2n_flush_alerts_gcc13_O2
                           (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags) w =
                          [])))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ blocked = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4272),
                                            4272);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4272),
                                            4272);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),12);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__reader_warning_out),1);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(sa,sl);
                            memory :> bytes(ka,kl)]))`;;

let S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
