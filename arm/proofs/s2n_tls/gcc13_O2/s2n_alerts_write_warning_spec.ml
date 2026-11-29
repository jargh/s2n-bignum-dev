(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_alerts_write_warning(conn) in the image sends the pending warning     *)
(* alert (RFC 8446, 6) of the struct s2n_connection at conn, whose           *)
(* description w is the byte reader_warning_out of the connection. If QUIC   *)
(* is enabled for it (s2n_connection_is_quic_enabled: bit 2 of the byte      *)
(* cflags of the connection, or bit 1 of the byte fflags of its              *)
(* configuration cfg if that is not NULL), nothing is written and the result *)
(* is 0. Otherwise the 2 bytes [1; w] (the level warning and w) are put in   *)
(* the frame, a struct s2n_blob for them (data pointer, size 2) is set up in *)
(* the frame with s2n_blob_init, and s2n_record_write(conn, TLS_ALERT,       *)
(* &blob) writes the record into the output stuffer out of the connection    *)
(* (see s2n_record_write_spec.ml for the contract of s2n_record_writev that  *)
(* gives the record: the bytes rcd sv 21 [1; w] for the state sv of the      *)
(* record layer (sa,sl)). The result is 0 if that returns 0 (which needs a   *)
(* largest payload mx of at least 2) and -1 otherwise. The function neither  *)
(* tests nor clears reader_warning_out (s2n_flush clears it).                *)
(*                                                                           *)
(* The statement assumes that conn is not NULL (the code reads the alert     *)
(* without testing it), that the stack does not wrap around the end of the   *)
(* address space, and the assumptions of s2n_record_write_spec.ml. It uses   *)
(* 64 bytes of stack for its frame and 4144 more for s2n_record_write; with  *)
(* QUIC enabled, it changes only its frame.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_alerts_write_warning"; "s2n_connection__config";
   "s2n_connection__reader_warning_out"; "TLS_ALERT";
   "S2N_TLS_ALERT_LEVEL_WARNING"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ALERTS_WRITE_WARNING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cflags cfg fflags w odata osize orc owc sv cv1 cv2 cv3 mx rcd nxt
   sa sl pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4208 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_record_write_writev_contract_gcc13_O2
      (word(pc + s2n_record_writev)) 4096 pc tga mmf msf tlsb ea el ev
      conn cv1 cv2 cv3 mx rcd nxt sa sl /\
     ~(conn = word 0) /\ ~(odata = word 0) /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4208),4208))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
          odata,val osize; sa,sl] /\
     ALLPAIRS nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl]
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     PAIRWISE nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl] /\
     (~(cfg = word 0)
      ==> nonoverlapping (cfg,1) (word_sub stackpointer (word 4208),4208))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_alerts_write_warning) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8 conn) s = cflags /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0) ==> read (memory :> bytes8 cfg) s = fflags) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s = w /\
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
               read (memory :> bytes(word_add conn (word 1912),192)) s =
               cv2 /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if bit 2 cflags \/ ~(cfg = word 0) /\ bit 1 fflags then
                  read X0 s = word 0
                else
                  read X0 s = word 0xffffffff \/
                  read X0 s = word 0 /\ 2 <= mx /\
                  read (memory :> bytes(word_add conn (word 4),1748)) s =
                  cv1 /\
                  val owc +
                  LENGTH(rcd sv (word TLS_ALERT)
                          [word S2N_TLS_ALERT_LEVEL_WARNING; w]) <=
                  val osize /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__write_cursor))) s =
                  word(val owc +
                       LENGTH(rcd sv (word TLS_ALERT)
                               [word S2N_TLS_ALERT_LEVEL_WARNING; w])) /\
                  read (memory :> bytelist(word_add odata (word(val owc)),
                         LENGTH(rcd sv (word TLS_ALERT)
                                 [word S2N_TLS_ALERT_LEVEL_WARNING; w]))) s =
                  rcd sv (word TLS_ALERT)
                   [word S2N_TLS_ALERT_LEVEL_WARNING; w] /\
                  read (memory :> bytes(sa,sl)) s =
                  nxt sv (word TLS_ALERT)
                   [word S2N_TLS_ALERT_LEVEL_WARNING; w]))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if bit 2 cflags \/ ~(cfg = word 0) /\ bit 1 fflags
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word 4208),4208);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                            memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                            memory :> bytes(word_add odata (word(val owc)),
                                            val osize - val owc);
                            memory :> bytes(sa,sl)]))`;;

let S2N_ALERTS_WRITE_WARNING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ALERTS_WRITE_WARNING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
