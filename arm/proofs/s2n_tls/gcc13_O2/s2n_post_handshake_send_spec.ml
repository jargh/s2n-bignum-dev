(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_post_handshake_send(conn, blocked) in the image sends what is pending *)
(* after the handshake of the struct s2n_connection at conn (TLS 1.3 only):  *)
(*                                                                           *)
(*  - If conn is NULL the error S2N_ERR_NULL is reported and the result is   *)
(*    -1.                                                                    *)
(*  - If the protocol version of the connection (the byte actual_protocol_   *)
(*    version, at s2n_connection__actual_protocol_version) is at most 33     *)
(*    (TLS 1.2, as unsigned) the result is 0 and nothing else is done.       *)
(*  - Otherwise four functions are called in turn, and the first failure     *)
(*    gives the result -1: s2n_post_handshake_write_records(conn, blocked)   *)
(*    (its result must be 0: it flushes the output if the stuffer            *)
(*    handshake.io of the connection has data, sends the message that it     *)
(*    holds and wipes it), s2n_key_update_send(conn, blocked) (its result    *)
(*    must not be negative), s2n_tls13_server_nst_send(conn, blocked) (its   *)
(*    result must be 0) and s2n_stuffer_resize(&handshake.io, 0), which      *)
(*    releases the memory of handshake.io: the result is 0 or -1 as that     *)
(*    function's result is non-negative or negative.                         *)
(*                                                                           *)
(* None of the four callees is a hypothesis of a known behaviour: each is a  *)
(* contract of a fixed form (s2n_psend_step_contract_gcc13_O2 below), for a  *)
(* predicate vw on the record view of the connection (the numbers cv1a,      *)
(* cv1b, cv2a, cv2b and cv3 of the bytes of its pieces, as in s2n_sendv_     *)
(* with_offset_impl_spec.ml: from 4 to 112, from 120 to 1752, from 1912 to  *)
(* 2080, from 2088 to 2104 and from 2112 to 4280, with the 64-bit counters   *)
(* lwe, at 112, and act, at 2080) and the regions ws that they may change:   *)
(* called with a record view for which vw holds and a valid output stuffer   *)
(* (its read cursor orc at most its write cursor owc, at most its size       *)
(* osize), a callee either returns a negative result or leaves the           *)
(* connection with a record view for which vw holds and a valid output       *)
(* stuffer (its size is kept), having changed only the regions ws, the       *)
(* thread-local block and the stack window of m bytes below its caller. The  *)
(* statement is the contract of s2n_sendv_with_offset_impl_spec.ml for this  *)
(* function with the four contracts as hypotheses (for TLS 1.3): for a       *)
(* version above 33 the result is negative, or the view satisfies vw again;  *)
(* for a version up to 33 it is 0 and only the stack changes. The frame has  *)
(* the thread-local block and the regions ws when an error is reported or a  *)
(* callee is called. The statement assumes that the regions ws are apart     *)
(* from the stack window (the frame of 32 bytes of the function and the      *)
(* window below it), the image, its writable data and the environment (ea,   *)
(* el); the stack window, the thread-local block, the connection and blocked *)
(* are separate. The function uses 32 bytes of stack for its frame.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_post_handshake_send"; "s2n_post_handshake_write_records";
   "s2n_key_update_send"; "s2n_tls13_server_nst_send"; "s2n_stuffer_resize";
   "s2n_connection_size"; "s2n_connection__actual_protocol_version";
   "s2n_connection__last_write_elapsed";
   "s2n_connection__active_application_bytes_consumed";
   "s2n_connection__out__blob__size"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor"; "s2n_connection__handshake__io";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The contract of a function called by s2n_post_handshake_send at f, with   *)
(* the arguments a0 and a1 in x0 and x1, for the connection conn, using at   *)
(* most n bytes of stack below the stack pointer, with the regions nl that   *)
(* the window avoids besides the image, its data, the environment, the       *)
(* thread-local block and the connection, the predicate vw on the record     *)
(* view and the regions ws that it may change (see above).                   *)
(* ------------------------------------------------------------------------- *)

let s2n_psend_step_contract_gcc13_O2 = new_definition
 `s2n_psend_step_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (conn:int64) (a0:int64) (a1:int64)
    (nl:(int64#num)list) (vw:num->num->num->num->num->bool)
    (ws:(int64#num)list) <=>
  !cv1a lwe cv1b cv2a act cv2b cv3 osize orc owc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     vw cv1a cv1b cv2a cv2b cv3 /\
     val orc <= val owc /\ val owc <= val osize /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         (APPEND [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                  ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size] nl)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = a0 /\ read X1 s = a1 /\
               read (memory :> bytes(word_add conn (word 4),108)) s = cv1a /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__last_write_elapsed))) s = lwe /\
               read (memory :> bytes(word_add conn (word 120),1632)) s =
               cv1b /\
               read (memory :> bytes(word_add conn (word 1912),168)) s =
               cv2a /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__active_application_bytes_consumed))
                    ) s = act /\
               read (memory :> bytes(word_add conn (word 2088),16)) s =
               cv2b /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (bit 31 (read X0 s) \/
                (?cv1a' cv1b' cv2a' cv2b' cv3' orc' owc'.
                   vw cv1a' cv1b' cv2a' cv2b' cv3' /\
                   val orc' <= val owc' /\ val owc' <= val osize /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__blob__size))) s =
                   osize /\
                   read (memory :> bytes(word_add conn (word 4),108)) s =
                   cv1a' /\
                   read (memory :> bytes(word_add conn (word 120),1632)) s =
                   cv1b' /\
                   read (memory :> bytes(word_add conn (word 1912),168)) s =
                   cv2a' /\
                   read (memory :> bytes(word_add conn (word 2088),16)) s =
                   cv2b' /\
                   read (memory :> bytes(word_add conn (word 2112),2168)) s =
                   cv3' /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s =
                   orc' /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s =
                   owc')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) ws))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = ignore(layout "s2n_connection__handshake__io");;

let S2N_POST_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked ver cv1a lwe cv1b cv2a act cv2b cv3 osize orc owc
   (vw:num->num->num->num->num->bool) (ws:(int64#num)list) m pc
   returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     (~(conn = word 0) /\ 33 < val ver
      ==> s2n_psend_step_contract_gcc13_O2
           (word(pc + s2n_post_handshake_write_records)) m pc tga tlsb ea el
           ev conn conn blocked [blocked,4] vw ws /\
          s2n_psend_step_contract_gcc13_O2
           (word(pc + s2n_key_update_send)) m pc tga tlsb ea el ev conn conn
           blocked [blocked,4] vw ws /\
          s2n_psend_step_contract_gcc13_O2
           (word(pc + s2n_tls13_server_nst_send)) m pc tga tlsb ea el ev conn
           conn blocked [blocked,4] vw ws /\
          s2n_psend_step_contract_gcc13_O2
           (word(pc + s2n_stuffer_resize)) m pc tga tlsb ea el ev conn
           (word_add conn (word s2n_connection__handshake__io)) (word 0) []
           vw ws) /\
     vw cv1a cv1b cv2a cv2b cv3 /\
     val orc <= val owc /\ val owc <= val osize /\
     ALL (nonoverlapping (word_sub stackpointer (word(m + 32)),m + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_sub stackpointer (word(m + 32)),m + 32))
              [conn,s2n_connection_size; blocked,4]) /\
     ALL (\r. ALL (nonoverlapping r) ws)
         [word_sub stackpointer (word(m + 32)),m + 32;
          word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_post_handshake_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    ver /\
                    read (memory :> bytes(word_add conn (word 4),108)) s =
                    cv1a /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__last_write_elapsed))) s =
                    lwe /\
                    read (memory :> bytes(word_add conn (word 120),1632)) s =
                    cv1b /\
                    read (memory :> bytes(word_add conn (word 1912),168)) s =
                    cv2a /\
                    read (memory :> bytes64(word_add conn
                           (word
                             s2n_connection__active_application_bytes_consumed
                         ))) s = act /\
                    read (memory :> bytes(word_add conn (word 2088),16)) s =
                    cv2b /\
                    read (memory :> bytes(word_add conn (word 2112),2168)) s =
                    cv3 /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__out__blob__size))) s =
                    osize /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__out__read_cursor))) s =
                    orc /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__out__write_cursor))) s =
                    owc) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val ver <= 33 then read X0 s = word 0
                else bit 31 (read X0 s) \/
                     (?cv1a' cv1b' cv2a' cv2b' cv3' orc' owc'.
                        vw cv1a' cv1b' cv2a' cv2b' cv3' /\
                        val orc' <= val owc' /\ val owc' <= val osize /\
                        read (memory :> bytes(word_add conn (word 4),108))
                             s = cv1a' /\
                        read (memory :> bytes(word_add conn (word 120),1632))
                             s = cv1b' /\
                        read (memory :> bytes(word_add conn (word 1912),168))
                             s = cv2a' /\
                        read (memory :> bytes(word_add conn (word 2088),16))
                             s = cv2b' /\
                        read (memory :> bytes(word_add conn (word 2112),2168))
                             s = cv3' /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__read_cursor))) s =
                        orc' /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__write_cursor))) s =
                        owc')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           (if ~(conn = word 0) /\ val ver <= 33
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(m + 32)),m + 32)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(m + 32)),m + 32);
                            memory :> bytes(tlsb,libs2n_tls_size)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) ws)))`;;

let S2N_POST_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_POST_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
