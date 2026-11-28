(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_psk_send(conn, out) in the image: the send callback of the     *)
(* pre_shared_key extension of a ServerHello (RFC 8446, 4.2.11), whose data  *)
(* are the selected_identity, the 16-bit index of the PSK that the server    *)
(* selected in the client's list of identities. It writes the 16-bit idx of  *)
(* the struct s2n_connection at conn (the field                              *)
(* s2n_connection__psk_params__chosen_psk_wire_index) to the struct          *)
(* s2n_stuffer at out with s2n_stuffer_write_uint16 (see its spec), so the   *)
(* bytes written are tls_u16 idx of common/tls13.ml, and returns 0 if that   *)
(* succeeds and -1 otherwise. For a NULL conn the error S2N_ERR_NULL is      *)
(* reported and the result is -1. So, with the fields of the stuffer as in   *)
(* s2n_stuffer_write_bytes_spec.ml: if conn or out is NULL the error is      *)
(* S2N_ERR_NULL, and if the 2 bytes do not fit in the blob after the write   *)
(* cursor it is S2N_ERR_STUFFER_IS_FULL; otherwise the write cursor advances *)
(* by 2 and the high water mark becomes the larger of itself and the new     *)
(* write cursor, and then for a NULL data pointer of the blob the error is   *)
(* S2N_ERR_NULL and otherwise the two bytes at the old write cursor become   *)
(* tls_u16 idx and the result is 0. It uses 16 bytes of stack for its frame  *)
(* and 176 more for its callee; the index must not be in the stack.         *)
(*                                                                           *)
(* As for s2n_stuffer_write_uint16, the statement covers only the cases      *)
(* where the bytes fit or the stuffer is not growable (bit 1 of fl clear),   *)
(* and it assumes the invariants of a valid stuffer that the callee needs.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;

let () = ignore(layout "s2n_connection__psk_params__chosen_psk_wire_index");;

let S2N_SERVER_PSK_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out idx bdata bsize wc hwm fl pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 192),192))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping
           (word_add conn
             (word s2n_connection__psk_params__chosen_psk_wire_index),2)
           (word_sub stackpointer (word 192),192)) /\
     (~(conn = word 0) /\ ~(out = word 0)
      ==> val wc <= val bsize /\
          (val bsize < val wc + 2 ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word_sub stackpointer (word 192),192])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_psk_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes16(word_add conn (word
                      s2n_connection__psk_params__chosen_psk_wire_index)))
                    s = idx /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word 2) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 2)) /\
                  (if bdata = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytelist
                            (word_add bdata (word(val wc)),2)) s =
                     tls_u16 idx)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 192),192)] ,,
           (if conn = word 0 \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if val bsize < val wc + 2
            then MAYCHANGE [memory :> bytes(word_add out (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),2);
                            memory :> bytes(word_add out (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_PSK_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SERVER_PSK_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
