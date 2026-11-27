(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_supported_versions_send(conn, out) in the image writes the     *)
(* data of the supported_versions extension of a ServerHello (RFC 8446,      *)
(* 4.2.1), the selected version, tls_supported_versions_server v of          *)
(* common/tls13.ml, to the struct s2n_stuffer at out. The version is the     *)
(* server protocol version p of the struct s2n_connection at conn (the byte  *)
(* at s2n_connection__server_protocol_version), which s2n-tls numbers 30 + m *)
(* for the version 3.m (TLS 1.3 is 34): its code is v = 256 * (p DIV 10) + p *)
(* MOD 10 (0x0304 for 34), whose two bytes, p DIV 10 and p MOD 10, the       *)
(* function writes with two calls of s2n_stuffer_write_uint8; it returns -1  *)
(* as soon as one of them fails, and 0 otherwise. So, with the fields of the *)
(* stuffer as in s2n_stuffer_write_bytes_spec.ml: if out is NULL the error   *)
(* S2N_ERR_NULL is reported, and if not even one byte fits in the blob after *)
(* the write cursor the error S2N_ERR_STUFFER_IS_FULL; if the data pointer   *)
(* of the blob and the write cursor are both zero, the error S2N_ERR_NULL is *)
(* reported (after the write cursor has advanced); if only the first byte    *)
(* fits, it is written and the error S2N_ERR_STUFFER_IS_FULL is reported;    *)
(* the result is then -1. Otherwise the two bytes at the write cursor of the *)
(* blob data become tls_supported_versions_server v, the write cursor        *)
(* advances by 2, the high water mark becomes the larger of itself and the   *)
(* new write cursor, and the result is 0. It uses 48 bytes of stack for its  *)
(* frame and 160 more for its callees.                                       *)
(*                                                                           *)
(* As for s2n_stuffer_reserve_space, the statement covers only the cases     *)
(* where the bytes fit or the stuffer is not growable (bit 1 of fl is        *)
(* clear), in which s2n_stuffer_resize (which uses the heap) is not called,  *)
(* and it assumes the invariants of a valid stuffer that                     *)
(* s2n_stuffer_write_uint8 needs. The version is read once for each byte, so *)
(* it must not be in the memory that the first call writes.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;

(* The offset of the field of the connection must be installed, or its name *)
(* below would be read as a variable.                                       *)

let () = ignore(layout "s2n_connection__server_protocol_version");;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out p bdata bsize wc hwm fl pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping
           (word_add conn (word s2n_connection__server_protocol_version),1))
         [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
     (~(out = word 0)
      ==> val wc <= val bsize /\
          (val bsize < val wc + 2 ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize;
            word_add conn (word s2n_connection__server_protocol_version),1] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            ea,el;
            word_add conn (word s2n_connection__server_protocol_version),1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_supported_versions_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               p /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if bdata = word 0 /\ wc = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word 2) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 2)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),2))
                       s =
                  tls_supported_versions_server
                   (word(256 * (val p DIV 10) + val p MOD 10))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208)] ,,
           (if out = word 0 \/ val bsize < val wc + 1
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if val bsize < val wc + 2
            then MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),1);
                            memory :> bytes(word_add out (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),2);
                            memory :> bytes(word_add out (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
