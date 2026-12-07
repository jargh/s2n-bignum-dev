(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_sct_list_send(conn, out) in the image: the send callback of    *)
(* the signed_certificate_timestamp extension of a Certificate message (RFC  *)
(* 6962, 3.3, RFC 8446, 4.4.2.1), whose data are the bytes of the list of    *)
(* timestamps of the certificate of the server, already serialized (a blob   *)
(* of the struct s2n_cert_chain_and_key). For the struct s2n_connection at   *)
(* conn it takes the pointer ck to the struct s2n_cert_chain_and_key of the  *)
(* handshake parameters (the field                                           *)
(* s2n_connection__handshake_params__our_chain_and_key; the code does not    *)
(* test it for NULL, and reads the blob at s2n_cert_chain_and_key__sct_list  *)
(* from it, whatever it is) and writes that blob (its data pointer od and    *)
(* its 32-bit size sz, with the bytes x at od) to the struct s2n_stuffer at  *)
(* out (its fields as in s2n_stuffer_write_bytes_spec.ml) with               *)
(* s2n_stuffer_write (see its spec); the result is 0 if that succeeds and -1 *)
(* otherwise (the sign of its result). If conn is NULL the error             *)
(* S2N_ERR_NULL is reported and the result is -1.                            *)
(*                                                                           *)
(* So, for a connection that is not NULL and a stuffer that                  *)
(* s2n_stuffer_write can write (the stuffer and its data not NULL, the       *)
(* invariants of a valid stuffer, the data pointer of the blob not NULL      *)
(* unless its size is 0, and a stuffer that is not growable if the sz bytes  *)
(* do not fit): if the sz bytes do not fit after the write cursor wc the     *)
(* error is S2N_ERR_STUFFER_IS_FULL and the result is -1, and otherwise the  *)
(* result is 0, the bytes after wc are x, the write cursor advances by sz,   *)
(* the high water mark becomes the larger of itself and the new cursor, and  *)
(* the flags of the stuffer are unchanged (for sz = 0 nothing changes). The  *)
(* statement assumes that the address of the blob is not 0 and that the      *)
(* pointer to the chain and key, the blob, its bytes, the stuffer and its    *)
(* data are apart from the stack and from the memory that the callee writes. *)
(* It uses 16 bytes of stack for its frame and 128 more for its callee.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the struct s2n_cert_chain_and_key that the callbacks of the *)
(* Certificate message read, which offsets.ml does not have (from            *)
(* gen_offsets.py with the structure added: s2n_cert_chain_and_key_size is   *)
(* 88 and the blobs of the OCSP response and of the SCT list are at 16 and   *)
(* 40).                                                                      *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_cert_chain_and_key_size",88;
  "s2n_cert_chain_and_key__sct_list",40;
  "s2n_cert_chain_and_key__sct_list_size",24;
  "s2n_cert_chain_and_key__sct_list__data",40;
  "s2n_cert_chain_and_key__sct_list__data_size",8;
  "s2n_cert_chain_and_key__sct_list__size",48;
  "s2n_cert_chain_and_key__sct_list__size_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_sct_list_send"; "s2n_stuffer_write"; "S2N_ERR_NULL";
   "S2N_ERR_STUFFER_IS_FULL";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_cert_chain_and_key__sct_list__data";
   "s2n_cert_chain_and_key__sct_list__size"];;

let S2N_SERVER_SCT_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out ck od sz x bdata bsize wc hwm fl pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ~(word_add ck (word s2n_cert_chain_and_key__sct_list) = word 0) /\
          ~(out = word 0) /\ ~(bdata = word 0) /\
          (~(sz = word 0) ==> ~(od = word 0)) /\
          nonoverlapping (word_add conn (word
           s2n_connection__handshake_params__our_chain_and_key),8)
           (word_sub stackpointer (word 144),144) /\
          val wc <= val hwm /\ val hwm <= val bsize /\
          (val bsize < val wc + val sz ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping
                (word_add ck (word s2n_cert_chain_and_key__sct_list),12))
           [word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; od,val sz] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word_sub stackpointer (word 144),144;
            ea,el] /\
          ALL (nonoverlapping (od,val sz))
           [word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_sct_list_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn (word
                          s2n_connection__handshake_params__our_chain_and_key)
                         )) s = ck /\
                    read (memory :> bytes64(word_add ck
                           (word s2n_cert_chain_and_key__sct_list__data))) s =
                    od /\
                    read (memory :> bytes32(word_add ck
                           (word s2n_cert_chain_and_key__sct_list__size))) s =
                    sz /\
                    read (memory :> bytelist(od,val sz)) s = x /\
                    read (memory :> bytes64 out) s = bdata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    bsize /\
                    read (memory :> bytes32(word_add out (word 28))) s = wc /\
                    read (memory :> bytes32(word_add out (word 32))) s = hwm /\
                    read (memory :> bytes8(word_add out (word 36))) s = fl) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + val sz then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(val sz)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + val sz)) /\
                  read (memory :> bytes8(word_add out (word 36))) s = fl /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                                           val sz)) s = x))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)] ,,
           (if conn = word 0 \/ val bsize < val wc + val sz
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val sz);
                            memory :> bytes(word_add out (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_SCT_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SERVER_SCT_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
