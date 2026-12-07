(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_cert_status_send(conn, out) in the image: the send callback of the    *)
(* status_request extension of a Certificate message (RFC 8446, 4.4.2.1, RFC *)
(* 6066, 8), whose data are a CertificateStatus structure: the status type   *)
(* ocsp (1) and the OCSP response of the certificate of the server as a      *)
(* vector with a length of 3 bytes (s2n_cert_status_data_gcc13_O2 below).    *)
(* For the struct s2n_connection at conn it takes the pointer ck to the      *)
(* struct s2n_cert_chain_and_key of the handshake parameters (the field      *)
(* s2n_connection__handshake_params__our_chain_and_key; the code does not    *)
(* test it for NULL, and reads the blob of the OCSP response at              *)
(* s2n_cert_chain_and_key__ocsp_status from it, whatever it is: the blob has *)
(* the data pointer od and the 32-bit size sz, and the bytes x at od) and    *)
(* writes to the struct s2n_stuffer at out (its fields as in                 *)
(* s2n_stuffer_write_bytes_spec.ml) the byte 1 with s2n_stuffer_write_uint8, *)
(* the size sz in 3 bytes with s2n_stuffer_write_uint24 and the blob with    *)
(* s2n_stuffer_write (see their specs); the result is -1 as soon as one of   *)
(* the first two fails, and otherwise the sign of the result of the third    *)
(* (0 if it succeeds). If conn is NULL the error S2N_ERR_NULL is reported    *)
(* and the result is -1.                                                     *)
(*                                                                           *)
(* So, for a connection that is not NULL and a stuffer that the writers can  *)
(* write (the stuffer and its data not NULL, the invariants of a valid       *)
(* stuffer, the data pointer of the blob not NULL unless its size is 0, and  *)
(* a stuffer that is not growable if the 4 + sz bytes do not fit): if the    *)
(* byte does not fit after the write cursor wc the error is                  *)
(* S2N_ERR_STUFFER_IS_FULL; otherwise, if sz is 2 EXP 24 or more, the error  *)
(* is S2N_ERR_INTEGER_OVERFLOW (after the byte has been written); otherwise, *)
(* if the 4 + sz bytes do not fit, the error is S2N_ERR_STUFFER_IS_FULL (the *)
(* length, or the blob, does not fit); and otherwise the result is 0, the    *)
(* bytes after wc are the data s2n_cert_status_data_gcc13_O2 x, the write    *)
(* cursor advances by 4 + sz, the high water mark becomes the larger of      *)
(* itself and the new cursor, and the flags of the stuffer are unchanged.    *)
(* The statement assumes that the address of the blob is not 0 and that the  *)
(* pointer to the chain and key, the blob, its bytes, the stuffer and its    *)
(* data are apart from the stack and from the memory that the callees write. *)
(* It uses 32 bytes of stack for its frame and 176 more for its callees.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint24_spec.ml";;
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
  "s2n_cert_chain_and_key__ocsp_status",16;
  "s2n_cert_chain_and_key__ocsp_status_size",24;
  "s2n_cert_chain_and_key__ocsp_status__data",16;
  "s2n_cert_chain_and_key__ocsp_status__data_size",8;
  "s2n_cert_chain_and_key__ocsp_status__size",24;
  "s2n_cert_chain_and_key__ocsp_status__size_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_cert_status_send"; "s2n_stuffer_write_uint8";
   "s2n_stuffer_write_uint24"; "s2n_stuffer_write"; "S2N_ERR_NULL";
   "S2N_ERR_STUFFER_IS_FULL"; "S2N_ERR_INTEGER_OVERFLOW";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_cert_chain_and_key__ocsp_status";
   "s2n_cert_chain_and_key__ocsp_status__data";
   "s2n_cert_chain_and_key__ocsp_status__size"];;

(* ------------------------------------------------------------------------- *)
(* The data of the status_request extension in a CertificateEntry of the     *)
(* server (RFC 6066, 8): the CertificateStatusType ocsp (1) and the          *)
(* OCSPResponse ocsp, a vector with a length of 3 bytes.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_cert_status_data_gcc13_O2 = new_definition
 `s2n_cert_status_data_gcc13_O2 (ocsp:byte list) =
    CONS (word 1:byte) (tls_vector 3 ocsp)`;;

let LENGTH_S2N_CERT_STATUS_DATA = prove
 (`!ocsp. LENGTH(s2n_cert_status_data_gcc13_O2 ocsp) = 4 + LENGTH ocsp`,
  REWRITE_TAC[s2n_cert_status_data_gcc13_O2; LENGTH; LENGTH_TLS_VECTOR] THEN
  ARITH_TAC);;

let S2N_CERT_STATUS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out ck od sz x bdata bsize wc hwm fl pc returnaddress stackpointer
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
     (~(conn = word 0)
      ==> ~(word_add ck (word s2n_cert_chain_and_key__ocsp_status) = word 0) /\
          ~(out = word 0) /\ ~(bdata = word 0) /\
          (~(sz = word 0) ==> ~(od = word 0)) /\
          val wc <= val hwm /\ val hwm <= val bsize /\
          (val bsize < val wc + 4 + val sz ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          nonoverlapping (word_add conn (word
           s2n_connection__handshake_params__our_chain_and_key),8)
           (word_sub stackpointer (word 208),208) /\
          ALL (nonoverlapping
                (word_add ck (word s2n_cert_chain_and_key__ocsp_status),12))
           [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            out,40; bdata,val bsize] /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; od,val sz] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            ea,el; od,val sz] /\
          ALL (nonoverlapping (od,val sz))
           [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_cert_status_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn (word
                           s2n_connection__handshake_params__our_chain_and_key)
                         )) s = ck /\
                    read (memory :> bytes64(word_add ck
                           (word s2n_cert_chain_and_key__ocsp_status__data)))
                         s = od /\
                    read (memory :> bytes32(word_add ck
                           (word s2n_cert_chain_and_key__ocsp_status__size)))
                         s = sz /\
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
                else if val bsize < val wc + 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if 2 EXP 24 <= val sz then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW
                else if val bsize < val wc + 4 + val sz then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(4 + val sz)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 4 + val sz)) /\
                  read (memory :> bytes8(word_add out (word 36))) s = fl /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                                           4 + val sz)) s =
                  s2n_cert_status_data_gcc13_O2 x))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208)] ,,
           (if conn = word 0 \/ val bsize < val wc + 1
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if 2 EXP 24 <= val sz \/ val bsize < val wc + 4 + val sz
            then MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val bsize - val wc);
                            memory :> bytes(word_add out (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            4 + val sz);
                            memory :> bytes(word_add out (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CERT_STATUS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CERT_STATUS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
