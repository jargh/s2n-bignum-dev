(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send(conn, out) in the image (see                    *)
(* s2n_server_key_share_send_spec.ml) when the current message of the       *)
(* handshake is a HelloRetryRequest and the connection has chosen a group:   *)
(* exactly one of the server's curve (kex_params.server_ecc_evp_params, the  *)
(* pointer at s2n_ecdhe_server_curve) and kem group (the pointer at          *)
(* s2n_kss_pq_skg) is set. The function then writes the 2 bytes of the       *)
(* KeyShareHelloRetryRequest of RFC 8446, 4.2.8                              *)
(* (tls_key_share_hello_retry_request of common/tls13.ml): the identifier    *)
(* ciana of the curve (its first 16 bits) or kgiana of the kem group (at     *)
(* s2n_kem_group__iana_id), with s2n_stuffer_write_uint16; the result is 0,  *)
(* the write cursor advances by 2 and the high water mark becomes the larger *)
(* of itself and the new cursor. It calls no function of AWS-LC and no       *)
(* allocator; the statement of s2n_server_key_share_send_spec.ml covers this *)
(* case too, but with hypotheses (for the other cases) that a caller with    *)
(* room for 2 bytes only cannot meet.                                        *)
(*                                                                           *)
(* The statement assumes that the stuffer, its data and the structures that  *)
(* the function reads are apart from the stack and from the memory that the  *)
(* callees write, that the connection does not wrap around the end of the    *)
(* address space and that the indices of the handshake are in its table. It  *)
(* uses 64 bytes of stack for its frame and 176 more for its callees.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_key_share_send"; "s2n_is_hello_retry_message";
   "s2n_stuffer_write_uint16"; "s2n_ecdhe_server_curve"; "s2n_kss_pq_skg";
   "s2n_kem_group__iana_id"; "data_tls13_handshakes"; "data_handshakes";
   "HELLO_RETRY_MSG"];;

let () = assert (layout "s2n_ecdhe_server_curve" = 600 &&
                 layout "s2n_kss_pq_skg" = 664 &&
                 layout "s2n_kem_group__iana_id" = 8);;

let S2N_SERVER_KEY_SHARE_SEND_HRR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out curve kg sm htype mn hs12 ciana kgiana bdata bsize wc hwm fl
   pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     ~(curve = word 0 <=> kg = word 0) /\
     s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
     HELLO_RETRY_MSG /\
     val htype < 256 /\ val mn < 32 /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val wc + 2 <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 240),240))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size; out,40;
          bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size] /\
     (~(curve = word 0)
      ==> nonoverlapping (curve,2)
           (word_sub stackpointer (word 240),240)) /\
     (~(kg = word 0)
      ==> nonoverlapping (word_add kg (word s2n_kem_group__iana_id),2)
           (word_sub stackpointer (word 240),240))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_key_share_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes64(word_add conn
                      (word s2n_ecdhe_server_curve))) s = curve /\
               read (memory :> bytes64(word_add conn
                      (word s2n_kss_pq_skg))) s = kg /\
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
               (~(curve = word 0)
                ==> read (memory :> bytes16 curve) s = ciana) /\
               (~(kg = word 0)
                ==> read (memory :> bytes16(word_add kg
                           (word s2n_kem_group__iana_id))) s = kgiana) /\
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
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word_add wc (word 2) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX (val hwm) (val wc + 2)) /\
               read (memory :> bytelist(word_add bdata (word(val wc)),2)) s =
               tls_key_share_hello_retry_request
                (if curve = word 0 then kgiana else ciana))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 240),240);
                      memory :> bytes(word_add bdata (word(val wc)),2);
                      memory :> bytes(word_add out (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SERVER_KEY_SHARE_SEND_HRR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_HRR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
