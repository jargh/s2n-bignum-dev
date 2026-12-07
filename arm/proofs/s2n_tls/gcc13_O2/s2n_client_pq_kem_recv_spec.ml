(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_pq_kem_recv(conn, extension) in the image: the recv callback   *)
(* of the extension type for the post-quantum KEM parameters extension of a  *)
(* ClientHello received by a server, for the struct s2n_connection at conn   *)
(* and the data of the extension, the bytes between the read cursor rc and   *)
(* the write cursor wc of the struct s2n_stuffer at extension (as in         *)
(* s2n_stuffer_read_uint16_spec.ml). If post-quantum key exchange is not     *)
(* enabled (s2n_pq_is_enabled, which is the constant 1 in this build) the    *)
(* extension is ignored. Otherwise the function reads the 16-bit big-endian  *)
(* number n at the read cursor (the first two bytes of the data, w below is  *)
(* the 16-bit word that they make, read little-endian) with                  *)
(* s2n_stuffer_read_uint16: if fewer than 2 bytes are left the error         *)
(* S2N_ERR_STUFFER_OUT_OF_DATA is reported and the result is -1 (the        *)
(* connection stays). Then, if n is more than the bytes left                 *)
(* after it, or odd, the extension is ignored (the read cursor stays after   *)
(* the 2 bytes). Otherwise the connection's client_pq_kem_extension (the     *)
(* 12 bytes at s2n_connection__kex_params__client_pq_kem_extension, 1008: a  *)
(* blob with the data pointer at 1008 and the 32-bit size at 1016) gets the  *)
(* size n and, as its data, the pointer that s2n_stuffer_raw_read(stuffer,   *)
(* n) gives, which is the address of the n bytes after the two in the data   *)
(* of the stuffer (the stuffer is valid and its data pointer is not NULL,    *)
(* so the pointer is not NULL, and the error S2N_ERR_NULL that the function  *)
(* reports for a NULL pointer cannot happen); the read cursor advances by n  *)
(* and the flag tainted (bit 2 of the byte at 36) of the stuffer is set. The *)
(* result is 0 except for the error. The function does not test conn or the *)
(* stuffer for NULL, so the statement assumes that they are not NULL.        *)
(* It uses 48 bytes of stack for its frame and 112 more for its callees,     *)
(* and assumes that the stack does not contain the address 0 (the range      *)
(* word 0,1 among those disjoint from it). It writes no other memory than    *)
(* those, the cursor and flags of the stuffer, and s2n-tls's thread-local    *)
(* variables.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pq_is_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_pq_kem_recv"; "S2N_ERR_STUFFER_OUT_OF_DATA"];;
let () = assert
 (layout "s2n_connection__kex_params__client_pq_kem_extension" = 1008 &&
  layout "s2n_connection__kex_params__client_pq_kem_extension__size" = 1016);;

let S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stuffer bdata bsize rc wc fl w pc returnaddress stackpointer tga mmf
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(conn = word 0) /\ ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; word_add conn (word 1008),12;
          stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          word_add conn (word 1008),12; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (word_add conn (word 1008),12))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_pq_kem_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes16(word_add bdata (word(val rc)))) s =
               w /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val wc < val rc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else if val wc - (val rc + 2) < val(word_bytereverse w) \/
                        ODD(val(word_bytereverse w))
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc (word 2)
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word(val rc + 2 + val(word_bytereverse w)) /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word_or fl (word 4) /\
                  read (memory :> bytes64(word_add conn (word 1008))) s =
                  word_add bdata (word(val rc + 2)) /\
                  read (memory :> bytes32(word_add conn (word 1016))) s =
                  word_zx(word_bytereverse w:int16)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn (word 1008),12);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 160),
                                      160)])`;;

let S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
