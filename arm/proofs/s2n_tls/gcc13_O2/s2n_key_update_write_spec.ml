(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_key_update_write(blob) in the image writes the KeyUpdate message      *)
(* (RFC 8446, 4.6.3) into the struct s2n_blob at blob (data pointer bdata,   *)
(* 32-bit size bsz): it sets up a struct s2n_stuffer in its frame over the   *)
(* blob (s2n_stuffer_init) and writes with it the handshake type 24          *)
(* (key_update), a length of 1 in three bytes (s2n_stuffer_write_uint24)     *)
(* and the byte request_update, the byte at data_key_update_request_val of   *)
(* the writable data (the value rv: 0, update_not_requested, unless a test   *)
(* function has set it), each by s2n_stuffer_write_uint8. If blob is NULL    *)
(* the error S2N_ERR_NULL is reported and the result is -1. Otherwise, for a *)
(* blob of at least 5 bytes with a data pointer that is not NULL (which the  *)
(* statement assumes: a smaller blob makes a write fail with                 *)
(* S2N_ERR_STUFFER_IS_FULL, which is not stated), the result is 0 and the    *)
(* first 5 bytes of the blob are the message [24; 0; 0; 1; rv], the bytes of *)
(* tls_handshake (24,[rv]) of common/tls13.ml; no other byte of the blob is  *)
(* written, and the struct s2n_blob itself is not.                           *)
(*                                                                           *)
(* The function uses 80 bytes of stack for its frame, which holds the        *)
(* stuffer (40 bytes), and 176 more for its callees. The frame is            *)
(* conditional: for a NULL blob only the stack and the thread-local block    *)
(* are written.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint24_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_key_update_write"; "s2n_stuffer_init"; "s2n_stuffer_write_uint8";
   "s2n_stuffer_write_uint24"; "data_key_update_request_val"; "got_memmove";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_UPDATE_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!blob bdata bsz ball bw2 rv pc returnaddress stackpointer tga mmf tlsb ea
   el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 256),256))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(blob = word 0)
      ==> 5 <= val bsz /\ ~(bdata = word 0) /\
          val bdata + val bsz <= 2 EXP 64 /\
          ALL (nonoverlapping (blob,24))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 256),256; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsz] /\
          ALL (nonoverlapping (bdata,val bsz))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 256),256; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_key_update_write) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = blob /\
               (~(blob = word 0)
                ==> read (memory :> bytes64 blob) s = bdata /\
                    read (memory :> bytes32(word_add blob (word 8))) s =
                    bsz /\
                    read (memory :> bytes32(word_add blob (word 12))) s =
                    ball /\
                    read (memory :> bytes64(word_add blob (word 16))) s =
                    bw2) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes8
                      (word(pc + data_key_update_request_val))) s = rv /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if blob = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytelist(bdata,5)) s =
                  tls_handshake(word 24,[rv])))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 256),256)] ,,
           (if blob = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(bdata,5);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_KEY_UPDATE_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEY_UPDATE_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
