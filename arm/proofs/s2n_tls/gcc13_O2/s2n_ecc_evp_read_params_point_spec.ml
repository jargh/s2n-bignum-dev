(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_evp_read_params_point(stuffer, n, point) in the image: the        *)
(* reading of the n bytes of an encoded point from the struct s2n_stuffer at *)
(* stuffer (data pointer data, read and write cursors rc and wc, flags byte  *)
(* fl, as in s2n_stuffer_raw_read_spec.ml) into the struct s2n_blob at point *)
(* (the data pointer at 0, the 32-bit size at 8), without copying: the blob  *)
(* gets the address of the bytes in the stuffer.                             *)
(*                                                                           *)
(* For a NULL stuffer or point the error S2N_ERR_NULL is reported, and for a *)
(* negative n (bit 31 of the 32-bit argument) S2N_ERR_SAFETY; the result is  *)
(* -1. Otherwise the size of the blob becomes n and s2n_stuffer_raw_read     *)
(* takes the n bytes: if fewer than n bytes are left before the write cursor *)
(* it fails (and its statement does not say that the cursor and the flags    *)
(* are kept), and it gives NULL if data is NULL or data + rc wraps around to *)
(* 0 (with the read cursor advanced by n and the tainted flag, bit 2 of fl,  *)
(* set); in these cases the data pointer of the blob becomes NULL, the error *)
(* S2N_ERR_NULL is reported (over the error of s2n_stuffer_raw_read) and the *)
(* result is -1. Otherwise the read cursor advances by n, the tainted flag   *)
(* is set, the data pointer of the blob becomes data + rc and the result is  *)
(* 0.                                                                        *)
(*                                                                           *)
(* The statement assumes the invariant of a valid stuffer that the callee    *)
(* needs (the read cursor is at most the write cursor) and that the stuffer  *)
(* and the blob are apart from each other and from the memory that the code  *)
(* reads or writes. The function uses 32 bytes of stack for its frame and 48 *)
(* more for that of s2n_stuffer_raw_read.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecc_evp_read_params_point"; "s2n_stuffer_raw_read";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

let S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer n point data rc wc fl pc returnaddress stackpointer tga tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0) /\ ~(point = word 0)
      ==> val rc <= val wc /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
            word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (point,12))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
            word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size;
            stuffer,40])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_read_params_point) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\ read X2 s = point /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 \/ point = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if bit 31 n then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if val wc < val rc + val n then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes64 point) s = word 0 /\
                  read (memory :> bytes32(word_add point (word 8))) s = n
                else if data = word 0 \/ word_add data (word(val rc)) = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes64 point) s = word 0 /\
                  read (memory :> bytes32(word_add point (word 8))) s = n /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc n /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word_or fl (word 4)
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 point) s =
                  word_add data (word(val rc)) /\
                  read (memory :> bytes32(word_add point (word 8))) s = n /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc n /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word_or fl (word 4)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)] ,,
           (if stuffer = word 0 \/ point = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(point,12);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(word_add stuffer (word 36),1);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
