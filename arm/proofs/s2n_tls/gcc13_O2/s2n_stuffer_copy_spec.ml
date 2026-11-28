(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_copy(from, to, len) in the image: for the structs             *)
(* s2n_stuffer at from and to (as in s2n_stuffer_init_spec.ml; fdata is the  *)
(* data pointer of the blob of from and frc and fwc its read and write       *)
(* cursors; tdata and tsize are the data pointer and size of the blob of to, *)
(* twc and thwm its write cursor and high water mark and tfl the byte of its *)
(* flags) and a 32-bit unsigned len, it moves the len bytes at the read      *)
(* cursor of from, whose contents are x, to the write cursor of to. After    *)
(* s2n_blob_validate of from and of to (which cannot fail here):             *)
(*                                                                           *)
(*  - fewer than len bytes left in from: the error                           *)
(*    S2N_ERR_STUFFER_OUT_OF_DATA is reported and the result is -1;          *)
(*  - otherwise the read cursor of from advances by len, and                 *)
(*    s2n_stuffer_reserve_space checks that the len bytes after the write    *)
(*    cursor of to fit in its blob; if not, it reports                       *)
(*    S2N_ERR_STUFFER_IS_FULL and the result is -1;                          *)
(*  - otherwise the write cursor of to advances by len and its high water    *)
(*    mark becomes the larger of thwm and the new write cursor; then, if len *)
(*    is not 0, s2n_ensure_memmove_trace copies the bytes, from fdata + frc  *)
(*    to tdata + twc (NULL for a NULL data pointer, when it reports          *)
(*    S2N_ERR_NULL and the result is -1), and the result is 0.               *)
(*                                                                           *)
(* On the error paths the read cursor of from and the write cursor of to get *)
(* back their old values (the high water mark of to stays updated after a    *)
(* failed copy). It uses 64 bytes of stack for its frame and, below it, the  *)
(* stack of its callees (at most 80 bytes, for s2n_stuffer_reserve_space).   *)
(*                                                                           *)
(* The statement assumes that from and to are not NULL (the code reads them  *)
(* before it checks them) and the invariants of valid stuffers that the code *)
(* needs: frc is at most fwc, twc at most tsize, and the data do not wrap    *)
(* around the end of the address space. It covers the cases where the bytes  *)
(* fit in to or to is not growable (bit 1 of tfl clear): as in               *)
(* s2n_stuffer_reserve_space_spec.ml, the growth of a growable stuffer has   *)
(* no statement here.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_copy"; "S2N_ERR_NULL"; "S2N_ERR_STUFFER_OUT_OF_DATA";
   "S2N_ERR_STUFFER_IS_FULL"];;

let S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!from to len fdata frc fwc x tdata tsize twc thwm tfl pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(from = word 0) /\ ~(to = word 0) /\
     val frc <= val fwc /\ val twc <= val tsize /\
     val fdata + val fwc <= 2 EXP 64 /\ val tdata + val tsize <= 2 EXP 64 /\
     (val tsize < val twc + val len ==> ~bit 1 tfl) /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALLPAIRS nonoverlapping [from,40; to,40]
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size; ea,el] /\
     nonoverlapping (from,40) (to,40) /\
     (~(fdata = word 0) /\ val frc + val len <= val fwc
      ==> ALL (nonoverlapping (word_add fdata (word(val frc)),val len))
           [word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size;
            from,40; to,40]) /\
     (~(tdata = word 0) /\ val twc + val len <= val tsize
      ==> ALL (nonoverlapping (word_add tdata (word(val twc)),val len))
           [word pc,libs2n_size; word_sub stackpointer (word 144),144;
            ea,el; from,40; to,40])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_copy) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = from /\ read X1 s = to /\ read W2 s = len /\
               read (memory :> bytes64 from) s = fdata /\
               read (memory :> bytes32(word_add from (word 24))) s = frc /\
               read (memory :> bytes32(word_add from (word 28))) s = fwc /\
               read (memory :> bytes(word_add fdata (word(val frc)),val len))
                    s = x /\
               read (memory :> bytes64 to) s = tdata /\
               read (memory :> bytes32(word_add to (word 8))) s = tsize /\
               read (memory :> bytes32(word_add to (word 28))) s = twc /\
               read (memory :> bytes32(word_add to (word 32))) s = thwm /\
               read (memory :> bytes8(word_add to (word 36))) s = tfl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val fwc < val frc + val len then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA /\
                  read (memory :> bytes32(word_add from (word 24))) s = frc /\
                  read (memory :> bytes32(word_add to (word 28))) s = twc
                else if val tsize < val twc + val len then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL /\
                  read (memory :> bytes32(word_add from (word 24))) s = frc /\
                  read (memory :> bytes32(word_add to (word 28))) s = twc
                else
                  read (memory :> bytes32(word_add to (word 32))) s =
                  (if val(word_add twc len) <= val thwm then thwm
                   else word_add twc len) /\
                  (if ~(len = word 0) /\ (tdata = word 0 \/ fdata = word 0)
                   then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL /\
                     read (memory :> bytes32(word_add from (word 24))) s =
                     frc /\
                     read (memory :> bytes32(word_add to (word 28))) s = twc
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add from (word 24))) s =
                     word_add frc len /\
                     read (memory :> bytes32(word_add to (word 28))) s =
                     word_add twc len /\
                     read (memory :> bytes(word_add tdata (word(val twc)),
                                           val len)) s = x)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)]
           ,,
           (if val fwc < val frc + val len \/ val tsize < val twc + val len \/
               len = word 0 \/ tdata = word 0 \/ fdata = word 0
            then MAYCHANGE [memory :> bytes(word_add from (word 24),4);
                            memory :> bytes(word_add to (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add from (word 24),4);
                            memory :> bytes(word_add to (word 28),8);
                            memory :> bytes(word_add tdata (word(val twc)),
                                            val len);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
