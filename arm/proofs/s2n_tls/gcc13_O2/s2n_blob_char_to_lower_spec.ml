(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_blob_char_to_lower(b) in the image: for the struct s2n_blob at b (as  *)
(* in s2n_blob_init_spec.ml; data is its data pointer and size its 32-bit    *)
(* size), each of the size bytes at data is replaced by its lower case, as   *)
(* tolower of the C library gives it: the code calls __ctype_tolower_loc     *)
(* (through the PLT) once, and for each byte c it reloads the pointer to the *)
(* table of tolower from the address returned, and stores the low byte of   *)
(* the 32-bit entry of index c (for an unsigned c) at the place of c. The    *)
(* result is 0. If size is 0 nothing is called or written. For a NULL b the  *)
(* error S2N_ERR_NULL is reported and the result is -1. It uses 32 bytes of  *)
(* stack for its frame.                                                      *)
(*                                                                           *)
(* The behaviour of __ctype_tolower_loc is the contract                      *)
(* s2n_bctl_tolower_loc_contract below, in the style of contracts.ml, for    *)
(* the "C" locale (the locale of a program that has not called setlocale):   *)
(* the table has the entry s2n_bctl_tolower c for each byte c, which maps    *)
(* the ASCII upper case letters A to Z (65 to 90) to a to z and leaves the   *)
(* other bytes unchanged. So the bytes l at data become                      *)
(* MAP s2n_bctl_tolower l. The statement assumes that the data do not wrap   *)
(* around the end of the address space.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_blob_char_to_lower"; "got_ctype_tolower_loc"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The lower case of a byte in the "C" locale.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_bctl_tolower = new_definition
 `s2n_bctl_tolower (c:byte) =
    if 65 <= val c /\ val c <= 90 then word(val c + 32) else c`;;

(* ------------------------------------------------------------------------- *)
(* The contract of __ctype_tolower_loc at f: it returns (in x0) the address  *)
(* tl of the pointer to the table of tolower of the current thread, the      *)
(* pointer tt, and the 256 32-bit entries at tt for the unsigned bytes, all  *)
(* fixed in every state in which the region (ea,el) has its contents ev; it  *)
(* changes no memory.                                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_bctl_tolower_loc_contract = new_definition
 `s2n_bctl_tolower_loc_contract (f:int64) (ea:int64) (el:num) (ev:num)
                                (tl:int64) (tt:int64) <=>
    (!s. read (memory :> bytes(ea,el)) s = ev
         ==> read (memory :> bytes64 tl) s = tt /\
             !c. c < 256
                 ==> read (memory :> bytes32(word_add tt (word(4 * c)))) s =
                     word(val(s2n_bctl_tolower(word c)))) /\
    (!returnaddress.
        ensures arm
         (\s. read PC s = f /\
              read X30 s = returnaddress /\
              read (memory :> bytes(ea,el)) s = ev)
         (\s. read PC s = returnaddress /\
              read X0 s = tl)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X30]))`;;

let S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!b bdata bsize l pc returnaddress stackpointer tga tlf tl tt tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_ctype_tolower_loc),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(b = word 0)
      ==> val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (b,24))
           [word pc,libs2n_size; word_sub stackpointer (word 32),32;
            bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + got_ctype_tolower_loc),8;
            word_sub stackpointer (word 32),32; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_blob_char_to_lower) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = bdata /\
               read (memory :> bytes32(word_add b (word 8))) s = bsize /\
               read (memory :> bytelist(bdata,val bsize)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_ctype_tolower_loc))) s =
               tlf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if b = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytelist(bdata,val bsize)) s =
                  MAP s2n_bctl_tolower l))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if b = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(bdata,val bsize)]))`;;

let S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
