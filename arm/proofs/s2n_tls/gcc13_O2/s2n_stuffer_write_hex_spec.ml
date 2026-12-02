(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_write_hex(stuffer, in) in the image: writes the hexadecimal   *)
(* encoding of the bytes of the struct s2n_blob at inb (the argument in;     *)
(* data idata, 32-bit size isize, bytes ib) to the struct s2n_stuffer at     *)
(* stuffer (as in s2n_stuffer_init_spec.ml; blob data bdata, size size,      *)
(* write cursor wc, high water mark hwm and flags byte fl): two lowercase    *)
(* ASCII digits per byte, the high nibble first, from the table              *)
(* rodata_value_to_hex of the image ("0123456789abcdef"; s2n_hex_gcc13_O2    *)
(* below). It checks the stuffer with s2n_stuffer_validate and the blob with *)
(* s2n_blob_validate (S2N_ERR_NULL for NULL pointers), reserves 2 * isize    *)
(* bytes with s2n_stuffer_reserve_space (S2N_ERR_STUFFER_IS_FULL if they do  *)
(* not fit), writes the digits at the write cursor and advances it with      *)
(* s2n_stuffer_skip_write; the result is 0, or -1 if a step fails.           *)
(*                                                                           *)
(* The code computes 2 * isize in 64 bits but passes it to the 32-bit size   *)
(* arguments of the two stuffer functions, so for a blob of 2^31 bytes or    *)
(* more it would write more than it reserves: the statement assumes isize    *)
(* below 2^31. Like s2n_stuffer_reserve_space_spec.ml it covers only the     *)
(* cases where the digits fit or the stuffer is not growable, and it assumes *)
(* the invariant of a valid stuffer that the code needs (the write cursor at *)
(* most the size of the blob) and the regions read apart from the ones       *)
(* written. The function uses 64 bytes of stack for its frame and, below it, *)
(* the stack of its callees (at most 128 bytes, for s2n_stuffer_skip_write). *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_write_hex"; "s2n_stuffer_validate"; "s2n_blob_validate";
   "s2n_stuffer_reserve_space"; "s2n_stuffer_skip_write";
   "rodata_value_to_hex"; "S2N_ERR_NULL"; "S2N_ERR_STUFFER_IS_FULL"];;

(* ------------------------------------------------------------------------- *)
(* The digit of a nibble n (below 16) and the hexadecimal encoding of a list *)
(* of bytes.                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_hex_digit_gcc13_O2 = new_definition
 `s2n_hex_digit_gcc13_O2 n = word(if n < 10 then 48 + n else 87 + n):byte`;;

let s2n_hex_gcc13_O2 = define
 `s2n_hex_gcc13_O2 [] = [] /\
  s2n_hex_gcc13_O2 (CONS (b:byte) l) =
    CONS (s2n_hex_digit_gcc13_O2 (val b DIV 16))
         (CONS (s2n_hex_digit_gcc13_O2 (val b MOD 16)) (s2n_hex_gcc13_O2 l))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_HEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer inb bdata size wc hwm fl idata isize ib pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     val isize < 2 EXP 31 /\
     ALL (nonoverlapping (word_sub stackpointer (word 192),192))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0)
      ==> val wc <= val size /\
          (val size < val wc + 2 * val isize ==> ~bit 1 fl) /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
            word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size]) /\
     (~(stuffer = word 0) /\ ~(inb = word 0)
      ==> ALL (nonoverlapping (inb,12))
           [word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size;
            word_add stuffer (word 28),8] /\
          ALL (nonoverlapping (idata,val isize))
           [word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size;
            word_add stuffer (word 28),8] /\
          (val wc + 2 * val isize <= val size
           ==> ALL (nonoverlapping (word_add bdata (word(val wc)),
                                    2 * val isize))
                [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
                 word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
                 word_sub stackpointer (word 192),192;
                 tlsb,libs2n_tls_size; stuffer,40; inb,12;
                 idata,val isize]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_hex) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = inb /\
               (~(stuffer = word 0)
                ==> read (memory :> bytes64 stuffer) s = bdata /\
                    read (memory :> bytes32(word_add stuffer (word 8))) s =
                    size /\
                    read (memory :> bytes32(word_add stuffer (word 28))) s =
                    wc /\
                    read (memory :> bytes32(word_add stuffer (word 32))) s =
                    hwm /\
                    read (memory :> bytes8(word_add stuffer (word 36))) s =
                    fl) /\
               (~(inb = word 0)
                ==> read (memory :> bytes64 inb) s = idata /\
                    read (memory :> bytes32(word_add inb (word 8))) s =
                    isize /\
                    read (memory :> bytelist(idata,val isize)) s = ib) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 \/ inb = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val size < val wc + 2 * val isize then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                                           2 * val isize)) s =
                  s2n_hex_gcc13_O2 ib /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word(val wc + 2 * val isize) /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word(MAX (val hwm) (val wc + 2 * val isize))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 192),192)] ,,
           (if stuffer = word 0 \/ inb = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            2 * val isize);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_WRITE_HEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_WRITE_HEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
