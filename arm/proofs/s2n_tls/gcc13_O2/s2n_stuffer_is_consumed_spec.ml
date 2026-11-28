(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_is_consumed(stuffer) in the image: whether the data of the    *)
(* struct s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml) have all   *)
(* been read: the result is 1 if stuffer is not NULL, its read cursor rc     *)
(* (the 32-bit field at 24) is its write cursor wc (at 28) and it is not     *)
(* tainted (bit 2 of its flags byte fl at 36 clear), and 0 otherwise. The    *)
(* fields of a NULL stuffer are not read. The function uses no stack and     *)
(* writes no memory.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "s2n_stuffer_is_consumed");;

let S2N_STUFFER_IS_CONSUMED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer rc wc fl pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_is_consumed) /\
               read X30 s = returnaddress /\
               read X0 s = stuffer /\
               (~(stuffer = word 0)
                ==> read (memory :> bytes32(word_add stuffer (word 24))) s =
                    rc /\
                    read (memory :> bytes32(word_add stuffer (word 28))) s =
                    wc /\
                    read (memory :> bytes8(word_add stuffer (word 36))) s =
                    fl))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(stuffer = word 0) /\ rc = wc /\ ~bit 2 fl
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_STUFFER_IS_CONSUMED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_IS_CONSUMED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
