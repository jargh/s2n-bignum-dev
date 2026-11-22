(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* poly1305_core_emit(state, nonce, dst) of the kernel's                     *)
(* lib/crypto/poly1305-donna64.c in the image, for a non-NULL nonce, as for  *)
(* AArch64: the 16 bytes at dst become the low 128 bits of the accumulator a *)
(* of the state (poly1305_h_at in ../structs.ml, so a < 2^130 - 5) plus the  *)
(* 16 bytes sb at nonce. The limbs are fully carried, p = 2^130 - 5 is       *)
(* subtracted if they are at least p (selected with masks, without           *)
(* branches), and the nonce is added. On x86-64 it saves three registers on  *)
(* the stack (24 bytes) before it reads the state and the nonce.             *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/structs.ml";;
needs "x86/proofs/wireguard/gcc13_O2/wireguard.ml";;

let WIREGUARD_POLY1305_CORE_EMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!state nonce dst a sb pc stackpointer returnaddress.
     LENGTH sb = 16 /\ ~(nonce = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 24),24))
         [(word pc,wireguard_size); (state,24); (nonce,16)] /\
     ALL (nonoverlapping (dst,16))
         [(word pc,wireguard_size); (word_sub stackpointer (word 24),32)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + poly1305_core_emit) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [state; nonce; dst] s /\
               poly1305_h_at state a s /\
               read (memory :> bytes(nonce,16)) s = num_of_bytelist sb)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(dst,16)) s =
                 (a + num_of_bytelist sb) MOD 2 EXP 128)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(dst,16);
                      memory :> bytes(word_sub stackpointer (word 24),24)])`;;

let WIREGUARD_POLY1305_CORE_EMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    WIREGUARD_POLY1305_CORE_EMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
