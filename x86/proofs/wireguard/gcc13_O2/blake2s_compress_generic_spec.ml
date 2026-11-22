(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* blake2s_compress_generic(state, block, nblocks, inc) of the kernel's      *)
(* lib/crypto/blake2s.c in the image: nblocks >= 1 compressions (RFC 7693)   *)
(* of consecutive 64-byte blocks, the 64-bit counter of the state being      *)
(* incremented by inc before each.                                           *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "common/wireguard_kernel.ml";;
needs "x86/proofs/wireguard/gcc13_O2/wireguard.ml";;

(* The code: a prologue that saves the callee-saved registers and keeps the  *)
(* arguments and the counter t in a frame of 296 bytes in all, a loop over   *)
(* the blocks that updates the counter, loads h and the block (as 64-bit     *)
(* words), does the ten rounds unrolled and an 8-iteration loop for the new  *)
(* state words h[i] ^= v[i] ^ v[i + 8], and the epilogue.                    *)

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, as for AArch64. The kernel's struct              *)
(* blake2s_state starts with h[8], t[2] and f[2]: the chained state h, the   *)
(* counter tt (t[0] its low half) and the finalization flags, f[0] all ones  *)
(* or zero (the flag f of the specification) and f[1] zero. Only the low 32  *)
(* bits of inc are used. The code writes only h and t of the state, and the  *)
(* stack frame of 296 bytes below the stack pointer.                         *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_BLAKE2S_COMPRESS_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st blk nb inc tt (h:num->int32) (p:byte list) f pc stackpointer
   returnaddress.
     1 <= val(nb:int64) /\ 64 * val nb < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 296),304))
         [(word pc,wireguard_size); (st,48); (blk,64 * val nb)] /\
     nonoverlapping (st,48) (word pc,wireguard_size) /\
     nonoverlapping (st,48) (blk,64 * val nb)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + blake2s_compress_generic) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; blk; nb; inc] s /\
               (!i. i < 8
                    ==> read(memory :> bytes32(word_add st (word(4 * i)))) s =
                        h i) /\
               read(memory :> bytes64(word_add st (word 32))) s = tt /\
               read(memory :> bytes32(word_add st (word 40))) s =
                 (if f then word_not(word 0) else word 0) /\
               read(memory :> bytes32(word_add st (word 44))) s = word 0 /\
               read(memory :> bytes(blk,64 * val nb)) s = num_of_bytelist p)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!i. i < 8
                    ==> read(memory :> bytes32(word_add st (word(4 * i)))) s =
                        blake2s_compress_blocks h p tt
                          (val(word_subword inc (0,32):int32)) f (val nb) i) /\
               read(memory :> bytes64(word_add st (word 32))) s =
                 word_add tt
                   (word(val(word_subword inc (0,32):int32) * val nb)))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(st,40);
                      memory :> bytes(word_sub stackpointer (word 296),296)])`;;

let WIREGUARD_BLAKE2S_COMPRESS_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   WIREGUARD_BLAKE2S_COMPRESS_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
