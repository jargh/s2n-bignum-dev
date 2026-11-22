(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* chacha_block_generic(state, out, nrounds) of the kernel's lib/crypto/     *)
(* chacha-block-generic.c in the image, for nrounds = 20, as for AArch64:    *)
(* the 64 bytes at out become the ChaCha20 block of the 16-word state xs at  *)
(* state (as in chacha20_block of common/rfc8439.ml: the 20 rounds of xs     *)
(* added to xs, little-endian), and the block counter (word 12) is           *)
(* incremented. On x86-64 the copy of the state on the stack that is         *)
(* permuted is zeroed with REP STOSQ (rather than memset), so the direction  *)
(* flag must be clear.                                                       *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/gcc13_O2/chacha_permute_spec.ml";;

let WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st out (xs:num->int32) pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 176),184))
         [(word pc,wireguard_size); (st,64); (out,64)] /\
     ALL (nonoverlapping (st,64)) [(word pc,wireguard_size); (out,64)] /\
     nonoverlapping (out,64) (word pc,wireguard_size)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + chacha_block_generic) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; out; word 20] s /\ (read DF s <=> F) /\
               (!i. i < 16
                    ==> read (memory :> bytes32(word_add st (word(4 * i)))) s =
                        xs i))
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(out,64)) s =
               num_of_bytelist
                (chacha20_words 16
                  (\i. word_add (chacha20_rounds 10 xs i) (xs i))) /\
               (!i. i < 16
                    ==> read (memory :> bytes32(word_add st (word(4 * i)))) s =
                        if i = 12 then word_add (xs 12) (word 1) else xs i))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(out,64); memory :> bytes(st,64);
                      memory :> bytes(word_sub stackpointer (word 176),176)])`;;

let WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
