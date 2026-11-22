(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* chacha_permute(x, nrounds) of the kernel's lib/crypto/chacha-block-       *)
(* generic.c in the image, for nrounds = 20 (ChaCha20), as for AArch64: the  *)
(* 16 words at x become the result of the 10 double rounds of RFC 8439 on    *)
(* them (chacha20_rounds 10 in common/rfc8439.ml). Other numbers of rounds   *)
(* than 12 and 20 would reach the WARN (ud2). On x86-64 the code keeps four  *)
(* of the 16 words, the round counter, the number of rounds and x on the     *)
(* stack (32 bytes below the 48 of the saved registers).                     *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/gcc13_O2/wireguard.ml";;
needs "common/rfc8439.ml";;

let WIREGUARD_CHACHA_PERMUTE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!x (xs:num->int32) pc stackpointer returnaddress.
     nonoverlapping (word pc,wireguard_size) (x,64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),88))
         [(word pc,wireguard_size); (x,64)]
     ==> ensures x86
      (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
           read RIP s = word(pc + chacha_permute) /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           C_ARGUMENTS [x; word 20] s /\
           (!i. i < 16
                ==> read (memory :> bytes32(word_add x (word(4 * i)))) s =
                    xs i))
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           (!i. i < 16
                ==> read (memory :> bytes32(word_add x (word(4 * i)))) s =
                    chacha20_rounds 10 xs i))
      (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(x,64);
                  memory :> bytes(word_sub stackpointer (word 80),80)])`;;

let WIREGUARD_CHACHA_PERMUTE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_CHACHA_PERMUTE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
