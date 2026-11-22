(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* hchacha_block_generic(state, out, nrounds) of the kernel's                *)
(* lib/crypto/chacha-block-generic.c in the image, for nrounds = 20, as for  *)
(* AArch64: the 32 bytes at out become words 0..3 and 12..15 of the 20       *)
(* rounds of the 16-word state xs at state, without the feed-forward of the  *)
(* block function (HChaCha20, as in hchacha20 of common/rfc8439.ml,          *)
(* little-endian). On x86-64 the copy of the state on the stack that is      *)
(* permuted is zeroed with REP STOSQ (rather than memset), so the direction  *)
(* flag must be clear.                                                       *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/gcc13_O2/chacha_permute_spec.ml";;

let WIREGUARD_HCHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st out (xs:num->int32) pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 168),176))
         [(word pc,wireguard_size); (st,64); (out,32)] /\
     nonoverlapping (out,32) (word pc,wireguard_size)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + hchacha_block_generic) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; out; word 20] s /\ (read DF s <=> F) /\
               (!i. i < 16
                    ==> read (memory :> bytes32(word_add st (word(4 * i)))) s =
                        xs i))
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(out,32)) s =
               num_of_bytelist
                (APPEND (chacha20_words 4 (chacha20_rounds 10 xs))
                        (chacha20_words 4
                           (\i. chacha20_rounds 10 xs (i + 12)))))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(out,32);
                      memory :> bytes(word_sub stackpointer (word 168),168)])`;;

let WIREGUARD_HCHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    WIREGUARD_HCHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
