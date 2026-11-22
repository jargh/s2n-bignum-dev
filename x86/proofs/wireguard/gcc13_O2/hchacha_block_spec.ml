(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* hchacha_block(state, out, nrounds) of the kernel's lib/crypto/chacha.c    *)
(* in the image: with the portable C versions of the library                 *)
(* (wg_generic_crypto.h) it calls hchacha_block_generic, as for AArch64. On  *)
(* x86-64 the call is a tail call (a jump), so its theorem is that of        *)
(* hchacha_block_generic_spec.ml with the same stack.                        *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/gcc13_O2/hchacha_block_generic_spec.ml";;

let WIREGUARD_HCHACHA_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st out (xs:num->int32) pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 168),176))
         [(word pc,wireguard_size); (st,64); (out,32)] /\
     nonoverlapping (out,32) (word pc,wireguard_size)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + hchacha_block) /\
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

let WIREGUARD_HCHACHA_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    WIREGUARD_HCHACHA_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
