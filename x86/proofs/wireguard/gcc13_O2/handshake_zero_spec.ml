(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* handshake_zero(handshake) of the kernel's drivers/net/wireguard/noise.c   *)
(* in the image (a static function): for the struct noise_handshake at hs    *)
(* (see noise_handshake_create_initiation_spec.ml), the state (at 32)        *)
(* becomes HANDSHAKE_ZEROED (0), and the ephemeral private key (at 56), the  *)
(* remote ephemeral key (at 120), the hash and the chaining key (64 bytes at *)
(* 216) and the remote index (at 292) zero. Its memsets are inlined, and it  *)
(* uses no stack. (As for AArch64.)                                          *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem.                                                  *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_HANDSHAKE_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!hs pc stackpointer returnaddress.
     nonoverlapping (hs,336) (word pc,wireguard_size) /\
     nonoverlapping (hs,336) (stackpointer,8)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + handshake_zero) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [hs] s)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes32(word_add hs (word 32))) s = word 0 /\
               read (memory :> bytes(word_add hs (word 56),32)) s = 0 /\
               read (memory :> bytes(word_add hs (word 120),32)) s = 0 /\
               read (memory :> bytes(word_add hs (word 216),64)) s = 0 /\
               read (memory :> bytes32(word_add hs (word 292))) s = word 0)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_add hs (word 32),4);
                      memory :> bytes(word_add hs (word 56),32);
                      memory :> bytes(word_add hs (word 120),32);
                      memory :> bytes(word_add hs (word 216),64);
                      memory :> bytes(word_add hs (word 292),4)])`;;

let WIREGUARD_HANDSHAKE_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_HANDSHAKE_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
