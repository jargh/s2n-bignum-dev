(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* poly1305_core_setkey(key, raw_key) of the kernel's                        *)
(* lib/crypto/poly1305-donna64.c in the image, as for AArch64: the 16 bytes  *)
(* kb at raw_key, clamped as r (poly1305_r of common/rfc8439.ml), are stored *)
(* in the struct poly1305_core_key at key as three limbs and 20 times the    *)
(* last two (poly1305_key_at in ../structs.ml). It uses no stack.            *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/structs.ml";;
needs "x86/proofs/wireguard/gcc13_O2/wireguard.ml";;
needs "common/rfc8439.ml";;

let WIREGUARD_POLY1305_CORE_SETKEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key raw kb pc stackpointer returnaddress.
     LENGTH kb = 16 /\
     ALL (nonoverlapping (key,40)) [(word pc,wireguard_size); (stackpointer,8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + poly1305_core_setkey) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [key; raw] s /\
               read (memory :> bytes(raw,16)) s = num_of_bytelist kb)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               poly1305_key_at key (poly1305_r kb) s)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(key,40)])`;;

let WIREGUARD_POLY1305_CORE_SETKEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    WIREGUARD_POLY1305_CORE_SETKEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
