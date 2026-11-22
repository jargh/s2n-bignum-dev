(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* poly1305_init(desc, key) of the kernel's lib/crypto/poly1305.c in the     *)
(* image, as for AArch64: for the 32-byte key k at key, desc becomes the     *)
(* state after no bytes (poly1305_desc_at in ../structs.ml). It stores s,    *)
(* buflen and the zero accumulator and ends with a jump to                   *)
(* poly1305_core_setkey for r (the x86-64 code uses no stack; AArch64 calls  *)
(* it).                                                                      *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/structs.ml";;
needs "x86/proofs/wireguard/gcc13_O2/poly1305_core_setkey_spec.ml";;

let WIREGUARD_POLY1305_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!desc key k pc stackpointer returnaddress.
     LENGTH k = 32 /\
     ALL (nonoverlapping (desc,104))
         [(word pc,wireguard_size); (key,32); (stackpointer,8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + poly1305_init) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [desc; key] s /\
               read (memory :> bytes(key,32)) s = num_of_bytelist k)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               poly1305_desc_at desc k [] s)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(desc,104)])`;;

let WIREGUARD_POLY1305_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_POLY1305_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
