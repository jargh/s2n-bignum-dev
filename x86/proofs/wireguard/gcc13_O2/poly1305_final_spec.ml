(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* poly1305_final(desc, dst) of the kernel's lib/crypto/poly1305.c in the    *)
(* image, as for AArch64: from the state for the key k after the bytes d     *)
(* (poly1305_desc_at in ../structs.ml), the 16 bytes at dst become the RFC   *)
(* 8439 tag poly1305 k d (common/rfc8439.ml), and the whole struct (328      *)
(* bytes on x86-64) is zeroed. A partial block in the buffer is padded (a    *)
(* one byte, then zeros by memset) and absorbed without the 2^128 bit, the   *)
(* tag is computed by poly1305_core_emit with the nonce s at desc + 20       *)
(* (tested against NULL, so the struct must not contain the address 0) and   *)
(* the struct is zeroed (memzero_explicit) with stores and REP STOSQ, which  *)
(* gcc inlines on x86-64.                                                    *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/structs.ml";;
needs "x86/proofs/wireguard/gcc13_O2/poly1305_core_blocks_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/poly1305_core_emit_spec.ml";;

let WIREGUARD_POLY1305_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!desc dst k d mset ea el ev pc stackpointer returnaddress.
     memset_contract mset ea el ev /\
     LENGTH k = 32 /\
     nonoverlapping (desc,328) (word 0,1) /\
     ALL (nonoverlapping (word_sub stackpointer (word 152),160))
         [(word pc,wireguard_size); (desc,328); (dst,16); (ea,el);
          (word(pc + got_memset),8)] /\
     ALL (nonoverlapping (desc,328))
         [(word pc,wireguard_size); (dst,16); (ea,el);
          (word(pc + got_memset),8)] /\
     ALL (nonoverlapping (dst,16))
         [(word pc,wireguard_size); (ea,el); (word(pc + got_memset),8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + poly1305_final) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [desc; dst] s /\ (read DF s <=> F) /\
               poly1305_desc_at desc k d s /\
               read (memory :> bytes64(word(pc + got_memset))) s = mset /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(dst,16)) s =
                 num_of_bytelist(poly1305 k d) /\
               read (memory :> bytes(desc,328)) s = 0)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(desc,328); memory :> bytes(dst,16);
                      memory :> bytes(word_sub stackpointer (word 152),
                                      152)])`;;

let WIREGUARD_POLY1305_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_POLY1305_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
