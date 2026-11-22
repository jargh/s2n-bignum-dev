(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* poly1305_update(desc, src, nbytes) of the kernel's lib/crypto/poly1305.c  *)
(* in the image: the state for the key k after the bytes d (poly1305_desc_at *)
(* in ../structs.ml) becomes that after d followed by the nbytes bytes m at  *)
(* src. A partial block in the buffer is completed first (memcpy) and        *)
(* absorbed, then the whole blocks of the rest are absorbed from src, and    *)
(* the remaining bytes are copied to the buffer. nbytes is an unsigned int,  *)
(* zero-extended here, and buflen + nbytes must not wrap around. (As for     *)
(* AArch64.)                                                                 *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/structs.ml";;
needs "x86/proofs/wireguard/gcc13_O2/poly1305_core_blocks_spec.ml";;

let WIREGUARD_POLY1305_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!desc src nbytes k d m mcpy ea2 el2 ev2 pc stackpointer returnaddress.
     memcpy_contract mcpy ea2 el2 ev2 /\
     LENGTH k = 32 /\ LENGTH m = val(nbytes:int64) /\
     val nbytes + 16 < 2 EXP 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 168),176))
         [(word pc,wireguard_size); (desc,104); (src,val nbytes); (ea2,el2);
          (word(pc + got_memcpy),8)] /\
     ALL (nonoverlapping (desc,104))
         [(word pc,wireguard_size); (src,val nbytes); (ea2,el2);
          (word(pc + got_memcpy),8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + poly1305_update) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [desc; src; nbytes] s /\ (read DF s <=> F) /\
               poly1305_desc_at desc k d s /\
               read (memory :> bytes(src,val nbytes)) s = num_of_bytelist m /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcpy /\
               read (memory :> bytes(ea2,el2)) s = ev2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               poly1305_desc_at desc k (APPEND d m) s)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(desc,64);
                      memory :> bytes(word_sub stackpointer (word 168),
                                      168)])`;;

let WIREGUARD_POLY1305_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_POLY1305_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
