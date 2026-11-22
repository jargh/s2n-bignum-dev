(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* chacha_crypt(state, dst, src, bytes, nrounds) of the kernel's             *)
(* lib/crypto/chacha.c in the image, for nrounds = 20, as for AArch64: the   *)
(* bytes at dst become the xor of those at src (which may be dst) with the   *)
(* ChaCha20 keystream of the 16-word state xs, block j of it being that of   *)
(* the state with the counter (word 12) advanced by j (chacha20_kblock of    *)
(* common/wireguard_kernel.ml), and the counter of the state is advanced by  *)
(* the number of blocks used. Whole blocks are xored 64 bits at a time, the  *)
(* rest with __crypto_xor; the block buffer on the stack is zeroed at entry  *)
(* (as a stack variable, with REP STOSQ on x86-64) but not at the end. The   *)
(* size is an unsigned int.                                                  *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/gcc13_O2/chacha_block_generic_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/crypto_xor_spec.ml";;
needs "common/wireguard_kernel.ml";;

let WIREGUARD_CHACHA_CRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st dst src len (xs:num->int32) sl pc stackpointer returnaddress.
     LENGTH sl = val len /\ val(len:int64) < 2 EXP 32 /\
     (dst = src \/ nonoverlapping (dst,val len) (src,val len)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 320),328))
         [(word pc,wireguard_size); (st,64); (dst,val len); (src,val len)] /\
     ALL (nonoverlapping (st,64))
         [(word pc,wireguard_size); (dst,val len); (src,val len)] /\
     nonoverlapping (dst,val len) (word pc,wireguard_size)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + chacha_crypt) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; dst; src; len; word 20] s /\
               (read DF s <=> F) /\
               (!i. i < 16
                    ==> read (memory :> bytes32(word_add st (word(4 * i)))) s =
                        xs i) /\
               read (memory :> bytes(src,val len)) s = num_of_bytelist sl)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(dst,val len)) s =
               num_of_bytelist
                (list_of_seq
                  (\i. word_xor (EL i sl)
                                (EL (i MOD 64) (chacha20_kblock xs (i DIV 64))))
                  (val len)) /\
               (!i. i < 16
                    ==> read (memory :> bytes32(word_add st (word(4 * i)))) s =
                        chacha20_ctr xs ((val len + 63) DIV 64) i))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(dst,val len); memory :> bytes(st,64);
                      memory :> bytes(word_sub stackpointer (word 320),320)])`;;

let WIREGUARD_CHACHA_CRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_CHACHA_CRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
