(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The copy of blake2s(out, in, key, outlen, inlen, keylen) (the inline      *)
(* function of the kernel's include/crypto/blake2s.h) that gcc made for      *)
(* drivers/net/wireguard/cookie.c, blake2s.constprop.0 (the label            *)
(* blake2s_constprop_0_2 here), with outlen = 16 and the arguments (out, in, *)
(* key, inlen, keylen): the 16 bytes at out become the keyed BLAKE2s of RFC  *)
(* 7693 (blake2s in common/rfc7693.ml) of the inlen bytes at in with the     *)
(* keylen bytes at key. The state is on the stack, zeroed at entry (as a     *)
(* stack variable) and by blake2s_final.                                     *)
(*                                                                           *)
(* Both callers (compute_mac1 and compute_mac2) pass keylen 32 or 16, and   *)
(* on x86-64 gcc has used that: it copies the key to the buffer with an      *)
(* inline loop of 8-byte moves and a last 8-byte move ending at the end of   *)
(* the key, which are only right for 8 <= keylen <= 32 (a shorter key would  *)
(* be read from before its start and written partly over the flags f of the  *)
(* state). The theorem is for the two lengths that the callers pass, as the  *)
(* code is straight-line for each of them (AArch64 calls memcpy, and its     *)
(* theorem is for any 0 < keylen <= 32). (Otherwise as for AArch64.)         *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/structs.ml";;
needs "x86/proofs/wireguard/gcc13_O2/blake2s_update_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/blake2s_final_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contracts for memset and memcpy.    *)
(* The code and its callees use 504 bytes of stack.                          *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_BLAKE2S_CONSTPROP_0_2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!out inp key inlen keylen kb m mset ea1 el1 ev1 mcpy ea2 el2 ev2
   pc stackpointer returnaddress.
     memset_contract mset ea1 el1 ev1 /\ memcpy_contract mcpy ea2 el2 ev2 /\
     LENGTH kb = val(keylen:int64) /\ (val keylen = 16 \/ val keylen = 32) /\
     LENGTH m = val(inlen:int64) /\ val inlen + 64 < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 504),512))
         [(word pc,wireguard_size); (out,16); (inp,val inlen);
          (key,val keylen); (ea1,el1); (ea2,el2);
          (word(pc + got_memset),8); (word(pc + got_memcpy),8)] /\
     ALL (nonoverlapping (out,16))
         [(word pc,wireguard_size); (ea1,el1); (ea2,el2);
          (word(pc + got_memset),8); (word(pc + got_memcpy),8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + blake2s_constprop_0_2) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; inp; key; inlen; keylen] s /\
               (read DF s <=> F) /\
               read (memory :> bytes(key,val keylen)) s = num_of_bytelist kb /\
               read (memory :> bytes(inp,val inlen)) s = num_of_bytelist m /\
               read (memory :> bytes64(word(pc + got_memset))) s = mset /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcpy /\
               read (memory :> bytes(ea1,el1)) s = ev1 /\
               read (memory :> bytes(ea2,el2)) s = ev2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(out,16)) s =
                 num_of_bytelist(blake2s kb 16 m))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(out,16);
                      memory :> bytes(word_sub stackpointer (word 504),
                                      504)])`;;

let WIREGUARD_BLAKE2S_CONSTPROP_0_2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   WIREGUARD_BLAKE2S_CONSTPROP_0_2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
