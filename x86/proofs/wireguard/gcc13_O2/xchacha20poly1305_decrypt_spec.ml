(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* xchacha20poly1305_decrypt(dst, src, src_len, ad, ad_len, nonce, key) of   *)
(* the kernel's lib/crypto/chacha20poly1305.c in the image, as for AArch64:  *)
(* the result is whether the WireGuard XAEAD decryption (wg_xaead_decrypt of *)
(* common/wireguard.ml: XChaCha20-Poly1305 with the 24-byte nonce at nonce)  *)
(* of the src_len bytes at src with the ad at ad and the 32-byte key at key  *)
(* succeeds, in which case the plaintext is written to dst. The ChaCha20     *)
(* state on the stack is zeroed (as a stack variable, with REP STOSQ on      *)
(* x86-64), built by xchacha_init and given to __chacha20poly1305_decrypt    *)
(* (chacha20poly1305_decrypt_inner here), which does not zero it, and nor    *)
(* does this function, unlike chacha20poly1305_decrypt: the state, with the  *)
(* HChaCha20 subkey, is left on the stack. The sizes are bounded as for it.  *)
(* On x86-64 the seventh argument, key, is on the stack, and the result is a *)
(* bool, of which only the low byte is given.                                *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/gcc13_O2/chacha20poly1305_decrypt_inner_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/xchacha_init_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contracts for memset and memcpy and *)
(* the data for the zero page. The code and its callees use at most 912      *)
(* bytes of stack, which must not contain the address 0. dst may be src;     *)
(* only its first src_len - 16 bytes are written, so they are all that must  *)
(* be separate from the other objects (and dst may be NULL if src_len is     *)
(* 16).                                                                      *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_XCHACHA20POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!dst src len ad adlen nonce key kb nb ct adb pob phb mset ea1 el1 ev1
   mcpy ea2 el2 ev2 pc stackpointer returnaddress.
     memset_contract mset ea1 el1 ev1 /\ memcpy_contract mcpy ea2 el2 ev2 /\
     wireguard_linked pc /\
     LENGTH kb = 32 /\ LENGTH nb = 24 /\
     LENGTH ct = val(len:int64) /\ LENGTH adb = val(adlen:int64) /\
     val len + 16 < 2 EXP 32 /\ val adlen + 16 < 2 EXP 32 /\
     nonoverlapping (word_sub stackpointer (word 912),920) (word 0,1) /\
     (dst = src \/ nonoverlapping (dst,val len - 16) (src,val len)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 912),920))
         [(word pc,wireguard_size); (word(pc + data_page_offset_base),8);
          (word(pc + data_phys_base),8);
          (wg_zero_page_va (word(pc + data_empty_zero_page)) pob phb,32);
          (key,32); (nonce,24); (dst,val len - 16); (src,val len);
          (ad,val adlen); (ea1,el1); (ea2,el2); (word(pc + got_memset),8);
          (word(pc + got_memcpy),8)] /\
     ALL (nonoverlapping (dst,val len - 16))
         [(word pc,wireguard_size); (ea1,el1); (word(pc + got_memset),8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + xchacha20poly1305_decrypt) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [dst; src; len; ad; adlen; nonce] s /\
               read (memory :> bytes64(word_add stackpointer (word 8))) s =
                 key /\
               (read DF s <=> F) /\
               read (memory :> bytes(key,32)) s = num_of_bytelist kb /\
               read (memory :> bytes(nonce,24)) s = num_of_bytelist nb /\
               read (memory :> bytes(src,val len)) s = num_of_bytelist ct /\
               read (memory :> bytes(ad,val adlen)) s = num_of_bytelist adb /\
               read (memory :> bytes64(word(pc + data_page_offset_base))) s =
                 pob /\
               read (memory :> bytes64(word(pc + data_phys_base))) s = phb /\
               read (memory :>
                     bytes(wg_zero_page_va (word(pc + data_empty_zero_page))
                                           pob phb,32)) s = 0 /\
               read (memory :> bytes64(word(pc + got_memset))) s = mset /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcpy /\
               read (memory :> bytes(ea1,el1)) s = ev1 /\
               read (memory :> bytes(ea2,el2)) s = ev2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               word_zx(C_RETURN s):byte =
                 (if wg_xaead_decrypt kb nb ct adb = NONE
                  then word 0 else word 1) /\
               (!p. wg_xaead_decrypt kb nb ct adb = SOME p
                    ==> read (memory :> bytes(dst,LENGTH p)) s =
                        num_of_bytelist p))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(dst,val len - 16);
                      memory :> bytes(word_sub stackpointer (word 912),912)])`;;

let WIREGUARD_XCHACHA20POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   WIREGUARD_XCHACHA20POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
