(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* wg_cookie_checker_precompute_peer_keys(peer) of the kernel's              *)
(* drivers/net/wireguard/cookie.c in the image: the key for decrypting       *)
(* cookie replies (at 722) and the key of mac1 (at 754) of the latest cookie *)
(* of the peer (a struct wg_peer, whose struct cookie is at 680) become      *)
(* those of the remote static public key of its handshake (at 328):          *)
(* wg_cookie_key and wg_mac1_key of common/wireguard.ml, by precompute_key   *)
(* with the labels of cookie.c. (As for AArch64; on x86-64 the second        *)
(* precompute_key is a tail call, and the code gives the addresses of the    *)
(* labels as immediate operands, so the image must be at the address that   *)
(* it is linked for.)                                                        *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/gcc13_O2/rodata.ml";;
needs "x86/proofs/wireguard/gcc13_O2/precompute_key_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contracts for memset and memcpy.    *)
(* The code and its callees use 520 bytes of stack.                          *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_COOKIE_CHECKER_PRECOMPUTE_PEER_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!peer rspub mset ea1 el1 ev1 mcpy ea2 el2 ev2
   pc stackpointer returnaddress.
     memset_contract mset ea1 el1 ev1 /\ memcpy_contract mcpy ea2 el2 ev2 /\
     wireguard_linked pc /\ LENGTH rspub = 32 /\
     PAIRWISE nonoverlapping
      [(word_sub stackpointer (word 520),528); (word pc,wireguard_size);
       (word(pc + wireguard_data),wireguard_data_size);
       (ea1,el1); (ea2,el2); (word_add peer (word 328),32);
       (word_add peer (word 722),64)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s =
                 word(pc + wg_cookie_checker_precompute_peer_keys) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [peer] s /\ (read DF s <=> F) /\
               read (memory :> bytes(word_add peer (word 328),32)) s =
                 num_of_bytelist rspub /\
               read (memory :> bytes64(word(pc + got_memset))) s = mset /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcpy /\
               read (memory :> bytes(ea1,el1)) s = ev1 /\
               read (memory :> bytes(ea2,el2)) s = ev2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(word_add peer (word 722),32)) s =
                 num_of_bytelist(wg_cookie_key rspub) /\
               read (memory :> bytes(word_add peer (word 754),32)) s =
                 num_of_bytelist(wg_mac1_key rspub))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_add peer (word 722),64);
                      memory :> bytes(word_sub stackpointer (word 520),
                                      520)])`;;

let WIREGUARD_COOKIE_CHECKER_PRECOMPUTE_PEER_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   WIREGUARD_COOKIE_CHECKER_PRECOMPUTE_PEER_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
