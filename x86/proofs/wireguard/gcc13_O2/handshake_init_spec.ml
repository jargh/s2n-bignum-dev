(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* handshake_init(chaining_key, hash, remote_static) of the kernel's         *)
(* drivers/net/wireguard/noise.c, a static function that gcc has inlined in  *)
(* the AArch64 image but not in the x86-64 one: the 32 bytes at              *)
(* chaining_key become wg_ck0 and those at hash the hash of wg_h0 and the    *)
(* 32 bytes at remote_static (wg_mix_hash), from the copies of wg_ck0 and    *)
(* wg_h0 in the data of the image (handshake_init_chaining_key and           *)
(* handshake_init_hash, set up by wg_noise_init) and mix_hash, which it      *)
(* calls as a tail call.                                                     *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/gcc13_O2/mix_hash_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contracts for memset and memcpy as  *)
(* for mix_hash. The code and its callee use 504 bytes of stack.             *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ck hash rs rsb mset ea1 el1 ev1 mcpy ea2 el2 ev2 pc stackpointer
   returnaddress.
     memset_contract mset ea1 el1 ev1 /\ memcpy_contract mcpy ea2 el2 ev2 /\
     LENGTH rsb = 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 504),512))
         [(word pc,wireguard_size);
          (word(pc + wireguard_data),wireguard_data_size); (ck,32);
          (hash,32); (rs,32); (ea1,el1); (ea2,el2)] /\
     ALL (nonoverlapping (ck,32))
         [(word pc,wireguard_size);
          (word(pc + wireguard_data),wireguard_data_size); (hash,32);
          (rs,32); (ea1,el1); (ea2,el2)] /\
     ALL (nonoverlapping (hash,32))
         [(word pc,wireguard_size);
          (word(pc + wireguard_data),wireguard_data_size); (rs,32);
          (ea1,el1); (ea2,el2)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + handshake_init) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [ck; hash; rs] s /\ (read DF s <=> F) /\
               read (memory :>
                     bytes(word(pc + data_handshake_init_chaining_key),32)) s =
                 num_of_bytelist wg_ck0 /\
               read (memory :>
                     bytes(word(pc + data_handshake_init_hash),32)) s =
                 num_of_bytelist wg_h0 /\
               read (memory :> bytes(rs,32)) s = num_of_bytelist rsb /\
               read (memory :> bytes64(word(pc + got_memset))) s = mset /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcpy /\
               read (memory :> bytes(ea1,el1)) s = ev1 /\
               read (memory :> bytes(ea2,el2)) s = ev2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(ck,32)) s = num_of_bytelist wg_ck0 /\
               read (memory :> bytes(hash,32)) s =
                 num_of_bytelist(wg_mix_hash wg_h0 rsb))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(ck,32); memory :> bytes(hash,32);
                      memory :> bytes(word_sub stackpointer (word 504),504)])`;;

let WIREGUARD_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
