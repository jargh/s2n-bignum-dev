(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* wg_noise_set_static_identity_private_key(static_identity, private_key) of *)
(* the kernel's drivers/net/wireguard/noise.c in the image: for the struct   *)
(* noise_static_identity at sid (see                                         *)
(* noise_handshake_create_initiation_spec.ml, with the private key at 32),   *)
(* the private key becomes the 32 bytes at pk clamped (wg_clamp of           *)
(* common/wireguard.ml), the public key that of the bytes (if they are not   *)
(* zero) by curve25519_generate_public, and has_identity whether that        *)
(* worked (the bytes and the public key are not zero). The copy and the      *)
(* clamping are inlined. (As for AArch64; on x86-64 the result of            *)
(* curve25519_generate_public is the low byte of RAX, and since that needs   *)
(* it, the image must be at the address that it is linked for.)              *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/gcc13_O2/curve25519_generate_public_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contract for curve25519_generic.    *)
(* The code and its callees use 1672 bytes of stack.                         *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_SET_STATIC_IDENTITY_PRIVATE_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!sid pk sk cfn ea el ev pc stackpointer returnaddress.
     curve25519_generic_contract cfn ea el ev /\
     wireguard_linked pc /\ LENGTH sk = 32 /\
     PAIRWISE nonoverlapping
      [(word_sub stackpointer (word 1672),1680); (word pc,wireguard_size);
       (word(pc + wireguard_data),wireguard_data_size); (ea,el); (sid,112);
       (pk,32)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s =
                 word(pc + wg_noise_set_static_identity_private_key) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [sid; pk] s /\ (read DF s <=> F) /\
               read (memory :> bytes(pk,32)) s = num_of_bytelist sk /\
               read (memory :> bytes64(word(pc + got_curve25519_generic))) s =
                 cfn /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(word_add sid (word 32),32)) s =
                 num_of_bytelist(wg_clamp sk) /\
               read (memory :> bytes8(word_add sid (word 104))) s =
                 (if sk = wg_zero32 \/ wg_dh_pubkey sk = wg_zero32
                  then word 0 else word 1) /\
               (~(sk = wg_zero32)
                ==> read (memory :> bytes(sid,32)) s =
                    num_of_bytelist(wg_dh_pubkey sk)))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(sid,64);
                      memory :> bytes(word_add sid (word 104),1);
                      memory :> bytes(word_sub stackpointer (word 1672),
                                      1672)])`;;

let WIREGUARD_NOISE_SET_STATIC_IDENTITY_PRIVATE_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   WIREGUARD_NOISE_SET_STATIC_IDENTITY_PRIVATE_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
