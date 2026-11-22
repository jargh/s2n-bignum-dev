(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* xchacha_init(chacha_state, key, nonce) of the kernel's                    *)
(* lib/crypto/chacha20poly1305.c in the image (a static function), as for    *)
(* AArch64: the 16 words at chacha_state become the ChaCha20 state           *)
(* (chacha20_state of common/rfc8439.ml) for the HChaCha20 subkey of the     *)
(* 32-byte key kb and the first 16 bytes of the 24-byte nonce nb, the        *)
(* counter 0 and the 12-byte nonce of XChaCha20 (four zero bytes and the     *)
(* last 8 bytes of nb), as in xchacha20_poly1305_encrypt of                  *)
(* common/rfc8439.ml. The state is first built for the key and the first 16  *)
(* bytes of the nonce and hchacha_block gives the subkey into a buffer on    *)
(* the stack, which is zeroed at the end, as is the buffer of the 16-byte    *)
(* nonce (memzero_explicit, with stores on x86-64).                          *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/gcc13_O2/hchacha_block_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem. The code and its callees use 264 bytes of stack. *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_XCHACHA_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st key nonce kb nb pc stackpointer returnaddress.
     LENGTH kb = 32 /\ LENGTH nb = 24 /\
     ALL (nonoverlapping (word_sub stackpointer (word 264),272))
         [(word pc,wireguard_size); (st,64); (key,32); (nonce,24)] /\
     ALL (nonoverlapping (st,64))
         [(word pc,wireguard_size); (key,32); (nonce,24)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + xchacha_init) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [st; key; nonce] s /\ (read DF s <=> F) /\
               read (memory :> bytes(key,32)) s = num_of_bytelist kb /\
               read (memory :> bytes(nonce,24)) s = num_of_bytelist nb)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               !i. i < 16
                   ==> read (memory :> bytes32(word_add st (word(4 * i)))) s =
                       chacha20_state (hchacha20 kb (SUB_LIST(0,16) nb)) 0
                                      (xchacha20_nonce nb) i)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(st,64);
                      memory :> bytes(word_sub stackpointer (word 264),
                                      264)])`;;

let WIREGUARD_XCHACHA_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_XCHACHA_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
