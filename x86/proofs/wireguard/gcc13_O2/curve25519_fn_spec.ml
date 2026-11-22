(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* curve25519(mypublic, secret, basepoint) of the kernel's                   *)
(* include/crypto/curve25519.h, of which gcc has made a function in the      *)
(* image (curve25519_fn in the layout): X25519 by curve25519_generic         *)
(* (through the PLT), and the result true exactly when the output is not the *)
(* zero point, compared by __crypto_memneq with the 32 zero bytes in         *)
(* .rodata, as for AArch64. On x86-64 the result, a bool, is only the low    *)
(* byte of RAX (set by setne; the rest is what __crypto_memneq returned),    *)
(* and the code gives the address of the zero point as an immediate operand, *)
(* so the image must be at the address that it is linked for.                *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/gcc13_O2/crypto_memneq_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contract for curve25519_generic at  *)
(* the address cfn in its GOT entry. The code and its callees use 1648 bytes *)
(* of stack.                                                                 *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_CURVE25519_FN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!out scalar point sb pb cfn ea3 el3 ev3 pc stackpointer returnaddress.
     curve25519_generic_contract cfn ea3 el3 ev3 /\
     wireguard_linked pc /\ LENGTH sb = 32 /\ LENGTH pb = 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 1648),1656))
         [(word pc,wireguard_size); (out,32); (scalar,32); (point,32);
          (ea3,el3); (word(pc + got_curve25519_generic),8)] /\
     ALL (nonoverlapping (out,32))
         [(word pc,wireguard_size); (scalar,32); (point,32); (ea3,el3);
          (word(pc + got_curve25519_generic),8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + curve25519_fn) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [out; scalar; point] s /\ (read DF s <=> F) /\
               read (memory :> bytes(scalar,32)) s = num_of_bytelist sb /\
               read (memory :> bytes(point,32)) s = num_of_bytelist pb /\
               read (memory :> bytes64(word(pc + got_curve25519_generic))) s =
                 cfn /\
               read (memory :> bytes(ea3,el3)) s = ev3)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(out,32)) s =
                 num_of_bytelist(wg_dh sb pb) /\
               word_zx(C_RETURN s):byte =
                 (if wg_dh sb pb = wg_zero32 then word 0 else word 1))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(out,32);
                      memory :> bytes(word_sub stackpointer (word 1648),
                                      1648)])`;;

let WIREGUARD_CURVE25519_FN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_CURVE25519_FN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
