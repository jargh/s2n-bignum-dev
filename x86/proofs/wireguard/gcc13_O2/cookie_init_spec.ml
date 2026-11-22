(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* wg_cookie_init(cookie) of the kernel's drivers/net/wireguard/cookie.c in  *)
(* the image: the struct cookie (152 bytes) at cookie (see                   *)
(* cookie_message_consume_spec.ml) is zeroed (by stores and REP STOSQ,      *)
(* which gcc inlines for memset on x86-64) and its lock (at 112)             *)
(* initialized (by __init_rwsem, called as a tail call), so its fields       *)
(* before the lock are zero. (As for AArch64.)                               *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contracts for the kernel functions  *)
(* (with their code and data in one region (ea,el)). The code and its        *)
(* callees use 4096 bytes of stack.                                          *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_COOKIE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!cookie irw ea el ev pc stackpointer returnaddress.
     init_rwsem_contract irw ea el ev /\
     PAIRWISE nonoverlapping
      [(word_sub stackpointer (word 4096),4104); (word pc,wireguard_size);
       (word(pc + wireguard_data),wireguard_data_size); (ea,el);
       (cookie,152)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + wg_cookie_init) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [cookie] s /\ (read DF s <=> F) /\
               read (memory :> bytes64(word(pc + got_init_rwsem))) s = irw /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(cookie,112)) s = 0)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(cookie,152);
                      memory :> bytes(word_sub stackpointer (word 4096),
                                      4096)])`;;

let WIREGUARD_COOKIE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_COOKIE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
