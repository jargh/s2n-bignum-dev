(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* wg_cookie_checker_init(checker, wg) of the kernel's                       *)
(* drivers/net/wireguard/cookie.c in the image: for the struct               *)
(* cookie_checker at checker (see cookie_validate_packet_spec.ml), the lock  *)
(* of the secret (at 104) is initialized (by __init_rwsem), the birthdate of *)
(* the secret (at 96) becomes the time (ktime_get_coarse_with_offset), the   *)
(* secret (at 0) 32 bytes from get_random_bytes, and the device (at 144) wg. *)
(* (As for AArch64.)                                                         *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contracts for the kernel functions  *)
(* (with their code and data in one region (ea,el)). The code and its        *)
(* callees use 4120 bytes of stack.                                          *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_COOKIE_CHECKER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!checker wg irw ktc grb ea el ev pc stackpointer returnaddress.
     init_rwsem_contract irw ea el ev /\
     ktime_get_coarse_with_offset_contract ktc ea el ev /\
     get_random_bytes_contract grb ea el ev /\
     PAIRWISE nonoverlapping
      [(word_sub stackpointer (word 4120),4128); (word pc,wireguard_size);
       (word(pc + wireguard_data),wireguard_data_size); (ea,el);
       (checker,152)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + wg_cookie_checker_init) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [checker; wg] s /\ (read DF s <=> F) /\
               read (memory :> bytes64(word(pc + got_init_rwsem))) s = irw /\
               read (memory :>
                     bytes64(word(pc + got_ktime_get_coarse_with_offset))) s =
                 ktc /\
               read (memory :> bytes64(word(pc + got_get_random_bytes))) s =
                 grb /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes64(word_add checker (word 144))) s = wg)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(checker,32);
                      memory :> bytes(word_add checker (word 96),56);
                      memory :> bytes(word_sub stackpointer (word 4120),
                                      4120)])`;;

let WIREGUARD_COOKIE_CHECKER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   WIREGUARD_COOKIE_CHECKER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
