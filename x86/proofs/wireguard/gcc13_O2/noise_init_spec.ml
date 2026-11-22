(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* wg_noise_init() of the kernel's drivers/net/wireguard/noise.c in the      *)
(* image, run once when the module is loaded: it computes the initial        *)
(* chaining key and hash of the handshake into handshake_init_chaining_key   *)
(* and handshake_init_hash in the data of the image, which are wg_ck0 and    *)
(* wg_h0 of common/wireguard.ml (the hash of the construction, and the hash  *)
(* of that and the identifier), as the theorems for the handshake messages   *)
(* assume. The first is by blake2s.constprop.0 (blake2s_constprop_0_1), the  *)
(* second by blake2s_init (inlined), blake2s_update and blake2s_final, with  *)
(* the state on the stack (zeroed at entry, as a stack variable, and by      *)
(* blake2s_final). (As for AArch64; on x86-64 the code gives the addresses   *)
(* of the data as immediate operands, so the image must be at the address    *)
(* that it is linked for.)                                                   *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/contracts.ml";;
needs "x86/proofs/wireguard/structs.ml";;
needs "x86/proofs/wireguard/gcc13_O2/blake2s_constprop_0_1_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, assuming the contracts for memset and memcpy     *)
(* (with their code and data in one region (ea,el)). The code and its        *)
(* callees use 616 bytes of stack.                                           *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!mset mcpy ea el ev pc stackpointer returnaddress.
     memset_contract mset ea el ev /\ memcpy_contract mcpy ea el ev /\
     wireguard_linked pc /\
     PAIRWISE nonoverlapping
      [(word_sub stackpointer (word 616),624); (word pc,wireguard_size);
       (word(pc + wireguard_data),wireguard_data_size); (ea,el)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) wireguard_gcc13_O2_mc /\
               read RIP s = word(pc + wg_noise_init) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               (read DF s <=> F) /\
               read (memory :> bytes64(word(pc + got_memset))) s = mset /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcpy /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :>
                     bytes(word(pc + data_handshake_init_chaining_key),32)) s =
                 num_of_bytelist wg_ck0 /\
               read (memory :>
                     bytes(word(pc + data_handshake_init_hash),32)) s =
                 num_of_bytelist wg_h0)
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :>
                        bytes(word(pc + data_handshake_init_chaining_key),32);
                      memory :> bytes(word(pc + data_handshake_init_hash),32);
                      memory :> bytes(word_sub stackpointer (word 616),
                                      616)])`;;

let WIREGUARD_NOISE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec WIREGUARD_NOISE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
