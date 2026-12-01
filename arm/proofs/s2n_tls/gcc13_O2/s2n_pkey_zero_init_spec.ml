(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_pkey_zero_init(pkey) in the image: the 48 bytes of the struct         *)
(* s2n_pkey at pkey (the AWS-LC key at s2n_pkey__pkey and the five function  *)
(* pointers after it, whose layout s2n_pkey_evp_size_spec.ml installs)       *)
(* become 0, and the result is 0. The code does not test pkey. It uses no    *)
(* stack.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_size_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_pkey_zero_init"; "s2n_pkey__pkey"; "s2n_pkey__decrypt";
   "s2n_pkey__decrypt_size"];;

let () = assert (layout "s2n_pkey__pkey" = 0 &&
                 layout "s2n_pkey__decrypt" +
                 layout "s2n_pkey__decrypt_size" = 48);;

let S2N_PKEY_ZERO_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pkey pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     nonoverlapping (pkey,48) (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_pkey_zero_init) /\
               read X30 s = returnaddress /\
               read X0 s = pkey)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(pkey,48)) s = 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(pkey,48)])`;;

let S2N_PKEY_ZERO_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PKEY_ZERO_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
