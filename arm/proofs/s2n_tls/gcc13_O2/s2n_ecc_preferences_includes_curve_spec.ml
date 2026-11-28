(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_preferences_includes_curve(prefs, iana) in the image: whether the *)
(* struct s2n_ecc_preferences at prefs (the 8-bit count cnt at 0 and the     *)
(* pointer curves to an array of cnt pointers to struct s2n_ecc_named_curve  *)
(* at 8) has a curve whose 16-bit IANA code (the first field of the curve)   *)
(* is the 16-bit iana (the low half of w1). With cv i the pointer of index i *)
(* of the array and ids i the code of that curve, the result is 1 (true) if  *)
(* prefs is not NULL and ids i = iana for some i < cnt, and 0 otherwise (a   *)
(* NULL prefs or an empty array give 0). The curves are compared in order,   *)
(* and the search stops at the first match, so only the entries up to it are *)
(* read; the statement gives them all. The function uses no stack and       *)
(* writes no memory.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

(* ------------------------------------------------------------------------- *)
(* The IANA code of a curve, the first field of the struct                   *)
(* s2n_ecc_named_curve, which offsets.ml does not have (from gen_offsets.py  *)
(* with the structure added); the fields of the preferences that the         *)
(* statement gives without offset are at 0.                                  *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_ecc_named_curve__iana_id",0;
  "s2n_ecc_named_curve__iana_id_size",2];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecc_preferences_includes_curve"; "s2n_ecc_preferences__count";
   "s2n_ecc_preferences__ecc_curves"];;

let () = assert (layout "s2n_ecc_preferences__count" = 0 &&
                 layout "s2n_ecc_named_curve__iana_id" = 0);;

let S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!prefs iana cnt curves cv ids pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_preferences_includes_curve) /\
               read X30 s = returnaddress /\
               read X0 s = prefs /\ read (W1 :> bottom_16) s = iana /\
               (~(prefs = word 0)
                ==> read (memory :> bytes8 prefs) s = cnt /\
                    read (memory :> bytes64(word_add prefs
                           (word s2n_ecc_preferences__ecc_curves))) s =
                    curves /\
                    (!i. i < val cnt
                         ==> read (memory :> bytes64
                                    (word_add curves (word(8 * i)))) s =
                             cv i /\
                             read (memory :> bytes16(cv i)) s = ids i)))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(prefs = word 0) /\
                   (?i. i < val cnt /\ ids i = (iana:int16))
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
