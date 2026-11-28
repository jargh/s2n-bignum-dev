(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_find_version_from_security_policy(policy) in the image: the name      *)
(* (version string) of the named security policy whose struct                *)
(* s2n_security_policy is at policy, a pointer to a string. The table        *)
(* data_security_policy_selection of the named policies (in the writable     *)
(* data; entries of 24 bytes, struct s2n_security_policy_selection, named in *)
(* s2n_security_policy_supports_tls13_spec.ml: the pointer to the version    *)
(* string at 0 and the pointer to the policy at 8) is searched in order, up  *)
(* to the first entry with a NULL version (the index n; the loaded library   *)
(* has 216 named entries and a NULL one after them), for an entry whose      *)
(* policy pointer is policy: the result is the version string of the first   *)
(* such entry, and otherwise the address of the static string "unknown" of   *)
(* the image (named rodata_string_unknown below); this is                    *)
(* s2n_fvsp_version_gcc13_O2 below. The pointer policy is only compared, not *)
(* read (so it may be NULL). The statement gives the table by its fields     *)
(* (ver i and pol i for the entry i), as for                                 *)
(* s2n_security_policy_supports_tls13. The function uses no stack and writes *)
(* no memory.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_security_policy_supports_tls13_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The address of the string "unknown" (the bytes 75 6e 6b 6e 6f 77 6e 00)   *)
(* in the read-only data, which has no symbol.                               *)
(* ------------------------------------------------------------------------- *)

install_layout ["rodata_string_unknown",0xc3930];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_find_version_from_security_policy";
   "data_security_policy_selection";
   "s2n_security_policy_selection__version";
   "s2n_security_policy_selection__security_policy"];;

let () = assert (layout "s2n_security_policy_selection__version" = 0 &&
                 layout "s2n_security_policy_selection__security_policy" = 8 &&
                 layout "s2n_security_policy_selection_size" = 24);;

(* ------------------------------------------------------------------------- *)
(* The result, from the policy and the n named entries of the table (ver i   *)
(* and pol i).                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_fvsp_version_gcc13_O2 = new_definition
 `s2n_fvsp_version_gcc13_O2 (pc:num) (n:num) (ver:num->int64)
     (pol:num->int64) (policy:int64) =
    if ?i. i < n /\ pol i = policy
    then ver(minimal i. i < n /\ pol i = policy)
    else word(pc + rodata_string_unknown)`;;

let S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!policy n ver pol pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     ver n = word 0 /\ (!i. i < n ==> ~(ver i = word 0))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_find_version_from_security_policy) /\
               read X30 s = returnaddress /\
               read X0 s = policy /\
               (!i. i <= n
                    ==> read (memory :> bytes64
                          (word(pc + data_security_policy_selection +
                                24 * i))) s = ver i) /\
               (!i. i < n
                    ==> read (memory :> bytes64
                          (word(pc + data_security_policy_selection +
                                24 * i + 8))) s = pol i))
          (\s. read PC s = returnaddress /\
               read X0 s = s2n_fvsp_version_gcc13_O2 pc n ver pol policy)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
