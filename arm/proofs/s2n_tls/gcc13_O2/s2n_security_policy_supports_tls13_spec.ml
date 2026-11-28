(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_security_policy_supports_tls13(policy) in the image: whether the      *)
(* struct s2n_security_policy at policy allows TLS 1.3. For a NULL policy    *)
(* the result is 0 (false). Otherwise the table                              *)
(* data_security_policy_selection of the named policies (in the writable     *)
(* data; entries of 24 bytes, struct s2n_security_policy_selection: the      *)
(* pointer to the version string at 0, the pointer to the policy at 8 and   *)
(* the byte of flags at 16, whose bit 2 is supports_tls13) is searched, in   *)
(* order up to the first entry with a NULL version (the index n; the loaded  *)
(* library has 216 named entries and a NULL one after them), for an entry    *)
(* with the policy pointer policy: for the first such entry, the result is   *)
(* its flag supports_tls13. A policy that is not in the table is examined    *)
(* instead: the result is 1 (true) if its cipher preferences cp (the pointer *)
(* at s2n_security_policy__cipher_preferences) are not NULL and one of the   *)
(* cnt suites of cp (the 16-bit count at 0 and the pointer to the array of   *)
(* pointers to struct s2n_cipher_suite at 8) has a minimum required TLS      *)
(* version above TLS 1.2 (the byte mrv j at                                  *)
(* s2n_cipher_suite__minimum_required_tls_version above S2N_TLS12, 33),      *)
(* and 0 otherwise. The result is s2n_sps_supports_tls13_gcc13_O2 below. The *)
(* function uses no stack and writes no memory. The statement gives the      *)
(* table by its fields (ver i, pol i and fl i for the entry i) and does not  *)
(* assume the contents of the loaded library, which s2n-tls may change at    *)
(* its initialisation (the flags).                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of the struct s2n_security_policy_selection, which offsets.ml  *)
(* does not have (from gen_offsets.py with the structure added).             *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_security_policy_selection_size",24;
  "s2n_security_policy_selection__version",0;
  "s2n_security_policy_selection__version_size",8;
  "s2n_security_policy_selection__security_policy",8;
  "s2n_security_policy_selection__security_policy_size",8;
  "s2n_security_policy_selection__ecc_extension_required",16;
  "s2n_security_policy_selection__ecc_extension_required_bit",0;
  "s2n_security_policy_selection__pq_kem_extension_required",16;
  "s2n_security_policy_selection__pq_kem_extension_required_bit",1;
  "s2n_security_policy_selection__supports_tls13",16;
  "s2n_security_policy_selection__supports_tls13_bit",2];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_security_policy_supports_tls13"; "data_security_policy_selection";
   "s2n_security_policy__cipher_preferences";
   "s2n_cipher_preferences__count"; "s2n_cipher_preferences__suites";
   "s2n_cipher_suite__minimum_required_tls_version"; "S2N_TLS12"];;

let () = assert (layout "s2n_cipher_preferences__count" = 0);;

(* A shorter name for the offset of the minimum version of a suite          *)

install_layout
 ["s2n_sps_min_version",
  layout "s2n_cipher_suite__minimum_required_tls_version"];;

(* ------------------------------------------------------------------------- *)
(* The result, from the policy, the n named entries of the table (pol i and  *)
(* fl i) and, for a policy not in the table, its cipher preferences cp and   *)
(* the minimum versions mrv j of their cnt suites.                           *)
(* ------------------------------------------------------------------------- *)

let s2n_sps_supports_tls13_gcc13_O2 = new_definition
 `s2n_sps_supports_tls13_gcc13_O2 (policy:int64) (n:num) (pol:num->int64)
     (fl:num->byte) (cp:int64) (cnt:int16) (mrv:num->byte) =
    if policy = word 0 then F
    else if ?i. i < n /\ pol i = policy
    then bit 2 (fl(minimal i. i < n /\ pol i = policy))
    else ~(cp = word 0) /\
         ?j. j < val cnt /\ S2N_TLS12 < val(mrv j)`;;

let S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!policy n ver pol fl cp cnt suites cs mrv pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     ver n = word 0 /\ (!i. i < n ==> ~(ver i = word 0))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_security_policy_supports_tls13) /\
               read X30 s = returnaddress /\
               read X0 s = policy /\
               (!i. i <= n
                    ==> read (memory :> bytes64
                          (word(pc + data_security_policy_selection +
                                24 * i))) s = ver i) /\
               (!i. i < n
                    ==> read (memory :> bytes64
                          (word(pc + data_security_policy_selection +
                                24 * i + 8))) s = pol i /\
                        read (memory :> bytes8
                          (word(pc + data_security_policy_selection +
                                24 * i + 16))) s = fl i) /\
               (~(policy = word 0)
                ==> read (memory :> bytes64(word_add policy
                       (word s2n_security_policy__cipher_preferences))) s =
                    cp /\
                    (~(cp = word 0)
                     ==> read (memory :> bytes16 cp) s = cnt /\
                         read (memory :> bytes64(word_add cp
                                (word s2n_cipher_preferences__suites))) s =
                         suites /\
                         (!j. j < val cnt
                              ==> read (memory :> bytes64
                                         (word_add suites (word(8 * j)))) s =
                                  cs j /\
                                  read (memory :> bytes8(word_add (cs j)
                                         (word s2n_sps_min_version))) s =
                                  mrv j))))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if s2n_sps_supports_tls13_gcc13_O2 policy n pol fl cp cnt mrv
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
