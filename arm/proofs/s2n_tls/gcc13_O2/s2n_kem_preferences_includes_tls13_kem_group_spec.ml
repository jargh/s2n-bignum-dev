(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kem_preferences_includes_tls13_kem_group(kem_pref, iana) in the       *)
(* image: whether the KEM preferences at kem_pref (a struct                  *)
(* s2n_kem_preferences) include the hybrid TLS 1.3 key exchange group with   *)
(* the 16-bit IANA identifier iana. The result is 1 if kem_pref is not NULL  *)
(* and one of its cnt groups (the byte at                                    *)
(* s2n_kem_preferences__tls13_kem_group_count; the array of pointers groups  *)
(* at s2n_kem_preferences__tls13_kem_groups, whose entry j is the struct     *)
(* s2n_kem_group at g j) has the identifier iana (the 16-bit ids j at        *)
(* s2n_kem_group__iana_id), and 0 otherwise; the groups are searched in      *)
(* order and the search stops at the first match. Fields are read only       *)
(* through pointers that are not NULL, and only those of the groups up to    *)
(* the first match. The function uses no stack and writes no memory.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_kem_preferences_includes_tls13_kem_group";
   "s2n_kem_preferences__tls13_kem_group_count";
   "s2n_kem_preferences__tls13_kem_groups"; "s2n_kem_group__iana_id"];;

let S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!kem_pref iana cnt groups g ids pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_kem_preferences_includes_tls13_kem_group) /\
               read X30 s = returnaddress /\
               read X0 s = kem_pref /\ read (W1 :> bottom_16) s = iana /\
               (~(kem_pref = word 0)
                ==> read (memory :> bytes8(word_add kem_pref
                       (word s2n_kem_preferences__tls13_kem_group_count))) s =
                    cnt /\
                    read (memory :> bytes64(word_add kem_pref
                       (word s2n_kem_preferences__tls13_kem_groups))) s =
                    groups /\
                    (!j. j < val(cnt:byte)
                         ==> read (memory :> bytes64
                                    (word_add groups (word(8 * j)))) s =
                             g j /\
                             read (memory :> bytes16(word_add (g j)
                                    (word s2n_kem_group__iana_id))) s =
                             ids j)))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(kem_pref = word 0) /\
                   (?j. j < val cnt /\ ids j = (iana:int16))
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
