(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_kem_group_is_available(kem_group) in the image: whether the hybrid   *)
(* key exchange group (struct s2n_kem_group: a curve and a KEM) at kem_group *)
(* can be used. The result is 1 (true) if kem_group is not NULL, its curve   *)
(* and its KEM (the pointers at s2n_kem_group__curve and s2n_kem_group__kem) *)
(* are not NULL and the 32-bit kem_nid of the KEM (at s2n_kem__kem_nid in    *)
(* the struct s2n_kem) is not 0 (the libcrypto's identifier of the KEM, 0    *)
(* if it has none), and 0 (false) otherwise. The code asks                   *)
(* s2n_libcrypto_supports_evp_kem for a KEM with an identifier, and          *)
(* s2n_is_evp_apis_supported for a group whose curve is x25519 (its address  *)
(* is read from a relocated GOT slot); both return 1 in this build, so that  *)
(* they do not change the result. Fields are read only through pointers      *)
(* found not NULL. The function uses 32 bytes of stack for its frame and     *)
(* writes no other memory.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_libcrypto_supports_evp_kem_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_evp_apis_supported_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Names that layout.ml and offsets.ml do not have: the fields of the        *)
(* structs s2n_kem_group and s2n_kem that the function reads (their offsets  *)
(* in this build, from the debug information of a probe compiled as         *)
(* s2n_tls/gen_offsets.py does), and the GOT slot that holds the address of  *)
(* s2n_ecc_curve_x25519 (the dynamic relocation R_AARCH64_RELATIVE at        *)
(* 0xffe38 with the addend data_s2n_ecc_curve_x25519; layout.ml names only   *)
(* the slots of external symbols).                                           *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_kem_group__iana_id",8; "s2n_kem_group__curve",16;
  "s2n_kem_group__kem",24; "s2n_kem__kem_nid",8;
  "got_s2n_ecc_curve_x25519",0xffe38];;

let S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!kem_group curve kem nid pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_s2n_ecc_curve_x25519),8] /\
     (~(kem_group = word 0)
      ==> nonoverlapping (word_add kem_group (word s2n_kem_group__curve),16)
                         (word_sub stackpointer (word 32),32) /\
          (~(curve = word 0) /\ ~(kem = word 0)
           ==> nonoverlapping (word_add kem (word s2n_kem__kem_nid),4)
                              (word_sub stackpointer (word 32),32)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_group_is_available) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = kem_group /\
               read (memory :> bytes64(word(pc + got_s2n_ecc_curve_x25519)))
                    s = word(pc + data_s2n_ecc_curve_x25519) /\
               (~(kem_group = word 0)
                ==> read (memory :> bytes64(word_add kem_group
                           (word s2n_kem_group__curve))) s = curve /\
                    read (memory :> bytes64(word_add kem_group
                           (word s2n_kem_group__kem))) s = kem /\
                    (~(curve = word 0) /\ ~(kem = word 0)
                     ==> read (memory :> bytes32(word_add kem
                                (word s2n_kem__kem_nid))) s = nid)))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(kem_group = word 0) /\ ~(curve = word 0) /\
                   ~(kem = word 0) /\ ~(nid = word 0)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
