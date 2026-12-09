(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statement of s2n_iow_flush_fair_spec.ml (the fair variant of the      *)
(* statement of s2n_flush for a connection with no pending warning alert:    *)
(* read its header) with one more conjunct in its failed outcome: the        *)
(* counter wire_bytes_out of the connection (the 64-bit word at              *)
(* s2n_connection__wire_bytes_out) is the old one wbo plus the number m of   *)
(* bytes sent before the failure (the code adds the count of each            *)
(* successful send to it before the next send, and a failed send leaves it   *)
(* alone). The committed statements say nothing of the counter after a       *)
(* failure; the invariant of the drivers (s2n_int_misc) ties it to the       *)
(* bytes sent, which s2n_imw_flush_lift_spec.ml needs. The statement is made *)
(* from that of s2n_iow_flush_fair_spec.ml by adding the conjunct after      *)
(* m < LENGTH p, as there (S2N_IWF_FLUSH_FAIR_WB_STMT of                     *)
(* s2n_imw_flush_lift_spec.ml is the same term). The proof                   *)
(* (s2n_iow_flush_fair_proof.ml) is that of this statement, and the          *)
(* statement of s2n_iow_flush_fair_spec.ml follows from it.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_fair_spec.ml";;

let () = ignore(layout "s2n_connection__wire_bytes_out");;

let S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_sfv_rep
   [`m < LENGTH (p:byte list)`,
    `m < LENGTH (p:byte list) /\
     read (memory :> bytes64
            (word_add conn (word s2n_connection__wire_bytes_out))) s =
     word_add wbo (word m)`]
   S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees
      S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> [] ||
     S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
     S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
  then failwith "S2N_IOW_FLUSH_FAIR_WB_..._STMT";;

let S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
