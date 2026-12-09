(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The static facts about the list of the extension types of the library at  *)
(* the entry state of the handler of the ClientHello (the facts that the     *)
(* closure of s2n_chv2_kt_spec.ml needs about the table of the types):       *)
(* the 20 types of list 0 have the fields of S2N_KT_EXTT (S2N_KT_STATIC_CH),  *)
(* and the slot of list 0 and the slots of its array point to their          *)
(* structures (S2N_KT_LIST_RELOC, the relocated slots of the loader). The    *)
(* lemma is a group of s2n_hsl_ch_ghosts_spec.ml in the same form (the       *)
(* invariant and the ghost equations of the entry state as antecedent); it   *)
(* is proved in s2n_hsl_ch_kt_proof.ml.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_types_spec.ml";;

let S2N_HSL_CH_KT_FACTS_STMT =
  s2n_hsl_ch_mk_lemma []
   [`S2N_KT_STATIC_CH (pc:num) (s:armstate)`;
    `S2N_KT_LIST_RELOC (pc:num) (s:armstate)`];;

let S2N_HSL_CH_KT_FACTS =
  let th = assume_spec S2N_HSL_CH_KT_FACTS_STMT in fun () -> th;;
