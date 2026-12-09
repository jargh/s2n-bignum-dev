(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callbacks of the extensions of the ClientHello at the instance of the *)
(* chain for the summary S2N_KT_RS2 (s2n_chv2_kt_rs2_spec.ml): the leaves of *)
(* the statements of s2n_chv2_callbacks_spec.ml that mention the summary,    *)
(* with the witness R of the ghost extraction being S2N_KT_RS2, and the      *)
(* interface of the lift.                                                    *)
(*                                                                           *)
(*  S2N_CHV2_CBL0_RS2   the leaf 0: the receive callback of every type meets *)
(*                      the generalized contract with the summary RS2 and    *)
(*                      the error relation S2N_KT_ES (S2N_CHV2_CBL0 of       *)
(*                      s2n_chv2_callbacks_spec.ml for RS2);                 *)
(*  S2N_CHV2_CBL1_RS2   the leaf 1, the if_missing functions, whose          *)
(*                      statement has the reachable states of RS2;           *)
(*  S2N_CHV2_CBL13_RS2  the leaf 13, the callbacks of the key exchange of    *)
(*                      the suites, for the states that RS2 reaches;         *)
(*  S2N_HSL_CH_CB2      the interface of the lift (S2N_HSL_CH_CB of          *)
(*                      s2n_hsl_ch_ghosts_spec.ml for RS2): the 14 callback  *)
(*                      leaves of A79 with the witnesses of the summaries.   *)
(* The leaves 5 to 12 are S2N_KT_INST_KT2 of s2n_chv2_kt_inst_rs2_spec.ml,   *)
(* the leaves 2 to 4 (the regions of the if_missing functions) are those of  *)
(* s2n_chv2_callbacks_spec.ml, and the leaf 0 at the type 2 is the assumed   *)
(* lemma S2N_HVC of s2n_chv2_kt_inst_rs2_spec.ml.                            *)
(*                                                                           *)
(* THE GAP S2N_CHV2_GAP_APV (assumed, for the owner of the invariant) takes  *)
(* the place of S2N_CHV2_GAP_ACT of s2n_chv2_cbl_gaps_spec.ml, which the     *)
(* dumps of the image refute: before the first ClientHello the actual        *)
(* protocol version (conn + 163) is 0 and the server version (conn + 162)    *)
(* is 34. The callback of supported_versions processes the extension if the  *)
(* version in effect (the actual version if it is not 0, else the client or  *)
(* the server version by the mode) is above 33, and then sets the actual     *)
(* version to 34: with the mode of the server (s2n_srv_fields_in) and the    *)
(* server version 34 (s2n_int_fresh), it is enough that the actual version   *)
(* is 0 (first hello) or 34 (second hello, which s2n_int_fresh gives).       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_rs2_spec.ml";;

let S2N_CHV2_CBL0_RS2_STMT =
  s2n_hsl_ch_mk_lemma [] [el 0 s2n_kt_inst2_cb_leaves];;
let S2N_CHV2_CBL1_RS2_STMT =
  s2n_hsl_ch_mk_lemma [] [el 1 s2n_kt_inst2_cb_leaves];;
let S2N_CHV2_CBL13_RS2_STMT =
  s2n_hsl_ch_mk_lemma [] [el 13 s2n_kt_inst2_cb_leaves];;

(* the interface of the lift: the callback leaves as one conjunction (no     *)
(* witness is chosen, as for S2N_HSL_CH_CB_STMT)                             *)

let S2N_HSL_CH_CB2_STMT =
  s2n_hsl_ch_mk_lemma []
   [list_mk_exists(s2n_hsl_ch_chosen, list_mk_conj s2n_kt_inst2_cb_leaves)];;

(* the actual protocol version at the entry: not set yet, or TLS 1.3 *)

let () = ignore(layout "s2n_connection__actual_protocol_version");;

let S2N_CHV2_GAP_APV_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_elp_bytes_gcc13_O2 c0e s2n_connection__actual_protocol_version 1 =
     0 \/
     s2n_elp_bytes_gcc13_O2 c0e s2n_connection__actual_protocol_version 1 =
     34`];;

let () =
  if exists (fun t -> frees t <> [])
       [S2N_CHV2_CBL0_RS2_STMT; S2N_CHV2_CBL1_RS2_STMT;
        S2N_CHV2_CBL13_RS2_STMT; S2N_HSL_CH_CB2_STMT; S2N_CHV2_GAP_APV_STMT]
  then failwith "s2n_chv2_cbl_rs2: free variables in a statement";;

let S2N_CHV2_GAP_APV = let th = assume_spec S2N_CHV2_GAP_APV_STMT in
                       fun () -> th;;

let S2N_CHV2_CBL0_RS2 = let th = assume_spec S2N_CHV2_CBL0_RS2_STMT in
                        fun () -> th;;
let S2N_CHV2_CBL1_RS2 = let th = assume_spec S2N_CHV2_CBL1_RS2_STMT in
                        fun () -> th;;
let S2N_CHV2_CBL13_RS2 = let th = assume_spec S2N_CHV2_CBL13_RS2_STMT in
                         fun () -> th;;
let S2N_HSL_CH_CB2 = let th = assume_spec S2N_HSL_CH_CB2_STMT in
                     fun () -> th;;
