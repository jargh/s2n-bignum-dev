(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callbacks of the extensions of the ClientHello at the instance of the *)
(* chain: the leaves of the hypothesis A79 of the statements of the chain    *)
(* about the callbacks (S2N_HSL_CH_CB of s2n_hsl_ch_ghosts_spec.ml: the      *)
(* leaves 0 to 4 and 13 of its list of callback leaves; the leaves 5 to 12   *)
(* are the K/T lemma of s2n_chv2_kt_inst_spec.ml), each as a lemma of its    *)
(* own with the invariant and the ghost equations of the entry of the        *)
(* handler as antecedent (the form of the groups of the ghost extraction).   *)
(*                                                                           *)
(*  S2N_CHV2_CBL0   for every call of the loop over the 20 extensions that   *)
(*                  the loop can reach (the relations of the summaries of    *)
(*                  s2n_chv2_kt_spec.ml) with the extension present in the   *)
(*                  hello, the receive callback of the type meets the        *)
(*                  generalized contract of the receive callbacks            *)
(*                  (s2n_extension_recv_gen_spec.ml) with the summary and    *)
(*                  the error relation of the type, at the allocator model   *)
(*                  with the connection, the configuration and the message   *)
(*                  carved out and the configuration as second region;       *)
(*  S2N_CHV2_CBL1   the same for the if_missing function of the type when    *)
(*                  the extension is missing, with the generalized contract  *)
(*                  of s2n_extension_is_missing_gcontract_spec.ml, the       *)
(*                  region and the outcome of S2N_KT_WO, S2N_KT_WL,          *)
(*                  S2N_KT_MB, S2N_KT_MW and S2N_KT_MERR;                    *)
(*  S2N_CHV2_CBL2-4 the regions of the if_missing functions lie in the       *)
(*                  connection and apart from the bitmaps of the extensions  *)
(*                  received (conn + 80 to 88) and from the table of the     *)
(*                  parsed extensions (conn + 2808 to 3511);                 *)
(*  S2N_CHV2_CBL13  for every state that the loop reaches, the callbacks of  *)
(*                  the key exchange of the suites of the policy (is the     *)
(*                  suite supported by the connection, configure the         *)
(*                  connection) meet their contracts at the connection of    *)
(*                  that state with the key share selection applied.         *)
(* They are assumed here and proved in s2n_chv2_callbacks_proof.ml; the      *)
(* lemma S2N_HSL_CH_CB that the lift uses follows from them and from the K/T *)
(* lemma (S2N_KT_INST_KT).                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_spec.ml";;

let () =
  if length s2n_hsl_ch_cb_leaves <> 14
  then failwith "s2n_chv2_callbacks: the number of the callback leaves \
                 changed";;

let S2N_CHV2_CBL_STMTS =
  map (fun k -> s2n_hsl_ch_mk_lemma [] [el k s2n_hsl_ch_cb_leaves])
      [0; 1; 2; 3; 4; 13];;

let () =
  if exists (fun t -> frees t <> []) S2N_CHV2_CBL_STMTS
  then failwith "s2n_chv2_callbacks: free variables in a statement";;

let S2N_CHV2_CBL0_STMT = el 0 S2N_CHV2_CBL_STMTS;;
let S2N_CHV2_CBL1_STMT = el 1 S2N_CHV2_CBL_STMTS;;
let S2N_CHV2_CBL2_STMT = el 2 S2N_CHV2_CBL_STMTS;;
let S2N_CHV2_CBL3_STMT = el 3 S2N_CHV2_CBL_STMTS;;
let S2N_CHV2_CBL4_STMT = el 4 S2N_CHV2_CBL_STMTS;;
let S2N_CHV2_CBL13_STMT = el 5 S2N_CHV2_CBL_STMTS;;

(* retired: the leaf 0 of the old summary is proved no more (the variant     *)
(* RS2 has its own, S2N_CHV2_CBL0_RS2 of s2n_chv2_cbl_rs2_spec.ml)           *)
let S2N_CHV2_CBL0 : unit -> thm =
  fun () -> failwith "S2N_CHV2_CBL0: retired";;
let S2N_CHV2_CBL1 = let th = assume_spec S2N_CHV2_CBL1_STMT in
                    fun () -> th;;
let S2N_CHV2_CBL2 = let th = assume_spec S2N_CHV2_CBL2_STMT in
                    fun () -> th;;
let S2N_CHV2_CBL3 = let th = assume_spec S2N_CHV2_CBL3_STMT in
                    fun () -> th;;
let S2N_CHV2_CBL4 = let th = assume_spec S2N_CHV2_CBL4_STMT in
                    fun () -> th;;
let S2N_CHV2_CBL13 = let th = assume_spec S2N_CHV2_CBL13_STMT in
                     fun () -> th;;
