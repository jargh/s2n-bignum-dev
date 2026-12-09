(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The three facts about the connection at the entry of the handler of the   *)
(* ClientHello that the closure lemmas of s2n_chv2_kt_inst_spec.ml need and  *)
(* that the invariant does not state yet (GAPS of the invariant; assumed,    *)
(* to be discharged when the invariant has them). The lemma is a group of    *)
(* s2n_hsl_ch_ghosts_spec.ml in the same form (the invariant and the ghost   *)
(* equations of the entry state as antecedent):                              *)
(*                                                                           *)
(*  - the number of curves of the ECC preferences of the policy, when the    *)
(*    policy has them, is at most 4: the library writes the curve j of the   *)
(*    preferences to slot j of the four mutually supported curves, for each  *)
(*    curve that the client offers, without a test of j (the array of the    *)
(*    connection has 4 slots; the policies of the library have 2 or 3        *)
(*    curves);                                                               *)
(*  - the count of the signature schemes recorded in the connection (the     *)
(*    byte at 1412) is at most 128: the list of the connection holds at most *)
(*    128 entries (the loop over the extensions reads the count at the entry *)
(*    for the states before the callback of signature_algorithms);           *)
(*  - the server name of the connection ends with a 0 byte: its buffer of    *)
(*    256 bytes is zeroed when the connection is made and the callback of    *)
(*    server_name copies a name of at most 255 bytes, so that the last byte  *)
(*    (offset 2128 + 255 = 2383) is never written (the invariant only says   *)
(*    that some byte of the buffer is 0, MEM, which does not survive the     *)
(*    copy of a name over a prefix of the buffer).                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;

let S2N_KT_INST_GAPS_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~((eccp:int64) = word 0) ==> val(ecnt:byte) <= 4`;
    `s2n_elp_bytes_gcc13_O2 (c0e:num) 1412 1 <= 128`;
    `s2n_elp_bytes_gcc13_O2 (c0e:num) 2383 1 = 0`];;

let () =
  if frees S2N_KT_INST_GAPS_STMT <> []
  then failwith "s2n_chv2_kt_inst_gaps: free variables in the statement";;

let S2N_KT_INST_GAPS =
  let th = assume_spec S2N_KT_INST_GAPS_STMT in fun () -> th;;
