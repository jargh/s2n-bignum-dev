(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ         *)
(* DRIVER: fewer than five bytes of the record header (S2N_RRS_RDF_N5 of     *)
(* s2n_rrs_rdf_spec.ml), split by the error that the callee reports:         *)
(*  - S2N_RRS_RDF_N5F: the connection was closed or the callback failed (the *)
(*    error is not of the blocked type): the failed outcome of s2n_rio_rdf;  *)
(*  - S2N_RRS_RDF_N5B: the callback blocked (S2N_ERR_IO_BLOCKED): the        *)
(*    blocked outcome, with the head invariant at the state after the call   *)
(*    for the ghost state of the bytes read.                                 *)
(* The statements have the hypotheses of S2N_RRS_RDF_N5 and the case of the  *)
(* error; S2N_RRS_RDF_N5 follows from the two.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_spec.ml";;

let rrs_n5_vars,rrs_n5_body = strip_forall S2N_RRS_RDF_N5_STMT;;
let rrs_n5_ante,rrs_n5_ex = dest_imp rrs_n5_body;;

let rrs_n5_blk =
 `read (memory :> bytes32 (word_add (tlsb:int64) (word 32))) (s':armstate) =
  word 201326592:int32`;;

(* the hypotheses are a chain of items (some of them conjunctions): add an  *)
(* item at the end of the chain                                              *)

let rec rrs_n5_chain t =
  if is_conj t then lhand t :: rrs_n5_chain (rand t) else [t];;

let rrs_n5_stmt (extra:term) =
  list_mk_forall(rrs_n5_vars,
    mk_imp(list_mk_conj(rrs_n5_chain rrs_n5_ante @ [extra]),rrs_n5_ex));;

let S2N_RRS_RDF_N5F_STMT = rrs_n5_stmt (mk_neg rrs_n5_blk);;
let S2N_RRS_RDF_N5B_STMT = rrs_n5_stmt rrs_n5_blk;;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then failwith ("s2n_rrs_rdf_n5_spec: frees in " ^ n))
  ["RDF_N5F",S2N_RRS_RDF_N5F_STMT; "RDF_N5B",S2N_RRS_RDF_N5B_STMT];;

let S2N_RRS_RDF_N5B = assume_spec S2N_RRS_RDF_N5B_STMT;;
