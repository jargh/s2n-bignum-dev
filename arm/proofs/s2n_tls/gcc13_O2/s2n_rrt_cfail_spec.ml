(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the two cases of the outcome *)
(* in which the record is complete and the call fails (S2N_RRT_RDF_CFAIL of  *)
(* s2n_rrt_outcomes_spec.ml).                                                *)
(*                                                                           *)
(* The postcondition of the callee for the complete record has two           *)
(* disjuncts: the early failure (the record does not parse: the callee       *)
(* returns -1 and applies the error blinding) and the opened record (the     *)
(* relation of the open, and then a success or a failure after it). Each     *)
(* case is a statement of its own, with the case as the first premise:       *)
(*  - S2N_RRT_RDF_CFAIL_D1: the early failure;                               *)
(*  - S2N_RRT_RDF_CFAIL_D2: the failure after the open (the premise is the   *)
(*    negation of the early failure).                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_outcomes_spec.ml";;

(* the disjunction of the postcondition: the early failure or the open *)

let rrt_cf_dd : term =
  let rec find_dd (t:term) : term =
    match t with
      Comb(Comb(Const("\\/",_),_),b) when is_exists b -> t
    | Comb(l,r) -> (try find_dd l with Failure _ -> find_dd r)
    | Abs(_,b) -> find_dd b
    | _ -> failwith "rrt_cf_dd" in
  find_dd rrt_b4;;

let rrt_cf_d1 : term = lhand rrt_cf_dd;;
let rrt_cf_d2 : term = rand rrt_cf_dd;;

let rrt_cf_stmt (dc:term) : term =
  let (vars,body) = strip_forall S2N_RRT_RDF_CFAIL_STMT in
  let (ante,concl) = dest_imp body in
  list_mk_forall(vars,mk_imp(mk_conj(dc,ante),concl));;

let S2N_RRT_RDF_CFAIL_D1_STMT = rrt_cf_stmt rrt_cf_d1;;
let S2N_RRT_RDF_CFAIL_D2_STMT = rrt_cf_stmt (mk_neg rrt_cf_d1);;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then failwith ("s2n_rrt_cfail_spec: frees in " ^ n))
  ["CFAIL_D1",S2N_RRT_RDF_CFAIL_D1_STMT;
   "CFAIL_D2",S2N_RRT_RDF_CFAIL_D2_STMT];;

let S2N_RRT_RDF_CFAIL_D1 = assume_spec S2N_RRT_RDF_CFAIL_D1_STMT;;
let S2N_RRT_RDF_CFAIL_D2 = assume_spec S2N_RRT_RDF_CFAIL_D2_STMT;;
