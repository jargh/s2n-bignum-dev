(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE FAILED AND BLOCKED OUTCOMES OF THE CALL OF s2n_read_full_record IN    *)
(* THE SPECIAL CASES OF THE READ DRIVER: the two statements (assumed) from   *)
(* which S2N_RRS_POSTQ of s2n_rrs_call_stmts_spec.ml follows with the escape *)
(* and the facts of the frame (s2n_rrs_postq_proof.ml).                      *)
(*                                                                           *)
(* The callee returns -1 in two ways that the postcondition of its statement *)
(* separates: the allocation of the input buffer fails (bdata and the new    *)
(* block both NULL: S2N_RRS_RDF_ALLOC), or the callback gives fewer bytes    *)
(* than the header needs (S2N_RRS_RDF_N5: m bytes read, the header of five   *)
(* bytes not complete; the callback blocked, the connection was closed or    *)
(* the callback failed). Each statement says, at the state s' after the     *)
(* call and with the hypotheses of the callee and the facts of the           *)
(* postcondition of the branch, that s2n_rio_rdf holds for some ghost state  *)
(* g' and heap h' (s2n_rio_defs.ml): the failed outcome for errno of the     *)
(* types closed and I/O, the blocked outcome (with the head invariant at     *)
(* the ghost state s2n_rio_gf g m and the heap h') for the type blocked.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_stmts_spec.ml";;

let rrs_post_cs = conjuncts rrs_t2post_s';;
let (rrs_pa,rrs_pb,rrs_pc) =
  match rrs_post_cs with [a;b;c] -> (a,b,c)
  | _ -> failwith "s2n_rrs_rdf_spec: the postcondition has not 3 conjuncts";;
let (rrs_isv_c,(rrs_pa_isv,rrs_pa_rest)) = dest_cond rrs_pa;;
let (rrs_alloc_c,(rrs_palloc,rrs_prest)) = dest_cond rrs_pa_rest;;
let (rrs_ph0,rrs_ph1,rrs_pex) =
  match conjuncts rrs_prest with [a;b;c] -> (a,b,c)
  | _ -> failwith "s2n_rrs_rdf_spec: the branch has not 3 conjuncts";;
let (rrs_mw,rrs_pexb) = strip_exists rrs_pex;;
let (rrs_m_le,rrs_inp_tie,rrs_pif) =
  match conjuncts rrs_pexb with [a;b;c] -> (a,b,c)
  | _ -> failwith "s2n_rrs_rdf_spec: the existential has not 3 conjuncts";;
let (rrs_c5,(rrs_pn,rrs_pl)) = dest_cond rrs_pif;;

(* the outcome rdf of the statement of the call *)

let rrs_rdf_ex =
  let (_,rest) = dest_disj rrs_post_s' in
  let last = last (conjuncts rest) in
  let (gh,body) = strip_exists last in
  list_mk_exists(gh,snd(dest_conj body));;

let rrs_common_prem =
  [s2n_rio_hyps; rrs_mid_tm; rrs_defs_conj; rrs_t2hyp; rrs_side_tm];;

let S2N_RRS_RDF_ALLOC_STMT =
  let body =
    mk_imp(list_mk_conj (rrs_common_prem @
             [rrs_alloc_c; rrs_palloc; rrs_pb; rrs_pc; rrs_t2frame_ss]),
           rrs_rdf_ex) in
  list_mk_forall(frees body,body);;

let S2N_RRS_RDF_N5_STMT =
  let body =
    mk_imp(list_mk_conj (rrs_common_prem @
             [mk_neg rrs_alloc_c; rrs_ph0; rrs_ph1; rrs_m_le; rrs_inp_tie;
              rrs_c5; rrs_pn; rrs_pb; rrs_pc; rrs_t2frame_ss]),
           rrs_rdf_ex) in
  list_mk_forall(frees body,body);;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then failwith ("s2n_rrs_rdf_spec: frees in " ^ n))
  ["RDF_ALLOC",S2N_RRS_RDF_ALLOC_STMT; "RDF_N5",S2N_RRS_RDF_N5_STMT];;

let S2N_RRS_RDF_ALLOC = assume_spec S2N_RRS_RDF_ALLOC_STMT;;
let S2N_RRS_RDF_N5 = assume_spec S2N_RRS_RDF_N5_STMT;;
