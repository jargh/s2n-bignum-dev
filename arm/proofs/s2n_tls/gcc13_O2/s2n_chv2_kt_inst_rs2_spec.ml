(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The closure facts and the K/T block at the instance of the ClientHello    *)
(* chain for the summary S2N_KT_RS2 of s2n_chv2_kt_rs2_spec.ml (the key      *)
(* share callback with the verdicts of the model): the lemmas of             *)
(* s2n_chv2_kt_inst_spec.ml with the witness R of the callbacks that the     *)
(* ghost extraction substitutes being S2N_KT_RS2 (one more argument, the     *)
(* primitives P of the invariant) in place of S2N_KT_RS.                     *)
(*                                                                           *)
(*  - S2N_KT_INST_CLOSURE2: the closure facts S2N_KT_CLOSURE2 for every      *)
(*    state that the loop reaches (as S2N_KT_INST_CLOSURE), the curve of the *)
(*    client being the fold with the verdicts tls_p_ptv P (tls_group_nid g)  *)
(*    k of the model;                                                        *)
(*  - S2N_KT_INST_KT2: the leaves 5 to 12 of the callback leaves of A79,     *)
(*    for the reachable states of S2N_KT_RS2 (as S2N_KT_INST_KT);            *)
(*  - S2N_HVC: the leaf 0 of the callback leaves of A79 at the type 2 (the   *)
(*    key share), with the summary S2N_KT_RS2: the receive callback of the   *)
(*    key share extension meets the generalized contract of the receive      *)
(*    callbacks with the relations RS2 and S2N_KT_ES, in the form of the     *)
(*    statement S2N_CHV2_CBL0 of s2n_chv2_callbacks_spec.ml at the index 2.  *)
(*    It is ASSUMED: the lemma is not proved until the callback is proved    *)
(*    with the verdicts of the primitives (the contract of the point         *)
(*    validity of the environment) in the model.                             *)
(* The other lemmas of s2n_chv2_kt_inst_spec.ml do not mention the summary   *)
(* (S2N_KT_INST_HYP, S2N_KT_INST_KWHYP, S2N_KT_INST_PRES and the callback    *)
(* leaves 1 to 4) and are used as they are; the leaf 0 at the types other    *)
(* than 2 is that of s2n_chv2_callbacks_spec.ml (S2N_KT_RS2_EQ_RS of         *)
(* s2n_chv2_kt_rs2_proof.ml).                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_rs2_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The substitution of the ghost extraction with S2N_KT_RS2 for R.           *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_inst2_sub =
  let is_r v = try fst(dest_var v) = "R" with Failure _ -> false in
  map (fun (t,v) ->
        if is_r v
        then (let h,args = strip_comb t in
              if (try fst(dest_const h) = "S2N_KT_RS" with Failure _ -> false)
              then (list_mk_comb(`S2N_KT_RS2`,args @ [`P:tls_prims`]),v)
              else failwith "s2n_kt_inst2_sub: the witness R is not S2N_KT_RS")
        else (t,v))
      s2n_hsl_ch_sub;;

let () =
  if not(exists (fun (t,v) -> can (find_term (fun u -> is_const u &&
        fst(dest_const u) = "S2N_KT_RS2")) t) s2n_kt_inst2_sub)
  then failwith "s2n_chv2_kt_inst_rs2: no explicit witness RS2";;

(* the closure facts of S2N_KT_CLOSURE_STMT2, with the variables of the lift *)

let s2n_kt_inst2_closure_concl0 =
  let _,body = strip_forall S2N_KT_CLOSURE_STMT2 in
  let _,r = dest_imp body in
  let _,r2 = strip_forall r in
  vsubst [`cvsz:num->byte`,`csz:num->byte`;
          `cvnid:num->int32`,`cnid:num->int32`;
          `pt:tls_ptf`,`ptf:num->byte list->byte list`]
         (snd(dest_imp r2));;

let s2n_kt_inst2_leaf hyp concl =
  s2n_hsl_ch_beta
   (vsubst s2n_kt_inst2_sub
     (s2n_kt_inst_replace hyp (el 37 s2n_hsl_ch_a79_raw_leaves) concl));;

(* the callback leaves of A79 with S2N_KT_RS2 *)

let s2n_kt_inst2_cb_leaves =
  let leaves = s2n_hsl_ch_leaves
    (s2n_hsl_ch_beta
      (vsubst s2n_kt_inst2_sub (el 78 s2n_hsl_ch_chr_ant_conjs))) in
  map (fun i -> el i leaves) s2n_hsl_ch_cb_idx;;

let () =
  if length s2n_kt_inst2_cb_leaves <> 14
  then failwith "s2n_chv2_kt_inst_rs2: the callback leaves changed";;

(* the statement of the leaf 0 with the index fixed to the type k *)

let s2n_kt_inst2_fix_index (k:int) (t:term) : term =
  let rec go t =
    if is_forall t then
      (let v,b = dest_forall t in
       if v = `i:num` then vsubst [mk_small_numeral k,v] b
       else mk_forall(v,go b))
    else if is_imp t then
      (let a,b = dest_imp t in mk_imp(a,go b))
    else t in
  go t;;

(* ------------------------------------------------------------------------- *)
(* The statements.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INST_CLOSURE2_STMT =
  s2n_hsl_ch_mk_lemma []
   [s2n_kt_inst2_leaf false
      (mk_imp(s2n_kt_inst_oldc,s2n_kt_inst2_closure_concl0))];;

let S2N_KT_INST_KT2_STMT =
  s2n_hsl_ch_mk_lemma [] (map (fun i -> el i s2n_kt_inst2_cb_leaves) (5--12));;

let S2N_HVC_STMT =
  let stmt = s2n_hsl_ch_mk_lemma [] [el 0 s2n_kt_inst2_cb_leaves] in
  let vs,body = strip_forall stmt in
  list_mk_forall(vs,s2n_kt_inst2_fix_index 2 body);;

let () =
  if exists (fun t -> frees t <> [])
       [S2N_KT_INST_CLOSURE2_STMT; S2N_KT_INST_KT2_STMT; S2N_HVC_STMT]
  then failwith "s2n_chv2_kt_inst_rs2: free variables in a statement";;

let S2N_KT_INST_CLOSURE2 = let th = assume_spec S2N_KT_INST_CLOSURE2_STMT in
                           fun () -> th;;
let S2N_KT_INST_KT2 = let th = assume_spec S2N_KT_INST_KT2_STMT in
                      fun () -> th;;
let S2N_HVC = let th = assume_spec S2N_HVC_STMT in fun () -> th;;
