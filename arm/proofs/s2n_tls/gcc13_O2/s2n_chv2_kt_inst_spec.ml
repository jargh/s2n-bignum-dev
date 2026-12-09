(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The K/T block and the closure facts of s2n_chv2_kt_spec.ml at the         *)
(* instance of the ClientHello chain: lemmas in the form of the ghost        *)
(* extraction lemmas of s2n_hsl_ch_ghosts_spec.ml (the antecedent is the     *)
(* invariant at the entry s0 of the handler, S2N_HSL_CH_INV, with the ghost  *)
(* equations GH; the conclusion is a leaf of the hypothesis A79 of           *)
(* s2n_client_hello_recv_gen_spec.ml, for the explicit witnesses R, E, mb,   *)
(* mw', merr, wo and wl of the callbacks (the summaries of                   *)
(* s2n_chv2_kt_spec.ml, as the ghost extraction substitutes them)).          *)
(*                                                                           *)
(*  - S2N_KT_INST_HYP: the hypotheses S2N_KT_HYP of the lemmas of            *)
(*    s2n_chv2_kt_spec.ml hold for the types of the loop that the invariant  *)
(*    gives (the 20 entries of s2n_lib_static_ch: iana value, response flag  *)
(*    and minimum version), the data of the extensions of the decoded hello, *)
(*    the table pt of the parse and the connection ccx at the entry of the   *)
(*    loop, as the chain defines them from the parsed connection c0 (the     *)
(*    two writes of cci and ccx do not touch the facts that the lemmas       *)
(*    use), if the curves recorded at the entry are in the groups of the     *)
(*    hello (the antecedent S2N_KT_CURS .. c0e: H_OLDC of the retry of a     *)
(*    hello, true for a first hello, not a fact of the invariant). The       *)
(*    hello is in the scope of the handler (the extension                    *)
(*    supported_versions, no early_data), which the antecedent of the        *)
(*    contract gives (the message is not an exit of the machine).            *)
(*  - S2N_KT_INST_CLOSURE: the closure facts S2N_KT_CLOSURE for every state  *)
(*    that the loop reaches (the conclusion of the leaves of A79 below is    *)
(*    replaced by them).                                                     *)
(*  - S2N_KT_INST_KT: the leaves of the K/T block of A79 that do not         *)
(*    involve the callbacks of the key exchange of the suites: the bytes of  *)
(*    the connection that the loop keeps (S2N_CHV2_KEEPS_LIST and the        *)
(*    masked first word), the decoder of the digest states, and the facts    *)
(*    about the signature schemes, the server name, the application          *)
(*    protocol, the protocol version and the curves of the states reached.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;

let () =
  if not(exists (fun (n,_) -> can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "S2N_KT_RS")) n) s2n_hsl_ch_sub)
  then failwith "s2n_chv2_kt_inst: the ghost extraction has no explicit \
                 witnesses";;

(* ------------------------------------------------------------------------- *)
(* The conclusions, with the variables of the lift: the closure facts of     *)
(* S2N_KT_CLOSURE_STMT (the share sizes csz, the nids cnid and the public    *)
(* key function ptf of its relations are the ghosts cvsz, cvnid and pt:      *)
(* tls_ptf of the lift), and S2N_KT_HYP.                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_inst_closure_concl0 =
  let _,body = strip_forall S2N_KT_CLOSURE_STMT in
  let _,r = dest_imp body in
  let _,r2 = strip_forall r in
  vsubst [`cvsz:num->byte`,`csz:num->byte`;
          `cvnid:num->int32`,`cnid:num->int32`;
          `pt:tls_ptf`,`ptf:num->(byte)list->(byte)list`]
         (snd(dest_imp r2));;

(* The recorded curves of the entry (the retry of a ClientHello) are in the  *)
(* groups of this hello: a197's H_OLDC. It is not a fact of the invariant    *)
(* (the machine accepts a second hello with other groups, which the library  *)
(* rejects by its comparison of the two hellos), so it is an antecedent of   *)
(* the conclusions that need it. For a first hello (the curves are NULL) it  *)
(* holds.                                                                    *)

let s2n_kt_inst_oldc =
  `S2N_KT_CURS (val(ecnt:byte)) (ecv:num->int64) (eids:num->int16)
     (S2N_KT_GROUPS ((d:num->(byte)list) 1)) (c0e:num)`;;

let s2n_kt_inst_hyp_concl =
  mk_imp(s2n_kt_inst_oldc,
   `S2N_KT_HYP (n:num) (iana:num->int16) (resp:num->byte)
      (minv:num->int16) (d:num->(byte)list) (pt:num) (ccx:num)
      (val(ecnt:byte)) (ecv:num->int64) (eids:num->int16)`);;

(* ------------------------------------------------------------------------- *)
(* A leaf of the K/T block of A79 (the 38th leaf of its statement, about     *)
(* the bytes that the loop keeps) with its conclusion replaced; the          *)
(* ghosts and the witnesses are substituted as for the other leaves.         *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_inst_is_reach p =
  try fst(dest_const(fst(strip_comb p))) = "s2n_elg_reach_gcc13_O2"
  with Failure _ -> false;;

(* with hyp = true the conclusion replaces the whole quantification over the *)
(* reachable states, with hyp = false only what the reach fact implies       *)

let rec s2n_kt_inst_replace hyp tm concl =
  if is_forall tm then
    let vs,b = strip_forall tm in
    if is_imp b && s2n_kt_inst_is_reach (fst(dest_imp b))
    then (if hyp then concl
          else list_mk_forall(vs,mk_imp(fst(dest_imp b),concl)))
    else let v,b = dest_forall tm in
         mk_forall(v,s2n_kt_inst_replace hyp b concl)
  else if is_imp tm then
    let p,q = dest_imp tm in mk_imp(p,s2n_kt_inst_replace hyp q concl)
  else failwith "s2n_kt_inst_replace";;

let s2n_kt_inst_closure_concl =
  mk_imp(s2n_kt_inst_oldc,s2n_kt_inst_closure_concl0);;

let s2n_kt_inst_leaf hyp concl =
  s2n_hsl_ch_beta
   (vsubst s2n_hsl_ch_sub
     (s2n_kt_inst_replace hyp (el 37 s2n_hsl_ch_a79_raw_leaves) concl));;

(* ------------------------------------------------------------------------- *)
(* The statements.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INST_HYP_STMT =
  s2n_hsl_ch_mk_lemma [] [s2n_kt_inst_leaf true s2n_kt_inst_hyp_concl];;

let S2N_KT_INST_CLOSURE_STMT =
  s2n_hsl_ch_mk_lemma [] [s2n_kt_inst_leaf false s2n_kt_inst_closure_concl];;

(* the leaves 5 to 12 of the callback leaves of A79 (the leaf 13, about the  *)
(* contracts of the key exchange callbacks, is in s2n_chv2_callbacks_spec)   *)

let S2N_KT_INST_KT_STMT =
  s2n_hsl_ch_mk_lemma []
   (map (fun i -> el i s2n_hsl_ch_cb_leaves) (5--12));;

let () =
  if exists (fun t -> frees t <> [])
       [S2N_KT_INST_HYP_STMT; S2N_KT_INST_CLOSURE_STMT; S2N_KT_INST_KT_STMT]
  then failwith "s2n_chv2_kt_inst: free variables in a statement";;

let S2N_KT_INST_HYP = let th = assume_spec S2N_KT_INST_HYP_STMT in
                      fun () -> th;;
let S2N_KT_INST_CLOSURE = let th = assume_spec S2N_KT_INST_CLOSURE_STMT in
                          fun () -> th;;
let S2N_KT_INST_KT = let th = assume_spec S2N_KT_INST_KT_STMT in
                     fun () -> th;;
