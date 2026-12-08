(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The recv callbacks of the extensions of a ClientHello that read the       *)
(* configuration, the security policy or the data of the library meet the    *)
(* generalized contract of the recv callbacks                                *)
(* (s2n_extension_recv_recv_gcontract_gcc13_O2 of                            *)
(* s2n_extension_recv_gen_spec.ml) with the second region (xa,xl) and the    *)
(* data segment of the library passed on to it.                              *)
(*                                                                           *)
(* The lemmas s2n_contracts_discharged_cdx_<name>.ml are those of            *)
(* s2n_contracts_discharged_{3,5}.ml and _kexrecv.ml for the callbacks       *)
(* supported_versions, supported_groups, alpn, max_fragment_length, npn,     *)
(* renegotiation and cookie, restated for the narrow contract with a second  *)
(* region (s2n_cdx_recv_contract_gcc13_O2 of s2n_cdx_lift_spec.ml): what the *)
(* callbacks read outside the connection is in the image, in the data        *)
(* segment of the library (contents dv) or in the second region (contents    *)
(* xv), not in the region (ea,el) of the contracts of the library functions. *)
(* This file lifts them to the generalized contract, as                      *)
(* s2n_contracts_discharged_recvgen.ml does for the other callbacks (those   *)
(* of that file that read nothing outside the connection: client_ems,        *)
(* ec_point_format, cert_status_request, psk_key_exchange_modes,             *)
(* signature_algorithms, sct_list and server_name need no restatement and    *)
(* are lifted there, for any second region and any data segment).            *)
(*                                                                           *)
(* The rule S2N_CDX_LIFT is S2N_RG_LIFT of s2n_contracts_discharged_         *)
(* recvgen.ml for the lifting lemma S2N_CDX_NARROW_LIFT of                   *)
(* s2n_cdx_lift_proof.ml: the lemma for a region (wa,wl) of the connection   *)
(* gets the allocator model and the facts about the region that the lifting  *)
(* lemma needs as premises. The lifted lemmas S2N_CDXG_* have as outcome     *)
(* relations R and E what the narrow lemma fixes (the callback has the       *)
(* result b, writes the contents cw' of its region (wo,wl) of the connection *)
(* and fails with the error err, and leaves AWS-LC's region as it is).       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cdx_lift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_cdx_kr.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_cdx_cookie.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_cdx_mfl.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_cdx_alpn.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_cdx_sv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_cdx_sg.ml";;

(* ------------------------------------------------------------------------- *)
(* The lifting of a lemma for the narrow contract with a second region       *)
(* (s2n_cdx_recv_contract_gcc13_O2, with the region (wa,wl) of the           *)
(* connection that the callback may write and its contents cw) to the        *)
(* generalized contract, by S2N_CDX_NARROW_LIFT: for any allocator model,    *)
(* state of AWS-LC and decoder, with the relations R and E that say what the *)
(* narrow contract fixes. The region is conn or conn + wo for a numeral wo;  *)
(* if it is a variable wa, wo becomes a variable of the lemma with the facts *)
(* that the lifting lemma needs about it.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CDX_LIFT (th:thm) : thm =
  let vs0 = fst(strip_forall(concl th)) in
  let th0 = SPEC_ALL th in
  let ants,con = (match concl th0 with
      Comb(Comb(Const("==>",_),a),c) -> Some a,c | c -> None,c) in
  let _,args = strip_comb con in
  let conn = el 14 args and cc = el 15 args and wa = el 16 args and
      wl = el 17 args and cw = el 18 args in
  let base = ["ka";"kl";"ko";"regions";"align";"heap_repr";"live";"alloc";
              "free"] in
  let fvs = map (fst o dest_var) (frees(concl th)) in
  if exists (fun n -> mem n fvs) base ||
     (mem "wo" fvs && (match wa with Var(_,_) -> true | _ -> false))
  then failwith "S2N_CDX_LIFT: variable clash" else ();
  let wo,th0' =
    if wa = conn then `0`,th0
    else (match wa with
        Comb(Comb(Const("word_add",_),_),Comb(Const("word",_),k)) -> k,th0
      | Var(_,_) ->
          let wo = `wo:num` in
          wo,INST [mk_comb(mk_comb(`word_add:int64->int64->int64`,conn),
                           mk_comb(`word:num->int64`,wo)),wa] th0
      | _ -> failwith "S2N_CDX_LIFT: region") in
  let cwt = list_mk_comb(`s2n_elp_bytes_gcc13_O2`,[cc; wo; wl]) in
  let th1 = if is_var cw then INST [cwt,cw] th0' else
            if cw = cwt then th0' else failwith "S2N_CDX_LIFT: contents" in
  let con1 = (match concl th1 with
      Comb(Comb(Const("==>",_),_),c) -> c | c -> c) in
  let _,args1 = strip_comb con1 in
  let lift = SPECL [el 0 args1; el 2 args1; el 3 args1; el 4 args1;
    el 5 args1; el 6 args1; el 7 args1; el 8 args1; el 9 args1; el 10 args1;
    el 11 args1; el 12 args1; el 13 args1; `ka:int64`; `kl:num`;
    `ko:num->K`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; conn; cc; wo; wl;
    el 19 args1; el 20 args1; el 21 args1; el 22 args1] S2N_CDX_NARROW_LIFT in
  let lift' = PURE_REWRITE_RULE[WORD_ADD_0] lift in
  (* the antecedent of the lifting lemma: the allocator model, the three
     facts about the region, and the contract *)
  let pre = conjuncts(lhand(concl lift')) in
  let am = el 0 pre and ranges = [el 1 pre; el 2 pre; el 3 pre] in
  assert (el 4 pre = con1);
  let closed = (match wo with Var(_,_) -> false | _ -> true) in
  let rths = if closed then map ARITH_RULE ranges else map ASSUME ranges in
  let others = if closed then [am] else am :: ranges in
  let nth = (match ants with Some a -> MP th1 (ASSUME a) | None -> th1) in
  let body = MP lift' (end_itlist CONJ (ASSUME am :: rths @ [nth])) in
  let th2 = PURE_REWRITE_RULE[IMP_IMP]
    (itlist DISCH (others @ (match ants with Some a -> [a] | None -> []))
       body) in
  let allvars = vs0 @ [`ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `wo:num`] in
  let fv = frees(concl th2) in
  GENL (filter (fun v -> mem v fv) allvars @ subtract fv allvars) th2;;

(* ------------------------------------------------------------------------- *)
(* The lemmas of the callbacks, lifted.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CDXG_CLIENT_NPN_RECV = S2N_CDX_LIFT S2N_CDX_CLIENT_NPN_RECV;;

let S2N_CDXG_CLIENT_RENEGOTIATION_RECV =
  S2N_CDX_LIFT S2N_CDX_CLIENT_RENEGOTIATION_RECV;;

let S2N_CDXG_CLIENT_COOKIE_RECV = S2N_CDX_LIFT S2N_CDX_CLIENT_COOKIE_RECV;;

let S2N_CDXG_CLIENT_MAX_FRAG_LEN_RECV =
  S2N_CDX_LIFT S2N_CDX_CLIENT_MAX_FRAG_LEN_RECV;;

let S2N_CDXG_CLIENT_ALPN_RECV = S2N_CDX_LIFT S2N_CDX_CLIENT_ALPN_RECV;;

let S2N_CDXG_CLIENT_SUPPORTED_VERSIONS_RECV =
  S2N_CDX_LIFT S2N_CDX_CLIENT_SUPPORTED_VERSIONS_RECV;;

let S2N_CDXG_CLIENT_SUPPORTED_GROUPS_RECV =
  S2N_CDX_LIFT S2N_CDX_CLIENT_SUPPORTED_GROUPS_RECV;;
