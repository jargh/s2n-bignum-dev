(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of S2N_KT_INST_CLOSURE2 and S2N_KT_INST_KT2 of                     *)
(* s2n_chv2_kt_inst_rs2_spec.ml: the closure facts and the K/T block at the  *)
(* instance of the ClientHello chain for the summary S2N_KT_RS2 (the key     *)
(* share callback with the verdicts of the model).                           *)
(*                                                                           *)
(* THE PROOFS are those of s2n_chv2_kt_inst_proof.ml (the closure facts)     *)
(* and s2n_chv2_kt_inst_kt_proof.ml (the K/T block) with the lemmas of the   *)
(* induction S2N_KT_CLOSURE2 and S2N_KW_PURE2 of s2n_chv2_kt_rs2_proof.ml    *)
(* and s2n_chv2_kw_rs2_proof.ml in the place of S2N_KT_CLOSURE and           *)
(* S2N_KW_PURE, applied to the primitives P of the invariant: the stages     *)
(* that give the hypotheses at the instance are those of the old proofs      *)
(* (the hypotheses do not mention the summary). The assumed lemma S2N_HVC    *)
(* of the spec is not used here.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_kt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_rs2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kw_rs2_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The closure facts: the stages of S2N_KT_INST_CLOSURE with the last one    *)
(* (the application of the lemma of the closure) for the summary RS2.        *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_cl_stages2 =
  butlast s2n_kt_cl_stages @
  ["closure",
     MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
       (SPECL [`mdr:num->int64->num->byte list->bool`;
               s2n_kt_hyp_dl; `ccx:num`; `m:num`; `n:num`;
               `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
               `s2n_elp_bytes_gcc13_O2 ccx 2808 704`; `ecnt:byte`;
               `ecv:num->int64`; `eids:num->int16`; `cvsz:num->byte`;
               `cvnid:num->int32`; `kv:num->int64->kex_obj option`;
               `pt:tls_ptf`; `P:tls_prims`] S2N_KT_CLOSURE2)) THEN
     ANTS_TAC THENL [USE_THEN "hyp" ACCEPT_TAC; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o SPECL [`m':num`; `ccp:num`]) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     DISCH_THEN ACCEPT_TAC];;

let S2N_KT_INST_CLOSURE2 =
  let th = prove(S2N_KT_INST_CLOSURE2_STMT,
                 EVERY (map snd s2n_kt_cl_stages2)) in
  fun () -> th;;

(* ------------------------------------------------------------------------- *)
(* The K/T block: the leaf tactic of S2N_KT_INST_KT with S2N_KW_PURE2.       *)
(* ------------------------------------------------------------------------- *)

let s2n_kw_leaf_tac2 : tactic = fun (asl,w) ->
  let find_asm p = snd(find (fun (_,th) -> p (concl th)) asl) in
  let kwh = find_asm (fun c -> is_forall c &&
              can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "S2N_KW_HYP")) c) in
  let dec = find_asm (fun c -> is_eq c &&
              (match lhs c with
                 Comb(Const("s2n_get_client_hello_gcc13_O2",_),_) -> true
               | _ -> false)) in
  let (hello,hrest) = dest_pair(rand(rhs(concl dec))) in
  let hargs = snd(strip_comb hello) in
  let hv = el 0 hargs and hr = el 1 hargs and hsid = el 2 hargs
  and hcs = el 3 hargs and hcm = el 4 hargs and hes = el 5 hargs in
  let parsed = find_asm (s2n_kt_head_is "S2N_CHV2_PARSED") in
  let c0 = el 1 (snd(strip_comb(concl parsed))) in
  let cci_eq = find_asm (fun c -> is_eq c && lhs c = `cci:num`) in
  let ccx_eq = find_asm (fun c -> is_eq c && lhs c = `ccx:num`) in
  let pt_eq = find_asm (fun c -> is_eq c && is_var(lhs c) &&
                rhs c = `s2n_elp_bytes_gcc13_O2 ccx 2808 704`) in
  let ptv = lhs(concl pt_eq) in
  let ne = find_asm (fun c -> c = `~((eccp:int64) = word 0)`) in
  let reach = find_asm (s2n_kt_head_is "s2n_elg_reach_gcc13_O2") in
  let rargs = snd(strip_comb(concl reach)) in
  let m' = el (length rargs - 2) rargs and ccp = el (length rargs - 1) rargs in
  let t2 = MP (SPECL [hv;hr;hsid;hcs;hcm;hes;hrest] kwh) dec in
  let t4 = MP (SPEC c0 t2) parsed in
  let t6 = MP (SPECL [`cci:num`;`ccx:num`;ptv] t4)
              (end_itlist CONJ [cci_eq; ccx_eq; pt_eq]) in
  let t7 = MP t6 ne in
  let pure = SPECL [`mdr:num->int64->num->byte list->bool`; s2n_kt_hyp_dl;
                    `ccx:num`; `m:num`; `n:num`; `iana:num->int16`;
                    `resp:num->byte`; `minv:num->int16`; ptv; `ecnt:byte`;
                    `ecv:num->int64`; `eids:num->int16`; `cvsz:num->byte`;
                    `cvnid:num->int32`; `kv:num->int64->kex_obj option`;
                    `pt:tls_ptf`; `P:tls_prims`; `config:int64`;
                    `override:int64`; `cpolicy:int64`; `gp:int64`;
                    `cnt:byte`; `idv:num`]
                   S2N_KW_PURE2 in
  let p1 = CONV_RULE(DEPTH_CONV BETA_CONV) (MP pure t7) in
  let fin = MP (SPECL [m';ccp] p1) reach in
  s2n_kt_close_leaf fin (asl,w);;

let S2N_KT_INST_KT2 =
  let th = prove(S2N_KT_INST_KT2_STMT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun ante ->
      ASSUME_TAC(MATCH_MP (SPEC_ALL(S2N_KT_INST_KWHYP())) ante)) THEN
    REPEAT CONJ_TAC THEN
    s2n_kw_leaf_intro THEN s2n_kw_leaf_tac2) in
  fun () -> th;;
