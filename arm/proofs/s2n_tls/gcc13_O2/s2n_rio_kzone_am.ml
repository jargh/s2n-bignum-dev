(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lemmas of S2N_RIO_KBLIND_AM (s2n_rrt_kbo_spec.ml): the hashes of the  *)
(* handshake (s2n_int_hashes without the HMAC state of the record MAC of the *)
(* initial parameters, s2n_rka_hashes_a of s2n_rio_kzone_a.ml) at a state    *)
(* that agrees with the state before outside the regions of the read, when   *)
(* the contents of the region of AWS-LC are related only by the forward      *)
(* implications  mdr m c a bs ==> mdr m' c a bs  at the eight digest         *)
(* contexts c of the handshake hashes (the equalities of S2N_RIO_KBLIND_A    *)
(* are replaced by what the frame of the digest functions gives). The        *)
(* handshake hashes are positive in the decoder of the digest contexts:      *)
(* s2n_hash_state_gcc13_O2 has the atoms mdr m ctx alg bs in its two         *)
(* branches, whose condition does not read the decoder. The content of the   *)
(* region is a parameter of the variant s2n_rkm_hashes_a (the other parts    *)
(* read the state only), so that the implication lemma is the agreement of   *)
(* the state parts followed by the monotonicity in the decoder.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_kbo_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_a.ml";;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes are monotone in the decoder at their eight contexts. *)
(* ------------------------------------------------------------------------- *)

let s2n_rkm_hh_stmt =
 `!pc mds (mdr:num->int64->num->byte list->bool) (m:num) (m':num) hs
     (ctx:num->int64) (bss:num->byte list) wa wr (s:armstate).
     (!a bs. mdr m (ctx 0) a bs ==> mdr m' (ctx 0) a bs) /\
     (!a bs. mdr m (ctx 1) a bs ==> mdr m' (ctx 1) a bs) /\
     (!a bs. mdr m (ctx 2) a bs ==> mdr m' (ctx 2) a bs) /\
     (!a bs. mdr m (ctx 3) a bs ==> mdr m' (ctx 3) a bs) /\
     (!a bs. mdr m (ctx 4) a bs ==> mdr m' (ctx 4) a bs) /\
     (!a bs. mdr m (ctx 5) a bs ==> mdr m' (ctx 5) a bs) /\
     (!a bs. mdr m (ctx 6) a bs ==> mdr m' (ctx 6) a bs) /\
     (!a bs. mdr m (ctx 7) a bs ==> mdr m' (ctx 7) a bs) /\
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx bss wa wr s`;;

let S2N_RKM_HH_MONO = prove(s2n_rkm_hh_stmt,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2; s2n_hash_state_gcc13_O2; ARITH;
              COND_CLAUSES; NOT_CLAUSES; AND_CLAUSES] THEN
  STRIP_TAC THEN ASM_CASES_TAC `(wr:bool) /\ ~(wa:num = 0)` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_rka_hashes_a with the content of the region of AWS-LC as a parameter. *)
(* ------------------------------------------------------------------------- *)

let s2n_rkm_hashes_a =
  let th = SPEC_ALL s2n_rka_hashes_a in
  let (l,r) = dest_eq (concl th) in
  let mt = `read (memory :> bytes(ka:int64,kl:num)) (s:armstate)` in
  let m = `m:num` in
  let body = subst [m,mt] r in
  let (c,args) = strip_comb l in
  let (pc,mds,mdr,p,conn,ms,fl,s) =
    (match args with
       [pc;mds;mdr;_;_;p;conn;ms;fl;s] -> (pc,mds,mdr,p,conn,ms,fl,s)
     | _ -> failwith "s2n_rkm_hashes_a") in
  let ty = itlist mk_fun_ty
    (map type_of [pc;mds;mdr;m;p;conn;ms;fl;s]) `:bool` in
  let c' = mk_var("s2n_rkm_hashes_a",ty) in
  new_definition
    (mk_eq(list_mk_comb(c',[pc;mds;mdr;m;p;conn;ms;fl;s]), body));;

let S2N_RKM_HASHES_EQ = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) ka kl P (conn:int64) ms fl
    (s:armstate).
     s2n_rka_hashes_a pc mds mdr ka kl P conn ms fl s <=>
     s2n_rkm_hashes_a pc mds mdr (read (memory :> bytes(ka,kl)) s) P conn ms
       fl s`,
  REWRITE_TAC[s2n_rka_hashes_a; s2n_rkm_hashes_a]);;

(* the agreement of the state parts: the contents are those of a parameter *)
let S2N_RKM_AGREE_HASHES_A = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m P (conn:int64) ms fl
    (s:armstate) (s':armstate).
     s2n_agree (s2n_rka_fpl_hashes_a pc conn s) s s'
     ==> (s2n_rkm_hashes_a pc mds mdr m P conn ms fl s' <=>
          s2n_rkm_hashes_a pc mds mdr m P conn ms fl s)`,
  S2N_AGR_LEAF_TAC
    [s2n_rka_fpl_hashes_a; s2n_fpl_roots; s2n_fp_suite]
    [s2n_rkm_hashes_a; s2n_handshake_hashes_gcc13_O2;
     s2n_hash_state_gcc13_O2; s2n_handshake_hashes_ctxs_gcc13_O2;
     s2n_conn_suite; ALL]
    [S2N_AGREE_BE16]);;

(* the implications at the eight contexts of the hashes of s *)
let s2n_rkm_imps (m:string) (m':string) : string =
  String.concat " /\\ "
   (map (fun off ->
      "(!a bs. mdr (" ^ m ^ ") (" ^ s2n_rka_ctx off ^ ") a bs ==> mdr (" ^
      m' ^ ") (" ^ s2n_rka_ctx off ^ ") a bs)")
    [472; 32; 88; 144; 200; 256; 312; 368]);;

let s2n_rkm_mono_stmt = parse_term
 ("!pc mds (mdr:num->int64->num->byte list->bool) (m:num) (m':num) P \
    (conn:int64) ms fl (s:armstate). " ^ s2n_rkm_imps "m" "m'" ^ " /\\ \
     s2n_rkm_hashes_a pc mds mdr m P conn ms fl s \
     ==> s2n_rkm_hashes_a pc mds mdr m' P conn ms fl s");;

let S2N_RKM_MONO_HASHES_A = prove(s2n_rkm_mono_stmt,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkm_hashes_a] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RKM_HH_MONO THEN EXISTS_TAC `m:num` THEN
  ASM_REWRITE_TAC[ARITH; COND_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The agreement lemma with the implications of the statement.               *)
(* ------------------------------------------------------------------------- *)

let S2N_RKM_AGREE_HASHES_IMP = prove(parse_term
 ("!pc mds (mdr:num->int64->num->byte list->bool) ka kl P (conn:int64) ms fl \
    (s:armstate) (s':armstate). \
     s2n_agree (s2n_rka_fpl_hashes_a pc conn s) s s' /\\ " ^
  s2n_rkm_imps s2n_rka_m s2n_rka_m' ^ " \
     ==> (s2n_rka_hashes_a pc mds mdr ka kl P conn ms fl s \
          ==> s2n_rka_hashes_a pc mds mdr ka kl P conn ms fl s')"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_RKM_HASHES_EQ] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`;
                `read (memory :> bytes(ka:int64,kl:num)) (s':armstate)`;
                `P:tls_prims`; `conn:int64`; `ms:(byte list)list`;
                `fl:tls_ev list`; `s:armstate`; `s':armstate`]
               S2N_RKM_AGREE_HASHES_A) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`;
                `read (memory :> bytes(ka:int64,kl:num)) (s:armstate)`;
                `read (memory :> bytes(ka:int64,kl:num)) (s':armstate)`;
                `P:tls_prims`; `conn:int64`; `ms:(byte list)list`;
                `fl:tls_ev list`; `s:armstate`] S2N_RKM_MONO_HASHES_A) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transfer lemma: as s2n_rka_xf_build (s2n_rio_kzone_a.ml), for an      *)
(* agreement lemma that is an implication P s ==> P s' with the facts that   *)
(* are not the agreement as further hypotheses.                              *)
(* ------------------------------------------------------------------------- *)

let s2n_rkm_xf_build (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let nonag = filter (fun t -> not (xf_is_agree t)) aants in
  let q = last nonag and extras = butlast nonag in
  let (r,s,s') = xf_dest_agree agr in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let regions = mk_var("regions_x",`:(int64#num)list`) in
  let live = mk_var("live_x",`:H->(int64#num)list`) in
  let hv = mk_var("h_x",`:H`) in
  let zf = list_mk_icomb "s2n_rkz_zf" (zargs @ [w]) in
  let agr' = list_mk_icomb "s2n_rkz_agr" [w; regions; live; hv; s; s'] in
  let zok = list_mk_icomb "s2n_rkz_zok" (zargs @ [regions; live; hv]) in
  let ant = list_mk_conj ([zf; agr'; zok] @ zants1 @ extras @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and agr_th = el 1 facts and zok_th = el 2 facts in
  let zca = ISPECL (zargs @ [live; hv; regions; w; r; s; s'])
              S2N_RKZ_ZC_AGREE in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th (CONJ agr_th zok_th))) in
  let imp_th = MP a (CONJ ag_th (xf_prove_from facts (list_mk_conj extras))) in
  let res = MP imp_th (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

let S2N_RKM_HASHES_XF =
  s2n_rkm_xf_build S2N_RKM_AGREE_HASHES_IMP S2N_RKN_ZC_FPL_HASHES_A;;
