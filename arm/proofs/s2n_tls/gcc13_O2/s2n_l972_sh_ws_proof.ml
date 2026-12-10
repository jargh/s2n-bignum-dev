(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_L972SH_WS_ENV (s2n_l972_sh_ws_spec.ml): the theorem of the   *)
(* secrets update with the workspace (s2n_tls13_secrets_update_ws_spec.ml)   *)
(* with the decoders of the environment of the drivers.                      *)
(*                                                                           *)
(* The theorem of the secrets update has its three decoders ko, ko2 and rest *)
(* in one type. They are taken in the type of the triples of a K, an M and   *)
(* the four views of the other objects, each decoder with constant other     *)
(* components:                                                               *)
(*                                                                           *)
(*   ko   = (mo m, d, d),   ko2  = (d, kko m, d),                            *)
(*   rest = (d, d, (aeadv m, blkv m, cipv m, pkv m)),                        *)
(*                                                                           *)
(* so that the contracts of the digest functions and of the key exchange     *)
(* functions of the environment (with mo and kko) give those of the theorem  *)
(* (transport lemmas: a frame that keeps the decoder keeps any function of   *)
(* it), the ties of the environment give those of s2n_ehs_decoders_gcc13_O2  *)
(* (S2N_L972SH_TIES_EMB), and the relation of the regions that the theorem   *)
(* concludes (the digest frame of the workspace, the change of the key       *)
(* objects, and the equality of the rest) is s2n_l972sh_hframe by the        *)
(* injectivity of the pairs (S2N_L972SH_HFRAME_EMB). The antecedent of the   *)
(* instance is shown from that of the statement by the monotonicity of its   *)
(* conjunctions and implications (s2n_l972sh_mono).                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_ws_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The transport of a contract to a function of its decoder.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_l972sh_witness_tac : tactic = fun (asl,w as g) ->
  let (v,_) = dest_exists w in
  let c = find (fun u -> fst(dest_var u) = fst(dest_var v) &&
                         type_of u = type_of v)
               (freesl (map (concl o snd) asl)) in
  EXISTS_TAC c g;;

let s2n_l972sh_transport_tac (defn:thm) (frdefs:thm list) : tactic =
  REWRITE_TAC[defn] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun hth ->
    MP_TAC (SPEC_ALL hth) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
      EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL
       [GEN_TAC THEN BETA_TAC THEN
        REWRITE_TAC(frdefs) THEN
        STRIP_TAC THEN
        REPEAT(CONJ_TAC ORELSE s2n_l972sh_witness_tac) THEN
        ASM_REWRITE_TAC[];
        ACCEPT_TAC th]));;

(* c ... ko ... ==> c ... (\m. g (ko m)) ..., for the definition of c        *)
let s2n_l972sh_transport_stmt (defn:thm) : term =
  let vs,b = strip_forall (concl defn) in
  let lhs = lhand b in
  let ko = find (fun v -> fst(dest_var v) = "ko") vs in
  let ty = type_of ko in
  let rty = hd(tl(snd(dest_type ty))) in
  let g = mk_var("gtr",mk_fun_ty rty `:J`) in
  let m = mk_var("mtr",`:num`) in
  let lam = mk_abs(m, mk_comb(g, mk_comb(ko, m))) in
  let (c,args) = strip_comb lhs in
  let c' = inst [`:J`,rty] c in
  let args' = map (fun a -> if a = ko then lam else a) args in
  let lhs' = list_mk_comb(c',args') in
  list_mk_forall(vs @ [g], mk_imp(lhs,lhs'));;

(* the contracts of the digest functions and of the key exchange functions  *)
(* that the secrets update uses                                              *)
let s2n_l972sh_contracts =
  ["evp_md_ctx_new_contract",evp_md_ctx_new_contract;
   "evp_md_ctx_free_contract",evp_md_ctx_free_contract;
   "evp_digestinit_ex_contract",evp_digestinit_ex_contract;
   "evp_digestupdate_contract",evp_digestupdate_contract;
   "evp_digestfinal_ex_contract",evp_digestfinal_ex_contract;
   "evp_digestfinalxof_contract",evp_digestfinalxof_contract;
   "evp_md_ctx_copy_ex_contract",evp_md_ctx_copy_ex_contract;
   "evp_pkey_get1_ec_key_contract",evp_pkey_get1_ec_key_contract;
   "ec_key_check_contract",ec_key_check_contract;
   "ec_key_free_contract",ec_key_free_contract;
   "evp_pkey_ctx_new_contract",evp_pkey_ctx_new_contract;
   "evp_pkey_ctx_init_contract",evp_pkey_ctx_init_contract;
   "evp_pkey_derive_set_peer_contract",evp_pkey_derive_set_peer_contract;
   "evp_pkey_derive_contract",evp_pkey_derive_contract;
   "evp_pkey_ctx_free_contract",evp_pkey_ctx_free_contract;
   "evp_pkey_free_contract",evp_pkey_free_contract];;

let s2n_l972sh_frames = [evp_md_ctx_frame; evp_kex_frame];;

let s2n_l972sh_transports =
  map (fun (n,d) ->
    (n, prove(s2n_l972sh_transport_stmt d,
              REPEAT GEN_TAC THEN
              s2n_l972sh_transport_tac d s2n_l972sh_frames)))
    s2n_l972sh_contracts;;

(* ------------------------------------------------------------------------- *)
(* The three decoders in one type.                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_l972sh_vty =
 `:(int64->(num#(byte)list)option)#(int64->num option)#
   (int64->C option)#(int64->num option)`;;

let s2n_l972sh_tty =
  mk_type("prod",[`:K`; mk_type("prod",[`:M`; s2n_l972sh_vty])]);;

let s2n_l972sh_ko_emb =
  `\m:num. ((ko:num->K) m, (@x:M. T),
     (@y:(int64->(num#(byte)list)option)#(int64->num option)#
         (int64->C option)#(int64->num option). T))`;;

let s2n_l972sh_ko2_emb =
  `\m:num. ((@x:K. T), (kko:num->M) m,
     (@y:(int64->(num#(byte)list)option)#(int64->num option)#
         (int64->C option)#(int64->num option). T))`;;

let s2n_l972sh_rest_emb =
  `\m:num. ((@x:K. T), (@y:M. T),
     ((aeadv:num->int64->(num#(byte)list)option) m,
      (blkv:num->int64->num option) m,
      (cipv:num->int64->C option) m,
      (pkv:num->int64->num option) m))`;;

let S2N_L972SH_TIES_EMB = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) (kko:num->M)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (pkv:num->int64->num option).
     s2n_l972sh_ties mdr ko kko aeadv blkv cipv kv pkv
     ==> s2n_ehs_decoders_gcc13_O2 mdr
           (\m:num. ((ko:num->K) m, (@x:M. T),
             (@y:(int64->(num#(byte)list)option)#(int64->num option)#
                 (int64->C option)#(int64->num option). T)))
           kv
           (\m:num. ((@x:K. T), (kko:num->M) m,
             (@y:(int64->(num#(byte)list)option)#(int64->num option)#
                 (int64->C option)#(int64->num option). T)))
           (\m:num. ((@x:K. T), (@y:M. T),
             ((aeadv:num->int64->(num#(byte)list)option) m,
              (blkv:num->int64->num option) m,
              (cipv:num->int64->C option) m,
              (pkv:num->int64->num option) m)))`,
  REWRITE_TAC[s2n_l972sh_ties; s2n_ehs_decoders_gcc13_O2; PAIR_EQ] THEN
  MESON_TAC[]);;

let S2N_L972SH_HFRAME_EMB = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (kv:num->int64->kex_obj option)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (pkv:num->int64->num option) m (w:int64) (ks:int64 list) m'.
     s2n_tsu_hframe_gcc13_O2 mdr kv
       (\x:num. ((@x:K. T), (@y:M. T),
         ((aeadv:num->int64->(num#(byte)list)option) x,
          (blkv:num->int64->num option) x,
          (cipv:num->int64->C option) x,
          (pkv:num->int64->num option) x)))
       m w ks m' <=>
     s2n_l972sh_hframe mdr kv aeadv blkv cipv pkv m w ks m'`,
  REWRITE_TAC[s2n_tsu_hframe_gcc13_O2; s2n_l972sh_hframe; PAIR_EQ] THEN
  MESON_TAC[]);;

let S2N_L972SH_HHFRAME_EMB = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m1 ps m2.
     s2n_handshake_hashes_frame_gcc13_O2 mdr
       (\m:num. ((ko:num->K) m, (@x:M. T),
         (@y:(int64->(num#(byte)list)option)#(int64->num option)#
             (int64->C option)#(int64->num option). T)))
       m1 ps m2 <=>
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 ps m2`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The monotonicity of the antecedent: the atoms with a decoder follow from  *)
(* the same atoms with the decoder of the environment.                      *)
(* ------------------------------------------------------------------------- *)

let s2n_l972sh_atom (t1:term) (t2:term) : thm =
  let (c1,args1) = strip_comb t1 and (c2,args2) = strip_comb t2 in
  let cn = fst(dest_const c1) in
  if cn = "s2n_l972sh_ties" then begin
    let th = SPECL args1 S2N_L972SH_TIES_EMB in
    if not (aconv (concl th) (mk_imp(t1,t2)))
    then failwith "s2n_l972sh_atom: ties mismatch" else th
  end else begin
    let tr = assoc cn s2n_l972sh_transports in
    let th = PART_MATCH lhand (SPEC_ALL tr) t1 in
    let (_,(a1,a2)) = hd(filter (fun (_,(a,b)) -> not (aconv a b))
        (zip (0--(length args1 - 1)) (zip args1 args2))) in
    let m = mk_var("mtr",`:num`) in
    let x = mk_var("xtr",type_of(mk_comb(a1,m))) in
    let (v,body) = dest_abs a2 in
    let gbody = subst [x,mk_comb(a1,m)] (vsubst [m,v] body) in
    let g = mk_abs(x,gbody) in
    let gv = find (fun v -> fst(dest_var v) = "gtr") (frees(concl th)) in
    let th1 = INST_TYPE [snd(dest_fun_ty(type_of g)),
                         snd(dest_fun_ty(type_of gv))] th in
    let gv' = find (fun v -> fst(dest_var v) = "gtr") (frees(concl th1)) in
    let th2 = BETA_RULE(INST [g,gv'] th1) in
    if not (aconv (concl th2) (mk_imp(t1,t2)))
    then failwith ("s2n_l972sh_atom: mismatch for " ^ cn) else th2
  end;;

let rec s2n_l972sh_mono (t1:term) (t2:term) : thm =
  if aconv t1 t2 then DISCH t1 (ASSUME t1)
  else if is_conj t1 && is_conj t2 then
    let th1 = s2n_l972sh_mono (lhand t1) (lhand t2)
    and th2 = s2n_l972sh_mono (rand t1) (rand t2) in
    let a = ASSUME t1 in
    DISCH t1 (CONJ (MP th1 (CONJUNCT1 a)) (MP th2 (CONJUNCT2 a)))
  else if is_imp t1 && is_imp t2 && aconv (lhand t1) (lhand t2) then
    let th = s2n_l972sh_mono (rand t1) (rand t2) in
    DISCH t1 (DISCH (lhand t1)
      (MP th (MP (ASSUME t1) (ASSUME (lhand t1)))))
  else s2n_l972sh_atom t1 t2;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_WS_ENV =
  let ws0 = INST_TYPE [s2n_l972sh_tty,`:K`]
    S2N_TLS13_SECRETS_UPDATE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let envvars = fst(strip_forall S2N_L972SH_WS_ENV_STMT) in
  let wsvars = fst(strip_forall(concl ws0)) in
  let args = map (fun v ->
    let n = fst(dest_var v) in
    if n = "ko" then s2n_l972sh_ko_emb
    else if n = "ko2" then s2n_l972sh_ko2_emb
    else if n = "rest" then s2n_l972sh_rest_emb
    else find (fun u -> fst(dest_var u) = n && type_of u = type_of v)
              envvars) wsvars in
  let th1 = SPECL args ws0 in
  let a1 = lhand(concl th1) in
  let aenv = lhand(snd(strip_forall S2N_L972SH_WS_ENV_STMT)) in
  let mth = s2n_l972sh_mono aenv a1 in
  let th2 = CONV_RULE(RAND_CONV(GEN_REWRITE_CONV TOP_DEPTH_CONV
    [S2N_L972SH_HFRAME_EMB; S2N_L972SH_HHFRAME_EMB])) th1 in
  let th = GENL envvars
    (DISCH aenv (MP th2 (MP mth (ASSUME aenv)))) in
  if aconv (concl th) S2N_L972SH_WS_ENV_STMT then th
  else failwith "S2N_L972SH_WS_ENV: the statement differs";;
