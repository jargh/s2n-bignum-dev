(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE HEAP PART OF K AND THE TRANSFER LEMMAS OF THE ZONE OF THE CALLEES OF  *)
(* s2n_handshake_message_process (S2N_MP_KBLIND of s2n_mp_kblind_spec.ml). *)
(*                                                                           *)
(* The parts of s2n_mp_K are those of s2n_ikh_parts (s2n_ikh_gen.ml: the     *)
(* classification templates of the read sets and the agreement lemmas)       *)
(* except for s2n_mp_heap_k, the heap part without the shape and the blobs   *)
(* of the stuffers. It reads the list of the blocks that the connection     *)
(* owns (s2n_owned), which reads bit 0 of the flags bytes of header_in,      *)
(* buffer_in and in: the bytes that the callees write. The lemma             *)
(* S2N_MPKB_HEAPK_IFF takes that bit as a premise (s2n_mp_bits) and that the *)
(* stuffer `in` owns no blob (its data pointer and its size are written too) *)
(* instead of reading them: the footprint s2n_mpkb_fpl_heap has the fields   *)
(* of the other stuffers, the roots, the map, the default certificates and   *)
(* the foreign regions, and the template HEAPK classifies it in the zone.    *)
(* s2n_mpkb_xf_build makes the transfer lemma of such a part (hypotheses     *)
(* besides the agreement of the read set, nested implications), and          *)
(* mpkb_build_table the table of the parts of K for a zone.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hfrk_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The read set of the heap part, and its agreement lemma.                   *)
(* ------------------------------------------------------------------------- *)

(* the fields that s2n_owned reads, without the flags bytes of header_in,  *)
(* buffer_in and in (their bit 0 is a premise of the lemmas: s2n_mp_bits)  *)
(* and without the data and the size of in (the stuffer in owns no blob)   *)
let s2n_mpkb_fpl_owned = new_definition
 `s2n_mpkb_fpl_owned (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__prf_space),8;
     word_add conn (word s2n_connection__handshake__hashes),8;
     word_add conn (word s2n_connection__initial),8;
     word_add conn (word s2n_connection__secure),8;
     word_add conn (word s2n_connection__header_in),8;
     word_add conn (word (s2n_connection__header_in + 8)),4;
     word_add conn (word s2n_connection__buffer_in),8;
     word_add conn (word (s2n_connection__buffer_in + 8)),4;
     word_add conn (word s2n_connection__out),8;
     word_add conn (word (s2n_connection__out + 8)),4;
     word_add conn (word (s2n_connection__out + 36)),1;
     word_add conn (word s2n_connection__alert_in),8;
     word_add conn (word (s2n_connection__alert_in + 8)),4;
     word_add conn (word (s2n_connection__alert_in + 36)),1;
     word_add conn (word s2n_connection__handshake__io),8;
     word_add conn (word (s2n_connection__handshake__io + 8)),4;
     word_add conn (word s2n_connection__client_hello__raw_message__data),8;
     word_add conn (word s2n_connection__client_hello__raw_message__size),4]`;;

(* the read set of the heap part                                           *)
let s2n_mpkb_fpl_heap = new_definition
 `s2n_mpkb_fpl_heap (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                    (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_mpkb_fpl_owned conn)
     (APPEND (s2n_fpl_roots conn s)
      (APPEND (s2n_fpl_map conn s)
       (APPEND (s2n_fp_default_certs config)
        (APPEND (s2n_fp_default_pkeys config s)
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (s2n_fp_foreign cfg conn ms s))))))`;;

(* s2n_owned with the offsets of the fields added up                       *)

let S2N_MPKB_OWNED_NUM =
  CONV_RULE(RAND_CONV(DEPTH_CONV NUM_ADD_CONV))
   (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] s2n_owned));;

(* the footprint with the offsets added up                                 *)

let S2N_MPKB_FPL_OWNED_NUM =
  CONV_RULE(RAND_CONV(DEPTH_CONV NUM_ADD_CONV)) (SPEC_ALL s2n_mpkb_fpl_owned);;

(* the blocks that the connection owns are the same at a state that agrees *)
(* on the footprint, has the bits of the flags bytes of s and has no blob  *)
(* of its own in `in`                                                      *)
let S2N_MPKB_OWNED_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_mpkb_fpl_owned conn) s s' /\ s2n_mp_bits conn s s' /\
     ~bit 0 (read (memory :> bytes8
        (word_add conn (word s2n_connection__in__alloced))) s)
     ==> s2n_owned conn s' = s2n_owned conn s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_mp_bits] THEN
  S2N_AGREE_BODY_TAC [S2N_MPKB_FPL_OWNED_NUM] [S2N_MPKB_OWNED_NUM; s2n_fp_blk]
   []);;

(* the heap part of the invariant (without the shape and the blobs of the  *)
(* stuffers) holds at a state that agrees on its footprint iff it holds at *)
(* s, when the bits of the flags bytes are kept                            *)
let S2N_MPKB_HEAPK_IFF = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_agree (s2n_mpkb_fpl_heap cfg conn ms s) s s' /\
     s2n_mp_bits conn s s' /\
     ~bit 0 (read (memory :> bytes8
        (word_add conn (word s2n_connection__in__alloced))) s)
     ==> (s2n_mp_heap_k pc cfg conn live h ms s' <=>
          s2n_mp_heap_k pc cfg conn live h ms s)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0` THEN
  STRIP_TAC THEN
  (SUBGOAL_THEN `s2n_owned (conn:int64) (s':armstate) = s2n_owned conn s`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MPKB_OWNED_EQ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `s2n_agree (s2n_mpkb_fpl_heap cfg (conn:int64) ms
                              (s:armstate)) s s'` THEN
    REWRITE_TAC[s2n_mpkb_fpl_heap; LET_DEF; LET_END_DEF; S2N_AGREE_APPEND] THEN
    MESON_TAC[];
    ALL_TAC]) THEN
  UNDISCH_TAC `s2n_agree (s2n_mpkb_fpl_heap cfg (conn:int64) ms
                            (s:armstate)) s s'` THEN
  S2N_AGREE_BODY_TAC
   [s2n_mpkb_fpl_heap; S2N_MPKB_FPL_OWNED_NUM; s2n_fpl_map;
    s2n_fpl_map_c; s2n_fpl_map_f]
   [s2n_mp_heap_k; ALL]
   [S2N_AGREE_DEFAULT_CERTS; S2N_FP_CERTS_AGREE; S2N_FP_MAP_ONLY_EQ;
    S2N_FP_FOREIGN_EQ; S2N_HEAP_PKEYS_AGREE_N]);;

(* ------------------------------------------------------------------------- *)
(* The classification template.                                              *)
(* ------------------------------------------------------------------------- *)

(* the classification template of the read set of the heap part: the       *)
(* fields of the owned blocks (without the written ones), the roots, the   *)
(* map, the default certificates and the foreign regions                   *)
let mpkb_template : string * term * tactic =
 "HEAPK",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_ikh_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_mpkb_fpl_heap cfg conn ms s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_ikh_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IKH_PKG_FACTS pk) else NO_TAC) THEN
  REWRITE_TAC[s2n_mpkb_fpl_heap; LET_DEF; LET_END_DEF; S2N_IKH_ZC_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_IKH_FIELDS_TAC [s2n_mpkb_fpl_owned];
    (* the roots *)
    REWRITE_TAC[s2n_fpl_roots; LET_DEF; LET_END_DEF; S2N_IKH_ZC_NIL;
                S2N_IKH_ZC_CONS; S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKH_ATOM_TAC];
    (* the map *)
    REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
                S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
    CONJ_TAC THENL
     [S2N_IKH_ATOM_TAC;
      MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
      EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
      ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];
    (* the slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKH_ATOM_TAC];
    (* the private key slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
      `\p:num#int64. (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key),8)`
      S2N_IKH_ZC_MAP_LIST)) THEN
    X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                  `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
                 S2N_CFG_REL_CERT_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[SND] THEN
    MATCH_MP_TAC S2N_IKH_ZC_MEM2 THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    EXISTS_TAC `SND (p:num#int64)` THEN
    EXISTS_TAC `(s2n_cert_chain_and_key_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    (* the certificates of cfg_rel *)
    MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FP_CERTS_IN_CFG_REL];
    (* the foreign regions *)
    REWRITE_TAC[s2n_fp_foreign; S2N_IKH_ZC_APPEND] THEN ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The transfer lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

(* the transfer lemma of a part whose agreement lemma has hypotheses       *)
(* besides the agreement of the read set (they are hypotheses of the       *)
(* transfer lemma) or nested implications                                  *)
let s2n_mpkb_xf_build (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let (r,s,s') = xf_dest_agree agr in
  let (use_eq,q) = (match acon with
                      Comb(Comb(Const("=",_),_),rr) -> (true,rr)
                    | _ -> (false,last aants)) in
  let extras = filter (fun t -> not (xf_is_agree t) && not (t = q)) aants in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let zf = list_mk_icomb "s2n_ikh_zf" (zargs @ [w]) in
  let agw = list_mk_icomb "s2n_negw_agree" [w; s; s'] in
  let ant = list_mk_conj ([zf; agw] @ zants1 @ extras @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and agw_th = el 1 facts in
  let zca = ISPECL (zargs @ [w; r; s; s']) S2N_IKH_ZC_AGREE in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th agw_th)) in
  let rec prove_ant t =
    if is_conj t then CONJ (prove_ant (lhand t)) (prove_ant (rand t))
    else if xf_is_agree t then ag_th else xf_prove_from facts t in
  let rec apply th =
    if is_imp (concl th)
    then apply (MP th (prove_ant (fst(dest_imp(concl th))))) else th in
  let a_th = apply a in
  let res = if use_eq then EQ_MP (SYM a_th) (last facts) else a_th in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

(* the parts of s2n_mp_K that are classified by the templates of           *)
(* s2n_ikh_gen.ml: all but the heap part (and the ties of the region of    *)
(* the callbacks, which have a lemma of their own)                         *)
let mpkb_parts : (string * thm * string) list =
  filter (fun (n,_,_) -> mem n
    ["s2n_srv_env"; "s2n_srv_fields_in"; "s2n_srv_cb"; "s2n_cfg_rel";
     "s2n_cfg_ok"; "s2n_srv_out"; "s2n_rel_rec"; "s2n_int_sid";
     "s2n_int_ch"; "s2n_int_misc"; "s2n_int_hashes"; "s2n_drv_secrets";
     "s2n_int_choice"; "s2n_int_aead"; "s2n_int_kex"; "s2n_int_hio";
     "s2n_int_fresh"; "s2n_int_suite"; "s2n_int_scheme"; "s2n_int_out";
     "s2n_int_map"; "s2n_srv_heap"]) ikh_parts;;

(* the transfer lemmas of the parts of s2n_mp_K for a zone                 *)

let mpkb_build_table (cp:term) (k:term) (sel:term)
    : (string * thm) list * thm option * string list =
  let tpls = filter (fun (n,_,_) -> mem n
    ["ENV"; "FIELDS"; "CB"; "CFG_REL"; "CFG_OK"; "OUT"; "REL_REC"; "SID";
     "CH"; "MISC"; "HASHES"; "SECRETS"; "CHOICE"; "AEAD"; "KEX"; "HIO";
     "FRESH"; "SUITE"; "SCHEME"; "INT_OUT"; "MAP"; "HEAP"; "IO"])
    ikh_templates_all @ [mpkb_template] in
  let (ok,bad) = ikh_prove_all cp k sel tpls in
  let tbl = List.concat (map (fun (n,a,t) ->
      try [n, s2n_ikh_xf_build a (assoc t ok)] with Failure _ -> [])
    mpkb_parts) in
  let tbl = ("s2n_mp_heap_k",
             s2n_mpkb_xf_build S2N_MPKB_HEAPK_IFF (assoc "HEAPK" ok)) :: tbl in
  let tie = (try Some(s2n_ikh_xf_build S2N_AGREE_TIE (assoc "IO" ok))
             with Failure _ -> None) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) tbl then [] else [n ^ " (" ^ t ^ ")"]) mpkb_parts) in
  (tbl, tie, uncovered);;
