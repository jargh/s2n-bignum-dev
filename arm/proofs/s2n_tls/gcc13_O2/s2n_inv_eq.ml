(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE FOREIGN REGIONS ARE A FUNCTION OF WHAT THEY ARE READ FROM.            *)
(*                                                                           *)
(* The lists of toplevel_foot.ml and toplevel_mem.ml (s2n_fp_config,         *)
(* s2n_fp_cfg_rel, s2n_fp_cfg_ok, s2n_pol_regions, s2n_fp_suite, s2n_fp_kex, *)
(* s2n_fp_choice, with s2n_fp_foreign of them all) are computed from the     *)
(* state: the pointers that they follow are read from it. A state s' that    *)
(* agrees with s on the roots (the pointers of the connection from which     *)
(* every list starts) and on the list itself has the same list: each lemma   *)
(* here says it for one list, and S2N_FP_FOREIGN_EQ for the foreign          *)
(* regions. They are the facts that the heap part of the invariant           *)
(* (s2n_int_heap) needs to be kept by a change that leaves the lists'        *)
(* regions alone.                                                            *)
(*                                                                           *)
(* The chain of the policy (s2n_policy_of, the preferences, the suites, the  *)
(* schemes and the curves, s2n_pol_regions) is followed through pointers     *)
(* that are read from regions of the chain itself: its read set is           *)
(* s2n_fpl_pol, the three pointers of s2n_policy_of followed by the regions  *)
(* s2n_pol_regions, and the equality of the lists of pointers and of the     *)
(* regions is proved by following the chain.                                 *)
(*                                                                           *)
(* The tactics of s2n_inv_agree.ml are redefined at the beginning of the     *)
(* file: S2N_SUBREG_TAC finds also the reads at the beginning of a larger    *)
(* region (offset 0), which the pointer chains need (the count of the        *)
(* cipher preferences is at its first byte).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_agree.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;

(* ----------------------------------------------------------------------- *)
(* The tactics of s2n_inv_agree.ml, with the reads at offset 0 of a region. *)
(* ----------------------------------------------------------------------- *)

let S2N_SUBREG_TAC : tactic =
  fun (asl,w) ->
    let eqs = mapfilter (fun (_,th) ->
      let (l,r) = dest_eq(concl th) in
      let (a,n,s') = s2n_dest_read_bytes l in
      let (a2,n2,s) = s2n_dest_read_bytes r in
      if a = a2 && n = n2 then (th,a,n,s,s') else failwith "eq")
      asl in
    if eqs = [] then ALL_TAC (asl,w) else
    let targets = setify (find_terms (fun t ->
      can s2n_dest_read_bytes t) w) in
    let mk tm =
      let (a',m,st) = s2n_dest_read_bytes tm in
      try
        let (b,wk) = dest_binop `word_add:int64->int64->int64` a' in
        let k = rand wk in
        let (th,a,n,s,s') =
          find (fun (_,a,_,_,s') -> a = b && s' = st) eqs in
        let le = ARITH_RULE (mk_binop `(<=):num->num->bool`
                   (mk_binop `(+):num->num->num` k m) n) in
        MP (SPECL [s; s'; a; k; n; m] S2N_AGREE_SUBREG) (CONJ th le)
      with Failure _ ->
        (* the beginning of a region: offset 0 *)
        let (th,a,n,s,s') =
          find (fun (_,a,n,_,s') -> a = a' && s' = st && not(n = m)) eqs in
        let le = ARITH_RULE (mk_binop `(<=):num->num->bool`
                   (mk_binop `(+):num->num->num` `0` m) n) in
        REWRITE_RULE[WORD_ADD_0]
          (MP (SPECL [s; s'; a; `0`; n; m] S2N_AGREE_SUBREG) (CONJ th le)) in
    let new_eqs = mapfilter mk targets in
    MAP_EVERY ASSUME_TAC new_eqs (asl,w);;

let S2N_AGREE_BODY_TAC fpdefs defs lemmas : tactic =
  let expand = fpdefs @ [S2N_AGREE_NIL; S2N_AGREE_CONS; S2N_AGREE_APPEND;
                         MAP; LET_DEF; LET_END_DEF] in
  REPEAT (DISCH_THEN STRIP_ASSUME_TAC) THEN
  (fun (asl,w) ->
     let facts = filter (fun th -> not(is_agree_atom th) &&
                                  (is_eq(concl th) || is_neg(concl th)))
                        (map snd asl) in
     let atoms = filter is_agree_atom (map snd asl) in
     let exps = List.concat (map (fun th ->
         let th' = REWRITE_RULE (expand @ facts) th in
         if concl th' = `T` then [] else CONJUNCTS th') atoms) in
     MAP_EVERY ASSUME_TAC exps (asl,w)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (S2N_RD_NORM @ [LET_DEF; LET_END_DEF])) THEN
  S2N_DERIVE_TAC lemmas THEN
  REWRITE_TAC (defs @ S2N_RD_NORM @ [LET_DEF; LET_END_DEF]) THEN
  ASM_REWRITE_TAC[] THEN S2N_SUBREG_TAC THEN ASM_REWRITE_TAC[];;

let S2N_AGREE_LEAF_TAC fpdefs defs lemmas =
  REPEAT GEN_TAC THEN S2N_AGREE_BODY_TAC fpdefs defs lemmas;;

let S2N_AGREE_CASE_TAC c fpdefs defs lemmas =
  REPEAT GEN_TAC THEN ASM_CASES_TAC c THEN
  S2N_AGREE_BODY_TAC fpdefs defs lemmas;;



(* the pointers of the connection from which the lists start *)

let s2n_fpl_roots = new_definition
 `s2n_fpl_roots (conn:int64) (s:armstate) : (int64#num)list =
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    [word_add conn (word s2n_connection__config),8;
     word_add conn (word s2n_connection__security_policy_override),8;
     word_add conn (word s2n_connection__secure),8;
     word_add sec (word s2n_crypto_parameters__cipher_suite),8;
     word_add conn (word
       (s2n_connection__kex_params__server_ecc_evp_params +
        s2n_ecc_evp_params__negotiated_curve)),8;
     word_add conn
       (word s2n_connection__handshake_params__server_cert_sig_scheme),8]`;;

(* the private key pointers of the default certificates (the heap part     *)
(* reads them for every default certificate)                               *)

let s2n_fp_default_pkeys = new_definition
 `s2n_fp_default_pkeys (config:int64) (s:armstate) : (int64#num)list =
    MAP (\p. (word_add (SND p) (word s2n_cert_chain_and_key__private_key),8))
        (s2n_default_certs config s)`;;

let S2N_FP_DEFAULT_PKEYS_EQ = prove
 (`!(s:armstate) (s':armstate) (config:int64).
     s2n_agree (s2n_fp_default_certs config) s s'
     ==> s2n_fp_default_pkeys config s' = s2n_fp_default_pkeys config s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_fp_default_pkeys] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_AGREE_DEFAULT_CERTS THEN
  ASM_REWRITE_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* The lists of toplevel_foot.ml.                                          *)
(* ----------------------------------------------------------------------- *)

let S2N_FP_CONFIG_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_fp_config conn s' = s2n_fp_config conn s`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_roots] [s2n_fp_config] []);;

let S2N_FP_SUITE_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_agree (s2n_fp_suite conn s) s s'
     ==> s2n_fp_suite conn s' = s2n_fp_suite conn s`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_roots; s2n_fp_suite] [s2n_fp_suite; s2n_fp_be16]
   []);;

let S2N_FP_KEX_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_fp_kex conn s' = s2n_fp_kex conn s`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_roots] [s2n_fp_kex] []);;

let S2N_FP_CHOICE_EQ = prove
 (`!(s:armstate) (s':armstate) ms (conn:int64).
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_fp_choice ms conn s' = s2n_fp_choice ms conn s`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ms:(byte list)list = []` THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_roots] [s2n_fp_choice] []);;

let S2N_FP_CFG_REL_EQ = prove
 (`!(s:armstate) (s':armstate) cfg (conn:int64).
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_agree (s2n_fp_cfg_rel cfg conn s) s s'
     ==> s2n_fp_cfg_rel cfg conn s' = s2n_fp_cfg_rel cfg conn s`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_roots; s2n_fp_cfg_rel] [s2n_fp_cfg_rel]
   [S2N_SUITES_AGREE;
    S2N_CODES_AGREE;
    S2N_READ_CODES_AGREE;
    S2N_FP_CERTS_AGREE;
    S2N_AGREE_DEFAULT_CERTS]);;

let S2N_FP_CFG_OK_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_agree (s2n_fp_cfg_ok conn s) s s'
     ==> s2n_fp_cfg_ok conn s' = s2n_fp_cfg_ok conn s`,
  S2N_AGREE_CASE_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0`
   [s2n_fpl_roots; s2n_fp_cfg_ok]
   [s2n_fp_cfg_ok; s2n_fp_default_certs; MAP]
   [S2N_FP_MAP_ONLY_EQ]);;

(* ----------------------------------------------------------------------- *)
(* The chain of the policy: the pointers of s2n_policy_of and the regions   *)
(* of s2n_pol_regions. The count and the pointers of each array are read    *)
(* from a region of the chain itself (a sub-region of the preferences, the  *)
(* signature or ECC preferences, the group list), so that the equality of   *)
(* the lists follows the chain from the roots.                              *)
(* ----------------------------------------------------------------------- *)

(* the n pointers of an array on which the states agree are the same *)

let S2N_POL_ARR_AGREE = prove
 (`!(s:armstate) (s':armstate) n (arr:int64).
     s2n_agree [arr,8 * n] s s'
     ==> s2n_pol_arr arr n s' = s2n_pol_arr arr n s`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[s2n_pol_arr] THEN
  GEN_TAC THEN REWRITE_TAC[S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MP (SPECL [`s:armstate`; `s':armstate`; `arr:int64`; `0`;
                          `8 * SUC n`; `8`] S2N_AGREE_SUBREG)
                  (CONJ th (ARITH_RULE `0 + 8 <= 8 * SUC n`))) THEN
    ASSUME_TAC(MP (SPECL [`s:armstate`; `s':armstate`; `arr:int64`; `8`;
                          `8 * SUC n`; `8 * n`] S2N_AGREE_SUBREG)
                  (CONJ th (ARITH_RULE `8 + 8 * n <= 8 * SUC n`)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  REWRITE_TAC[WORD_ADD_0; S2N_RD64] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `word_add arr (word 8):int64`) THEN
  ASM_REWRITE_TAC[S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* the pointers that s2n_policy_of reads: in the connection (the           *)
(* configuration and the override of the policy) and in the configuration  *)
(* (its policy)                                                             *)

let s2n_fpl_polbase = new_definition
 `s2n_fpl_polbase (conn:int64) (s:armstate) : (int64#num)list =
    [word_add conn (word s2n_connection__config),8;
     word_add conn (word s2n_connection__security_policy_override),8;
     word_add (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s)
              (word s2n_config__security_policy),8]`;;

let S2N_POL_BASE_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_polbase conn s) s s'
     ==> s2n_policy_of conn s' = s2n_policy_of conn s`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_polbase] [s2n_policy_of] []);;

let S2N_POL_PTRS_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_polbase conn s) s s'
     ==> read (memory :> bytes(s2n_policy_of conn s,
                               s2n_security_policy_size)) s' =
         read (memory :> bytes(s2n_policy_of conn s,
                               s2n_security_policy_size)) s
     ==> s2n_pol_cp conn s' = s2n_pol_cp conn s /\
         s2n_pol_sp conn s' = s2n_pol_sp conn s /\
         s2n_pol_ep conn s' = s2n_pol_ep conn s /\
         s2n_pol_gp conn s' = s2n_pol_gp conn s`,
  S2N_AGREE_LEAF_TAC [] [s2n_pol_cp; s2n_pol_sp; s2n_pol_ep; s2n_pol_gp]
   [S2N_POL_BASE_EQ]);;

let S2N_POL_ARR_EQN = prove
 (`!(s:armstate) (s':armstate) n (arr:int64).
     read (memory :> bytes(arr,8 * n)) s' = read (memory :> bytes(arr,8 * n)) s
     ==> s2n_pol_arr arr n s' = s2n_pol_arr arr n s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_POL_ARR_AGREE THEN
  ASM_REWRITE_TAC[S2N_AGREE_CONS; S2N_AGREE_NIL]);;

let s2n_fpl_pol = new_definition
 `s2n_fpl_pol (conn:int64) (s:armstate) : (int64#num)list =
    APPEND (s2n_fpl_polbase conn s) (s2n_pol_regions conn s)`;;

(* the lists of pointers of the policy: the suites, and the schemes and    *)
(* the curves (none for a NULL preferences pointer)                         *)

let S2N_POL_SUITE_LIST_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> s2n_pol_suite_list conn s' = s2n_pol_suite_list conn s`,
  REPEAT GEN_TAC THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_pol; s2n_pol_regions]
    [s2n_pol_suite_list] [S2N_POL_BASE_EQ; S2N_POL_PTRS_EQ; S2N_POL_ARR_EQN]);;

let S2N_POL_SCHEME_LIST_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> s2n_pol_scheme_list conn s' = s2n_pol_scheme_list conn s`,
  S2N_AGREE_CASE_TAC `s2n_pol_sp conn s = word 0`
    [s2n_fpl_pol; s2n_pol_regions]
    [s2n_pol_scheme_list]
    [S2N_POL_BASE_EQ; S2N_POL_PTRS_EQ; S2N_POL_ARR_EQN]);;

let S2N_POL_CURVE_LIST_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> s2n_pol_curve_list conn s' = s2n_pol_curve_list conn s`,
  S2N_AGREE_CASE_TAC `s2n_pol_ep conn s = word 0`
    [s2n_fpl_pol; s2n_pol_regions]
    [s2n_pol_curve_list] [S2N_POL_BASE_EQ; S2N_POL_PTRS_EQ; S2N_POL_ARR_EQN]);;

(* the regions of a suite and of a scheme, and of the lists of them *)

let S2N_POL_SUITE_REGIONS_EQ = prove
 (`!(s:armstate) (s':armstate) (cs:int64).
     s2n_agree (s2n_pol_suite_regions cs s) s s'
     ==> s2n_pol_suite_regions cs s' = s2n_pol_suite_regions cs s`,
  S2N_AGREE_LEAF_TAC [s2n_pol_suite_regions] [s2n_pol_suite_regions] []);;

let S2N_POL_SCHEME_REGIONS_EQ = prove
 (`!(s:armstate) (s':armstate) (sc:int64).
     s2n_agree (s2n_pol_scheme_regions sc s) s s'
     ==> s2n_pol_scheme_regions sc s' = s2n_pol_scheme_regions sc s`,
  S2N_AGREE_CASE_TAC `sc:int64 = word 0`
    [s2n_pol_scheme_regions] [s2n_pol_scheme_regions] []);;

let S2N_ITLIST_REGIONS_EQ = prove
 (`!(g:A->armstate->(int64#num)list).
     (!x s s'. s2n_agree (g x s) s s' ==> g x s' = g x s)
     ==> !(l:A list) (s:armstate) (s':armstate).
           s2n_agree (ITLIST (\x acc. APPEND (g x s) acc) l
                             ([]:(int64#num)list)) s s'
           ==> ITLIST (\x acc. APPEND (g x s') acc) l
                      ([]:(int64#num)list) =
               ITLIST (\x acc. APPEND (g x s) acc) l
                      ([]:(int64#num)list)`,
  GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_AGREE_APPEND] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:A`; `s:armstate`; `s':armstate`]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_POL_SUITES_REGIONS_EQ =
  MATCH_MP (ISPEC `s2n_pol_suite_regions` S2N_ITLIST_REGIONS_EQ)
    (GENL [`cs:int64`; `s:armstate`; `s':armstate`]
          (SPEC_ALL S2N_POL_SUITE_REGIONS_EQ));;

let S2N_POL_SCHEMES_REGIONS_EQ =
  MATCH_MP (ISPEC `s2n_pol_scheme_regions` S2N_ITLIST_REGIONS_EQ)
    (GENL [`sc:int64`; `s:armstate`; `s':armstate`]
          (SPEC_ALL S2N_POL_SCHEME_REGIONS_EQ));;

(* all the regions of the chain *)

let S2N_POL_REGIONS_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> s2n_pol_regions conn s' = s2n_pol_regions conn s`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `s2n_pol_sp conn s = word 0` THEN
  ASM_CASES_TAC `s2n_pol_ep conn s = word 0` THEN
  ASM_CASES_TAC `s2n_pol_gp conn s = word 0` THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_pol; s2n_pol_regions] [s2n_pol_regions]
    [S2N_POL_BASE_EQ; S2N_POL_PTRS_EQ; S2N_POL_SUITE_LIST_EQ;
     S2N_POL_SCHEME_LIST_EQ; S2N_POL_CURVE_LIST_EQ;
     S2N_POL_SUITES_REGIONS_EQ; S2N_POL_SCHEMES_REGIONS_EQ]);;

(* the regions that the selection of the cipher suite reads *)

let S2N_POL_DATA_REGIONS_EQ = prove
 (`!(s:armstate) (s':armstate) (conn:int64).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> s2n_pol_data_regions conn s' = s2n_pol_data_regions conn s`,
  REPEAT GEN_TAC THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_pol; s2n_pol_regions] [s2n_pol_data_regions]
    [S2N_POL_BASE_EQ; S2N_POL_PTRS_EQ; S2N_POL_SUITE_LIST_EQ;
     S2N_POL_SUITES_REGIONS_EQ]);;

(* ----------------------------------------------------------------------- *)
(* The foreign regions: the roots, the list itself (which contains the     *)
(* configuration struct, so the first policy pointer is in it).             *)
(* ----------------------------------------------------------------------- *)

let S2N_FPL_POL_OF_FOREIGN = prove
 (`!(s:armstate) (s':armstate) cfg (conn:int64) ms.
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_agree (s2n_fp_foreign cfg conn ms s) s s'
     ==> s2n_agree (s2n_fpl_pol conn s) s s'`,
  REPEAT GEN_TAC THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_roots; s2n_fp_foreign; s2n_fp_config]
    [s2n_fpl_pol; s2n_fpl_polbase; S2N_AGREE_APPEND; S2N_AGREE_CONS;
     S2N_AGREE_NIL] []);;

let S2N_POL_REGIONS_OF_FOREIGN = prove
 (`!(s:armstate) (s':armstate) cfg (conn:int64) ms.
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_agree (s2n_fp_foreign cfg conn ms s) s s'
     ==> s2n_pol_regions conn s' = s2n_pol_regions conn s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_POL_REGIONS_EQ THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `cfg:tls_cfg`; `conn:int64`;
                `ms:(byte list)list`] S2N_FPL_POL_OF_FOREIGN) THEN
  ASM_REWRITE_TAC[]);;

let S2N_FP_FOREIGN_EQ = prove
 (`!(s:armstate) (s':armstate) cfg (conn:int64) ms.
     s2n_agree (s2n_fpl_roots conn s) s s'
     ==> s2n_agree (s2n_fp_foreign cfg conn ms s) s s'
     ==> s2n_fp_foreign cfg conn ms s' = s2n_fp_foreign cfg conn ms s`,
  REPEAT GEN_TAC THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_roots; s2n_fp_foreign] [s2n_fp_foreign]
    [S2N_FP_CONFIG_EQ; S2N_FP_CFG_REL_EQ; S2N_FP_CFG_OK_EQ;
     S2N_POL_REGIONS_OF_FOREIGN; S2N_FP_SUITE_EQ; S2N_FP_KEX_EQ;
     S2N_FP_CHOICE_EQ]);;
