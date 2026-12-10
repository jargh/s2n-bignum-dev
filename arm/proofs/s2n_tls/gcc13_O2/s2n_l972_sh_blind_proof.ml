(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_L972SH_BLIND2 AND S2N_L972SH_BLIND2_CFG: THE KEPT PARTS OF THE        *)
(* INVARIANT AT THE TAIL L972 OF THE WRITE PASS FOR THE SERVERHELLO HOLD AT  *)
(* EVERY STATE THAT AGREES WITH THE ENTRY STATE OUTSIDE THE REGIONS THAT     *)
(* THE TAIL WRITES (s2n_l972sh_W2: the 25 regions of s2n_l972_W and the key  *)
(* slots and the blobs of the key exchange that the secrets update of the    *)
(* ServerHello frees and zeroes) ON THE BYTES THAT ARE IN A LIVE BLOCK OR    *)
(* APART FROM THE REGIONS OF THE ALLOCATOR (s2n_l972_sh_blind_spec.ml).      *)
(*                                                                           *)
(* The proof of S2N_L972K_BLIND1 (s2n_l972_blind1_proof.ml) for the zone     *)
(* whose pieces of the connection avoid the ten new regions (the piece of    *)
(* the key exchange, from the offset 592 on 1184 bytes, is cut into seven    *)
(* pieces), with the freshness part s2n_l972sh_fresh_core, which has the     *)
(* clauses that read the new regions removed (they have their own lemma in   *)
(* the lift): the core follows from s2n_int_fresh at the entry state         *)
(* (S2N_L972SH_FRESH_CORE_OF), and its agreement lemma and template are      *)
(* those of s2n_int_fresh with the footprint of the clauses left out.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_blind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_blind1_cfg_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The pieces of the connection that the tail does not write.                *)
(* ------------------------------------------------------------------------- *)

let l972sh_cp2 =
  `[(0,184); (232,48); (568,4); (592,16); (616,40); (664,16); (752,8);
    (768,16); (856,8); (872,904); (1789,107); (1909,20); (2026,6);
    (2036,2244)]:(num#num)list`;;

(* ------------------------------------------------------------------------- *)
(* The freshness part for the zone: the footprint without the regions that   *)
(* the secrets update writes, its agreement lemma and its template.          *)
(* ------------------------------------------------------------------------- *)

let s2n_l972sh_fpl_fresh_core_c = new_definition
 `s2n_l972sh_fpl_fresh_core_c (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__client_hello__callback_invoked),1;
     word_add conn (word s2n_connection__config),8;
     word_add conn
       (word s2n_connection__handshake_params__exact_sni_matches),64;
     word_add conn
       (word s2n_connection__handshake_params__exact_sni_match_exists),1;
     word_add conn
       (word s2n_connection__handshake_params__wc_sni_match_exists),1;
     word_add conn (word s2n_connection__server_name),1;
     word_add conn (word s2n_connection__extension_requests_received),3;
     word_add conn
       (word s2n_connection__kex_params__server_ecc_evp_params),8;
     word_add conn
       (word s2n_connection__kex_params__mutually_supported_curves),8;
     word_add conn
       (word (s2n_connection__kex_params__mutually_supported_curves + 8)),8;
     word_add conn
       (word (s2n_connection__kex_params__mutually_supported_curves + 16)),8;
     word_add conn
       (word (s2n_connection__kex_params__mutually_supported_curves + 24)),8;
     word_add conn
       (word s2n_connection__kex_params__client_ecc_evp_params),8;
     word_add conn (word s2n_connection__handshake__client_hello_received),1;
     word_add conn (word s2n_connection__actual_protocol_version),1;
     word_add conn (word s2n_connection__server_protocol_version),1;
     word_add conn (word s2n_connection__psk_params__chosen_psk),8;
     word_add conn (word s2n_connection__server_name),
       s2n_connection__server_name_size;
     word_add conn
       (word s2n_connection__handshake__early_data_async_state__conn),8;
     word_add conn (word s2n_connection__client_hello),832;
     word_add conn
       (word s2n_connection__handshake_params__peer_sig_scheme_list__len),1;
     word_add conn (word(s2n_connection__server_name + 255)),1]`;;

let s2n_l972sh_fpl_fresh_core = new_definition
 `s2n_l972sh_fpl_fresh_core (conn:int64) (s:armstate) : (int64#num)list =
    APPEND (s2n_l972sh_fpl_fresh_core_c conn)
     (APPEND (s2n_fpl_fresh_sni conn s)
      (APPEND (s2n_fpl_fresh_curves conn s) (s2n_fpl_pol conn s)))`;;

let S2N_L972SH_AGREE_FRESH_CORE = prove
 (`!(conn:int64) ms (s:armstate) (s':armstate).
     s2n_agree (s2n_l972sh_fpl_fresh_core conn s) s s'
     ==> (s2n_l972sh_fresh_core conn ms s' <=>
          s2n_l972sh_fresh_core conn ms s)`,
  S2N_AGREE_LEAF_TAC [s2n_l972sh_fpl_fresh_core; s2n_l972sh_fpl_fresh_core_c;
                      s2n_fpl_fresh_sni; s2n_fpl_fresh_curves; MAP]
   [s2n_l972sh_fresh_core; s2n_sni_ptr; ALL; MAP] [S2N_POL_CURVE_LIST_EQ]);;

(* the freshness part follows from the freshness part of the connection:    *)
(* the clauses of s2n_int_fresh that are left out are dropped, and the list *)
(* of the pointers of the first clause has one pointer less                 *)
let l972sh_conjs_all (th:thm) : thm list =
  let rec go th =
    if is_conj (concl th) then go (CONJUNCT1 th) @ go (CONJUNCT2 th)
    else [th] in
  go th;;

let S2N_L972SH_FRESH_CORE_OF = prove
 (`!(conn:int64) (ms:(byte list)list) (s:armstate).
     s2n_int_fresh conn ms s ==> s2n_l972sh_fresh_core conn ms s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_fresh; s2n_l972sh_fresh_core; LET_DEF; LET_END_DEF;
              ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (fun (asl,w) ->
            let (ant,_) = dest_imp w in
            (DISCH_TAC THEN
             FIRST_X_ASSUM(fun th ->
               if is_imp(concl th) && lhand(concl th) = ant
               then MAP_EVERY ASSUME_TAC
                      (l972sh_conjs_all (MP th (ASSUME ant)))
               else NO_TAC) THEN
             REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) (asl,w))]);;

(* the pointers to the curves of the key exchange: NULL, or the curve of the *)
(* policy of their index                                                     *)
let S2N_L972SH_FRESH_CURVE_PTRS = prove
 (`!(conn:int64) (ms:(byte list)list) (s:armstate).
     s2n_l972sh_fresh_core conn ms s
     ==> ALL (\j. read (memory :> bytes64 (word_add conn (word(
  s2n_connection__kex_params__mutually_supported_curves + 8 * j)))) s =
                  word 0 \/
                  j < LENGTH (s2n_pol_curve_list conn s) /\
                  read (memory :> bytes64 (word_add conn (word(
  s2n_connection__kex_params__mutually_supported_curves + 8 * j)))) s =
                  EL j (s2n_pol_curve_list conn s))
             [0;1;2;3]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_l972sh_fresh_core; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                        (ms:(byte list)list) = []` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `FILTER (\m. ~(m = []) /\
        HD m = tls_msg_client_hello) (ms:(byte list)list) = []`; ALL]) THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
      else NO_TAC)) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REPEAT CONJ_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(FILTER (\m. ~(m = []) /\
        HD m = tls_msg_client_hello) (ms:(byte list)list) = [])`; ALL]) THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
      else NO_TAC)) THEN
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]]);;

let l972sh_fresh_tpl =
  let (_,_,tac) = find (fun (n,_,_) -> n = "FRESH") hfrk_templates in
  ("FRESH_CORE",
   `s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate) /\
   s2n_l972sh_fresh_core conn (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_l972sh_fpl_fresh_core conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_hfrk_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_HFRK_PKG_FACTS pk) else NO_TAC) THEN
  MP_TAC(MATCH_MP S2N_L972SH_FRESH_CURVE_PTRS
    (ASSUME `s2n_l972sh_fresh_core (conn:int64) (ms:(byte list)list)
                           (s:armstate)`)) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_l972sh_fpl_fresh_core; s2n_l972sh_fpl_fresh_core_c;
              s2n_fpl_fresh_sni; s2n_fpl_fresh_curves; s2n_fpl_pol;
              s2n_fpl_polbase; MAP; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; hfrk_fresh_curve_tac; S2N_HFRK_ATOM_TAC]);;

(* the parts of s2n_l972sh_kept2 with their agreement lemmas and templates *)
let l972sh_parts : (string * thm * string) list =
  (filter (fun (n,_,_) -> n <> "s2n_int_fresh") l972k_parts) @
  ["s2n_l972sh_fresh_core", S2N_L972SH_AGREE_FRESH_CORE, "FRESH_CORE"];;

(* the transfer lemmas of the parts of s2n_l972sh_kept2, of the ties and of *)
(* the pending input for the zone cp2                                       *)
let l972sh_build_table_rio (cp:term) (k:term) (sel:term)
    : (string * thm) list * thm option * thm * string list =
  let tpls = l972sh_fresh_tpl :: l972k_reused @ l972k_templates in
  let (ok,bad) = ikh_prove_all cp k sel tpls in
  let tbl = List.concat (map (fun (n,a,t) ->
      try [n, s2n_l972k_xf_build_rio a (assoc t ok)] with Failure _ -> [])
    l972sh_parts) in
  let tbl = ("s2n_int_heap",
             s2n_l972k_xf_build_rio S2N_L972K_AGREE_HEAP_INT
               (assoc "HEAP_INT" ok)) :: tbl in
  let tie = (try Some(s2n_l972k_xf_build_rio S2N_AGREE_TIE (assoc "IO" ok))
             with Failure _ -> None) in
  let pend = s2n_l972k_xf_build_rio S2N_AGREE_PENDING_IN_EQ
               (assoc "PENDING_IN" ok) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) tbl then [] else [n ^ " (" ^ t ^ ")"]) l972sh_parts) in
  (tbl, tie, pend, uncovered);;

let (l972sh_tbl,l972sh_tie,l972sh_pend,l972sh_unc) =
  l972sh_build_table_rio l972sh_cp2 hfrk_k l972k_sel;;

let () = if l972sh_unc <> [] || l972sh_tie = None
         then failwith "the zone of the tail L972 (ServerHello): uncovered \
                        parts";;

let l972sh_tie_thm = match l972sh_tie with
    Some t -> t | None -> failwith "l972sh_tie";;

(* ------------------------------------------------------------------------- *)
(* The ten new regions are apart from the zone.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_ZF_STMT =
  let tm = S2N_L972K_ZF_STMT in
  let tm1 = subst [`s2n_l972sh_W2`,`s2n_l972_W`] tm in
  let cpold = `[(0,184); (232,48); (568,4); (592,1184); (1789,107);
                (1909,20); (2026,6); (2036,2244)]:(num#num)list` in
  subst [l972sh_cp2,cpold] tm1;;

let l972sh_zf_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
    `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`]
    S2N_HFRK_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  hfrk_kn_at `(conn:int64,s2n_connection_size)` THEN
  hfrk_kn_at `(hs:int64,496)` THEN
  hfrk_kn_at `(sec:int64,952)` THEN
  SUBGOAL_THEN `ALL (\p. FST p + SND p <= s2n_connection_size)
                  [(0,184); (232,48); (568,4); (592,16); (616,40);
                   (664,16); (752,8); (768,16); (856,8); (872,904);
                   (1789,107); (1909,20); (2026,6); (2036,2244)]`
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
      [word 0,4096; word pc,846976; word(pc + 1016080),205832; io:int64,iol;
       sec:int64,8]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HFRK_K1_APART THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (hs:int64,496))
      [word 0,4096; word pc,846976; word(pc + 1016080),205832; io:int64,iol;
       sec:int64,8]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HFRK_K1_APART THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_ikh_zf; s2n_l972sh_W2; s2n_l972_W; ALL_APPEND; ALL] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [hfrk_env_win_tac; ALL_TAC] THENL
   [hfrk_hs_tac; hfrk_hs_tac; hfrk_hs_tac;
    hfrk_field_tac; l972k_out_tac; hfrk_field_tac; hfrk_io_tac;
    hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_sec_tac;
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    (* the ten new regions *)
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_field_tac; hfrk_field_tac; hfrk_field_tac;
    hfrk_field_tac; hfrk_field_tac];;

let S2N_L972SH_ZF = prove(S2N_L972SH_ZF_STMT, l972sh_zf_tac);;

(* the zone of the tail: the hypothesis of the transfer lemmas *)
let S2N_L972SH_ZRIO = prove
 (`!pc tlsb ea el (ka:int64) kl (io:int64) iol eloc
    (regions:(int64#num)list) (live:H->(int64#num)list) (h:H) (conn:int64)
    (sec:int64) (HB:(int64#num)list).
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     MEM (conn,s2n_connection_size) (live h) /\ MEM (sec,952) (live h)
     ==> ALL (\z. ALL (nonoverlapping z) regions \/ EX (contained z) (live h))
           (s2n_ikh_zone conn
              [(0,184); (232,48); (568,4); (592,16); (616,40); (664,16);
               (752,8); (768,16); (856,8); (872,904); (1789,107); (1909,20);
               (2026,6); (2036,2244)]
              [word 0,4096; word pc,846976; word(pc + 1016080),205832;
               io,iol; sec,8]
              (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_srv_apart_fixed" th
    then ASSUME_TAC(MATCH_MP S2N_L972K_KN_RIO th) else NO_TAC) THEN
  MATCH_MP_TAC S2N_L972K_ZONE_RIO THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(fun th -> if is_comb(concl th) && ikh_is_all (concl th)
        then MP_TAC(REWRITE_RULE[ALL] th) else NO_TAC) THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
    EXISTS_TAC `(sec:int64,952)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let l972sh_pkg_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
        `live:H->(int64#num)list`; `h:H`; l972k_msgs; `s:armstate`]
        S2N_L972K_APART_OF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`; l972k_msgs;
        `conn:int64`; l972sh_cp2; hfrk_k; `live:H->(int64#num)list`; `h:H`;
        `s2n_l972k_hb (conn:int64) (s:armstate)`; l972k_sel; `s:armstate`]
        S2N_HFRK_PKG_OF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
         REWRITE_TAC[MEM];
         MATCH_MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_L972K_HB_OWNED)
         THEN FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC];
       DISCH_TAC];;

let l972sh_zf_inst_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`; hfrk_hs_t; hfrk_sec_t; hfrk_iod_t; hfrk_ios_t;
        hfrk_hwm_t; l972k_obd_t; l972k_obs_t; l972k_ohwm_t;
        `s2n_l972k_hb (conn:int64) (s:armstate)`] S2N_L972SH_ZF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN
       FIRST [FIRST_ASSUM ACCEPT_TAC;
              DISCH_TAC THEN
              hfrk_discharge_tac `~(read (memory :> bytes64
                 (word_add conn (word 1872))) (s:armstate) = word 0)` THEN
              ASM_REWRITE_TAC[] THEN NO_TAC;
              DISCH_TAC THEN
              hfrk_discharge_tac `~(read (memory :> bytes64
                 (word_add conn (word 1752))) (s:armstate) = word 0)` THEN
              ASM_REWRITE_TAC[] THEN NO_TAC];
       DISCH_TAC];;

let l972sh_zrio_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
        `kl:num`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `live:H->(int64#num)list`; `h:H`;
        `conn:int64`; hfrk_sec_t; `s2n_l972k_hb (conn:int64) (s:armstate)`]
        S2N_L972SH_ZRIO) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

let l972sh_fresh_fact_tac : tactic =
  TRY(FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_fresh" th
    then ASSUME_TAC(MATCH_MP S2N_L972SH_FRESH_CORE_OF th) else NO_TAC));;

let l972sh_prep_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN l972k_unfold_tac THEN
  hfrk_blocks_tac THEN l972k_stuffers_tac THEN
  l972k_stuffer_facts 1872 THEN l972k_stuffer_facts 1752 THEN
  l972k_bit0_tac THEN l972k_iofacts_tac THEN l972k_outfacts_tac THEN
  l972sh_pkg_tac THEN l972k_ohwm_tac THEN l972k_hbmem_tac THEN
  l972sh_zf_inst_tac THEN l972sh_zrio_tac THEN l972k1_misc_tac THEN
  l972sh_fresh_fact_tac;;

let l972sh_transfer_tac : tactic =
  REWRITE_TAC[s2n_l972sh_kept2] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_IKH_XFER_TAC l972sh_tbl;
         S2N_XFER_TAC l972sh_pend;
         S2N_XFER_TAC l972sh_tie_thm];;

let S2N_L972SH_BLIND2_PROVED = prove(S2N_L972SH_BLIND2_STMT,
  l972sh_prep_tac THEN l972sh_transfer_tac);;

(* the transfer lemma of the configuration relation for the zone *)
let l972sh_cfg_xf : thm =
  let tpl = find (fun (n,_,_) -> n = "CFG_REL") hfrk_templates in
  s2n_l972k_xf_build_rio S2N_HFRK_AGREE_CFG_REL
    (ikh_prove_one l972sh_cp2 hfrk_k l972k_sel tpl);;

let S2N_L972SH_BLIND2_CFG_PROVED = prove(S2N_L972SH_BLIND2_CFG_STMT,
  l972sh_prep_tac THEN S2N_XFER_TAC l972sh_cfg_xf);;
