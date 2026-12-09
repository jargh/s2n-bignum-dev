(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CLASSIFICATION AND TRANSFER LEMMAS OF THE KEPT PARTS OF THE INVARIANT *)
(* FOR THE ZONE OF THE CALL OF s2n_finish_read.                              *)
(*                                                                           *)
(* The generator of s2n_ikh_gen.ml builds, for a zone given by the pieces of *)
(* the connection (CP), the known regions (K) and the stuffers whose blobs   *)
(* are not holes (SEL), the classification lemma of each part (the read set  *)
(* is in the zone) from a template, and from it and the agreement lemma of   *)
(* the part the transfer lemma  zf /\ agreeW /\ facts /\ P s ==> P s'.       *)
(* The templates of that file use the package s2n_ikh_pkg, which has facts   *)
(* about the hashes and the secure crypto parameters that the zone of this   *)
(* call (s2n_hfrk_zone.ml) does not have: the templates of the parts that    *)
(* the call keeps are copied here for the package s2n_hfrk_pkg, with the     *)
(* region of the cipher suite of the secure parameters among the known       *)
(* regions (the fifth candidate of S2N_HFRK_KNOWN_ATOM_TAC), and with the    *)
(* template of the configuration relation for a read set without AWS-LC's    *)
(* region (CFG_REL). The builder hfrk_build_table is the one of              *)
(* ikh_build_table for these templates and the kept parts.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hfrk_zone.ml";;

(* ========================================================================= *)
(* The tactics of the classification lemmas                                  *)
(* ========================================================================= *)

(* the numeric side condition of a field of the connection: the range is   *)
(* inside a piece of the zone (CP is a list of numerals); a range of a     *)
(* symbolic length is decided with the facts of the assumptions            *)
let S2N_HFRK_CONN_SIDE_TAC : tactic =
  FIRST [REWRITE_TAC[EX; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV THEN
         NO_TAC;
         REWRITE_TAC[EX; FST; SND] THEN ASM_ARITH_TAC];;

(* the same for states with many assumptions: no ASM_ARITH_TAC *)
let S2N_HFRK_CONN_SIDE2_TAC : tactic =
  FIRST [REWRITE_TAC[EX; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV THEN
         NO_TAC;
         REWRITE_TAC[EX; FST; SND] THEN
         FIRST_ASSUM(fun th -> MP_TAC th THEN ARITH_TAC)];;

let S2N_HFRK_FIELDS_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
  S2N_HFRK_CONN_SIDE_TAC;;

(* the known regions: the candidates are those of the statement, and the    *)
(* region of the cipher suite of the secure crypto parameters (the fifth)   *)
let S2N_HFRK_KNOWN_ATOM_TAC : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_KNOWN THEN
  FIRST (map (fun b ->
    (EXISTS_TAC b THEN CONJ_TAC THENL
      [REWRITE_TAC[MEM; PAIR_EQ] THEN NO_TAC;
       FIRST [REWRITE_TAC[CONTAINED_REFL] THEN NO_TAC;
              MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN
              CONV_TAC NUM_REDUCE_CONV]]) THEN NO_TAC)
    [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
     `(word(pc + 1016080):int64,205832)`; `(ka:int64,kl:num)`;
     `(io:int64,iol:num)`] @
   [EXISTS_TAC `(read (memory :> bytes64 (word_add conn (word 176)))
                   (s:armstate),8)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MEM; PAIR_EQ] THEN NO_TAC;
      REWRITE_TAC[WORD_ADD_0; CONTAINED_REFL] THEN NO_TAC]]);;

(* the facts of the package, as assumptions (the facts that need the      *)
(* membership of offsets in the list of the stuffers are decided)          *)
let S2N_HFRK_PKG_ASM_TAC : thm -> tactic =
  fun th -> MAP_EVERY ASSUME_TAC (S2N_HFRK_PKG_FACTS th);;

(* a region (word_add P (word K), n) of a block pointed to by P, a pointer *)
(* that is NULL or a block of L (the fact is among the assumptions)        *)
let S2N_HFRK_PTR_TAC : tactic =
  fun (asl,w) ->
    let ex = rand w in
    let r = rand(rand(rator ex)) in
    let (a,_) = dest_pair r in
    let (p,_) = dest_binop `word_add:int64->int64->int64` a in
    let fact = find (fun (_,th) ->
      let c = concl th in
      (is_disj c && (try lhand(lhand c) = p with Failure _ -> false)) ||
      (try (let (m,_) = dest_comb c in
            let (mm,x) = dest_comb m in
            fst(dest_const mm) = "MEM" && (fst(dest_pair x) = p)) with _ ->
              false))
      asl in
    let c = concl(snd fact) in
    let mem = if is_disj c then rand c else c in
    let sz = snd(dest_pair(rand(rator mem))) in
    (DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_PTR_FIELD THEN EXISTS_TAC sz THEN
     ASM_REWRITE_TAC[MEM; PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV) (asl,w);;

let S2N_HFRK_ATOM_TAC : tactic =
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
         S2N_HFRK_CONN_SIDE_TAC;
         S2N_HFRK_PTR_TAC;
         S2N_HFRK_KNOWN_ATOM_TAC];;

let S2N_HFRK_FIELDS_PTR_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
         S2N_HFRK_CONN_SIDE_TAC;
         S2N_HFRK_PTR_TAC];;

let S2N_HFRK_LIST_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN S2N_HFRK_ATOM_TAC;;

let S2N_HFRK_HEAP_TAC (defs:thm list) : tactic =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_HFRK_PKG_FACTS) THEN
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HFRK_ATOM_TAC];;

(* the facts of the shape, the buffers and the package, as assumptions *)
let S2N_HFRK_FACTS_TAC : tactic =
  DISCH_THEN(fun th ->
    let (hp,bf,pk) = (match CONJUNCTS th with
      hp::bf::pk::_ -> (hp,bf,pk) | _ -> failwith "S2N_HFRK_FACTS_TAC") in
    let shape = find (negw_has_head "s2n_int_shape")
                  (CONJUNCTS (REWRITE_RULE[s2n_int_heap] hp)) in
    let shf = CONJUNCTS (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF;
                                      LET_END_DEF; S2N_WORD_ADD_NEST] shape) in
    let pkf = S2N_HFRK_PKG_FACTS pk in
    let bfs = CONJUNCTS (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL;
                           LET_DEF; LET_END_DEF; S2N_WORD_ADD_NEST] bf) in
    let eq5 = find (fun t -> try (rand(concl t) = `word 5:int32`) with _ ->
      false) shf in
    let v5 = CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
               (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
                  (AP_TERM `val:int32->num` eq5)) in
    MAP_EVERY ASSUME_TAC (v5 :: shf @ pkf @ bfs)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

let S2N_HFRK_RANGE_ATOM_TAC : tactic =
  fun (asl,w) ->
    let ex = rand w in
    let r = rand(rand(rator ex)) in
    let (a,_) = dest_pair r in
    let (d,_) = dest_binop `word_add:int64->int64->int64` a in
    let off = Num.int_of_num(dest_numeral(find_term is_numeral d)) in
    let rd32 ofs = parse_term ("val(read (memory :> bytes32 (word_add conn " ^
                             "(word " ^ string_of_int ofs ^ "))) s)") in
    (MATCH_MP_TAC S2N_IKH_ZC_RANGE THEN EXISTS_TAC (rd32 (off + 8)) THEN
     REPEAT CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (rd32 (off + 32)) THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[S2N_RD32_LT];
       REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
       FIRST [FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                    FIRST_ASSUM ACCEPT_TAC)]]) (asl,w);;

let S2N_HFRK_ATOM2_TAC : tactic =
  FIRST [(DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
          S2N_HFRK_CONN_SIDE2_TAC) THEN NO_TAC;
         S2N_HFRK_PTR_TAC THEN NO_TAC;
         S2N_HFRK_KNOWN_ATOM_TAC THEN NO_TAC];;

let S2N_HFRK_LIVE_ATOM_TAC (blk:term) : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_LIVE THEN EXISTS_TAC blk THEN
  REWRITE_TAC[CONTAINED_REFL; PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

(* ========================================================================= *)
(* The templates: the parts that read fields and blocks                      *)
(*                                                                           *)
(* Each template is (name, statement over CP, K, L, SEL, tactic).            *)
(* ========================================================================= *)

(* ========================================================================= *)
(* ========================================================================= *)
(* The templates                                                             *)
(*                                                                           *)
(* Each template is (name, statement over CP, K, L, SEL, tactic).            *)
(* ========================================================================= *)

(* the arguments of the package that is among the assumptions *)
let hfrk_pkg_args (asl:(string*thm)list) : term list =
  snd(strip_comb(concl(snd(find (fun (_,th) ->
    ikh_head_is "s2n_hfrk_pkg" (concl th)) asl))));;

let hfrk_fresh_curve_tac : tactic =
  fun (asl,w) ->
    let args = hfrk_pkg_args asl in
    let sel = el 4 args and pc = el 5 args and ka = el 6 args
    and kl = el 7 args and cfg = el 8 args and ms0 = el 9 args
    and s = el 10 args in
    FIRST (map (fun j ->
      MATCH_MP_TAC S2N_HFRK_ZC_CURVE_PTR THEN
      MAP_EVERY EXISTS_TAC [sel; pc; ka; kl; cfg; ms0; s; mk_small_numeral j]
      THEN ASM_REWRITE_TAC[MEM; PAIR_EQ] THEN NO_TAC) [0;1;2;3]) (asl,w);;

let hfrk_templates : (string * term * tactic) list = [
 "CB",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_cb conn)`,
  S2N_HFRK_FIELDS_TAC [s2n_fpl_cb];

 "HEAP",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_heap conn)`,
  S2N_HFRK_FIELDS_TAC [s2n_fpl_heap];

 "BUFS5",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_bufs conn)`,
  S2N_HFRK_FIELDS_TAC [s2n_fpl_bufs; s2n_fp_stuffer];

 "SCHEME",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_scheme conn)`,
  S2N_HFRK_FIELDS_TAC [s2n_fpl_scheme];

 "ENV",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_env pc)`,
  REWRITE_TAC[s2n_fpl_env; S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN S2N_HFRK_KNOWN_ATOM_TAC;

 "IO",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_io io iol)`,
  REWRITE_TAC[s2n_fpl_io; S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN S2N_HFRK_KNOWN_ATOM_TAC;

 "MAP",
  `s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_map conn s)`,
  DISCH_THEN S2N_HFRK_PKG_ASM_TAC THEN
  REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
              S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
  CONJ_TAC THENL
   [S2N_HFRK_ATOM_TAC;
    MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];

 "SUITE",
  `s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_suite conn s)`,
  S2N_HFRK_HEAP_TAC [s2n_fpl_suite; s2n_fpl_roots; s2n_fpl_pol;
                    s2n_fpl_polbase];

 "CHOICE",
  `s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_choice ms conn s)`,
  S2N_HFRK_HEAP_TAC [s2n_fpl_choice; s2n_fpl_roots; s2n_fp_default_certs;
                    MAP];

 "OUT",
  `s2n_int_heap pc cfg conn (live:H->(int64#num)list) (h:H)
     (ms:(byte list)list) (s:armstate) /\
   s2n_int_bufs conn live h s /\
   s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) ms s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_out conn s)`,
  S2N_HFRK_FACTS_TAC THEN
  REWRITE_TAC[s2n_fpl_out; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_HFRK_ATOM2_TAC; S2N_HFRK_RANGE_ATOM_TAC];

 "SID",
  `s2n_int_sid (conn:int64) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn (CP:(num#num)list) (K:(int64#num)list)
         (L:(int64#num)list) (s2n_fpl_sid conn ms)`,
  DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ch:tls_client_hello`
    ASSUME_TAC) (ISPEC `tls_ms_ch ms` (cases "option")) THENL
   [ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKH_ZC_CONS;
                    S2N_IKH_ZC_NIL] THEN
    S2N_HFRK_ATOM_TAC;
    ASM_CASES_TAC `ms:(byte list)list = []` THENL
     [UNDISCH_TAC `tls_ms_ch ms = SOME (ch:tls_client_hello)` THEN
      ASM_REWRITE_TAC[tls_ms_ch; tls_last_dec; distinctness "option"];
      UNDISCH_TAC `s2n_int_sid conn ms (s:armstate)` THEN
      ASM_REWRITE_TAC[s2n_int_sid; tls_opt_all] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKH_ZC_CONS;
                      S2N_IKH_ZC_NIL] THEN
      CONJ_TAC THENL
       [S2N_HFRK_ATOM_TAC;
        DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
        MP_TAC(SPECL [`word_add (conn:int64) (word
          s2n_connection__session_id_len)`;
                      `s:armstate`] S2N_RD8_LT) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[EX; FST; SND] THEN ARITH_TAC]]];

 "CFG_OK",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_hfrk_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_cfg_ok pc conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_hfrk_pkg" (concl pk) then
      let facts = S2N_HFRK_PKG_FACTS pk in
      let zcrel = find (fun t -> ikh_head_is "s2n_ikh_zc" (concl t) &&
                                 ikh_has_const "s2n_fp_cfg_rel" (concl t))
                       facts in
      FIRST_ASSUM(fun cr ->
        if negw_has_head "s2n_cfg_rel" cr then
          MAP_EVERY ASSUME_TAC
            (MATCH_MP S2N_IKH_ZC_CFGOK_CERTS (CONJ cr zcrel) :: facts)
        else NO_TAC)
    else NO_TAC) THEN
  REWRITE_TAC[s2n_fpl_cfg_ok; s2n_fpl_cfgok_c; s2n_fpl_pol; s2n_fpl_polbase;
              s2n_fpl_env; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HFRK_ATOM_TAC];

 "FRESH",
  `s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate) /\
   s2n_int_fresh conn (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_fresh conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_hfrk_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_HFRK_PKG_FACTS pk) else NO_TAC) THEN
  MP_TAC(MATCH_MP S2N_FRESH_CURVE_PTRS
    (ASSUME `s2n_int_fresh (conn:int64) (ms:(byte list)list)
                           (s:armstate)`)) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_fresh; s2n_fpl_fresh_c; s2n_fpl_fresh_sni;
              s2n_fpl_fresh_curves; s2n_fpl_pol; s2n_fpl_polbase; MAP;
              S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; hfrk_fresh_curve_tac; S2N_HFRK_ATOM_TAC];

 "HEAP_INT",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_hfrk_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_heap_int cfg conn ms s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_hfrk_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_HFRK_PKG_FACTS pk) else NO_TAC) THEN
  REWRITE_TAC[s2n_fpl_heap_int; LET_DEF; LET_END_DEF; S2N_IKH_ZC_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_HFRK_FIELDS_TAC [s2n_fpl_hi_c; s2n_fpl_hi_stuffer];
    (* the roots *)
    REWRITE_TAC[s2n_fpl_roots; LET_DEF; LET_END_DEF; S2N_IKH_ZC_NIL;
                S2N_IKH_ZC_CONS; S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HFRK_ATOM_TAC];
    (* the map *)
    REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
                S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
    CONJ_TAC THENL
     [S2N_HFRK_ATOM_TAC;
      MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
      EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
      ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];
    (* the slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HFRK_ATOM_TAC];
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
    REWRITE_TAC[s2n_fp_foreign; S2N_IKH_ZC_APPEND] THEN ASM_REWRITE_TAC[]];

 "CH",
  `s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (FILTER (\b. ~(MEM b (HB:(int64#num)list)))
        ((live:H->(int64#num)list) (h:H)))
     (SEL:num list) (pc:num) (ka:int64) (kl:num) (cfg:tls_cfg)
     (ms0:(byte list)list) (s:armstate) /\
   s2n_int_ch conn live h (ms:(byte list)list) s /\ ~(conn = word 0) /\
   ALL (\hb. ~(FST hb = word 0)) HB
   ==> s2n_ikh_zc conn CP K (FILTER (\b. ~(MEM b HB)) (live h))
         (s2n_fpl_ch conn ms s)`,
  STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_ch; S2N_IKH_ZC_APPEND; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_NIL; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_HFRK_ATOM_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS] THEN
  FIRST_ASSUM(fun fact -> if is_neg(concl fact) then
    FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_ch" th then
       MAP_EVERY ASSUME_TAC
         (CONJUNCTS (REWRITE_RULE [s2n_int_ch; LET_DEF; LET_END_DEF; fact]
                       th))
       else NO_TAC) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if ikh_head_is "s2n_hfrk_pkg" (concl th) then
    ASSUME_TAC(find (fun t -> ikh_head_is "s2n_ikh_blk_ok" (concl t))
                 (S2N_HFRK_PKG_FACTS th)) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if ikh_head_is "s2n_ikh_blk_ok" (concl th) then
    ASSUME_TAC(REWRITE_RULE
      [ASSUME `val (read (memory :> bytes32
                 (word_add conn (word 2760))) (s:armstate)) =
               LENGTH (LAST (FILTER (\m. ~(m = []) /\
                 HD m = tls_msg_client_hello) (ms:(byte list)list))) - 4`]
      th) else NO_TAC) THEN
  MATCH_MP_TAC S2N_IKH_ZC_BLOCK2 THEN ASM_REWRITE_TAC[];

 "CFG_REL",
  `s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_cfg_rel ka 0 cfg conn s)`,
  S2N_HFRK_HEAP_TAC [s2n_fpl_cfg_rel; s2n_fpl_cfg_rel_c]];;

(* ========================================================================= *)
(* The builder of the transfer lemmas of the zone                            *)
(* ========================================================================= *)

(* the zone of the call: the pieces of the connection that the call does not *)
(* write (the resumption secret at 472, the pointers client and server at    *)
(* 576, the cursors and flags of handshake.io at 1896 and the message        *)
(* number at 2032 are cut out), the first page, the image, its data, the     *)
(* region of the callbacks and the cipher suite pointer of the secure        *)
(* parameters (8 bytes at the pointer at the offset 176 of the connection)   *)
let hfrk_cp =
  `[(0,472); (520,56); (592,1304); (1909,123); (2036,2244)]:(num#num)list`;;
let hfrk_k =
  `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
    io:int64,iol:num;
    read (memory :> bytes64 (word_add conn (word 176))) (s:armstate),8]`;;
let hfrk_sel = `[1632;1672;1712;1752;1816]:num list`;;

(* the parts of the invariant that the call keeps and the table of their    *)
(* agreement lemmas (the parts of s2n_hsl_rest of s2n_ikh_gen.ml)           *)
let hfrk_parts : (string * thm * string) list =
  filter (fun (n,_,_) -> mem n
    ["s2n_srv_env"; "s2n_srv_cb"; "s2n_cfg_ok"; "s2n_srv_out";
     "s2n_hsl_int_bufs_nohio"; "s2n_int_sid"; "s2n_int_ch";
     "s2n_int_choice"; "s2n_int_heap"; "s2n_int_fresh"; "s2n_int_suite";
     "s2n_int_scheme"; "s2n_int_map"; "s2n_srv_heap"]) ikh_parts;;

(* the names of the templates of the kept parts and of the tie *)
let hfrk_needed =
  ["ENV"; "CB"; "CFG_OK"; "OUT"; "BUFS5"; "SID"; "CH"; "CHOICE";
   "HEAP_INT"; "FRESH"; "SUITE"; "SCHEME"; "MAP"; "HEAP"; "IO"];;

(* the transfer lemmas of the kept parts, the lemma of the ties of the       *)
(* region of the callbacks, and the names of the parts that are not covered  *)
let hfrk_build_table (cp:term) (k:term) (sel:term)
    : (string * thm) list * thm option * string list =
  let tpls = filter (fun (n,_,_) -> mem n hfrk_needed) hfrk_templates in
  let (ok,bad) = ikh_prove_all cp k sel tpls in
  let tbl = List.concat (map (fun (n,a,t) ->
      try [n, s2n_ikh_xf_build a (assoc t ok)] with Failure _ -> [])
    hfrk_parts) in
  let tie = (try Some(s2n_ikh_xf_build S2N_AGREE_TIE (assoc "IO" ok))
             with Failure _ -> None) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) tbl then [] else [n ^ " (" ^ t ^ ")"]) hfrk_parts) in
  (tbl, tie, uncovered);;

(* the transfer lemma of a part whose agreement lemma has hypotheses besides *)
(* the agreement of the read set (the equality of the observations of the    *)
(* keys): they are hypotheses of the transfer lemma                          *)
let s2n_hfrk_xf_build (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let extras = filter (fun t -> not (xf_is_agree t)) aants in
  let (r,s,s') = xf_dest_agree agr in
  let q = (match acon with
             Comb(Comb(Const("=",_),_),rr) -> rr
           | _ -> failwith "s2n_hfrk_xf_build: not an equivalence") in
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
  let eq_th = MP a (CONJ ag_th (xf_prove_from facts (list_mk_conj extras))) in
  let res = EQ_MP (SYM eq_th) (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;
