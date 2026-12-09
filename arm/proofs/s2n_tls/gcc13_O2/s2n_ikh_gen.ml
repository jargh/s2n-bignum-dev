(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CLASSIFICATION AND TRANSFER LEMMAS OF THE PARTS OF s2n_hsl_rest FOR A *)
(* ZONE WITH HOLES, GENERATED.                                               *)
(*                                                                           *)
(* Interface. A zone is given by three OCaml terms: CP (a term of type       *)
(* (num#num)list: the pieces of the connection, the complement of the fields *)
(* of the window, e.g. `[(0,1896); (1908,2372)]`), K (the known regions that *)
(* are in the zone, of type (int64#num)list, e.g. the first page, the image, *)
(* its data, (ka,kl), (io,iol)) and SEL (a term of type num list: the        *)
(* offsets of the stuffers of the connection whose blobs are NOT holes,      *)
(* among 1632 header_in, 1672 buffer_in, 1712 in, 1752 out and 1816          *)
(* alert_in). Then                                                           *)
(*                                                                           *)
(* ikh_build_table cp k sel : (string * thm) list * thm option * string list *)
(*                                                                           *)
(* returns the transfer lemmas of the parts of s2n_hsl_rest                  *)
(* (s2n_ikh_xf_build: zf /\ agreement of the window /\ the facts of the      *)
(* package /\ P s ==> P s', one per part, keyed by the name of the part),    *)
(* the lemma of the ties of the callbacks' region (io,iol) if io is in K,    *)
(* and the names of the parts that are NOT covered: the parts whose          *)
(* classification template did not prove, because the part reads a region of *)
(* a hole (it is not blind to the window), or because it is not one of the   *)
(* parts in the list ikh_parts. S2N_IKH_XFER_TAC table applies the lemma of  *)
(* the head of the goal (a part at s') to the assumptions; see               *)
(* s2n_ikh_hio_proof.ml for a complete use.                                  *)
(*                                                                           *)
(* The templates (ikh_templates_all) are classification lemmas over the zone *)
(* s2n_ikh_zone conn CP K L with the facts of the package (s2n_ikh_pkg) as   *)
(* hypotheses where the part reads through pointers; ikh_templates3 (the     *)
(* stored ClientHello) is stated for the list L = FILTER (\b. ~(MEM b HB))   *)
(* (live h) that excludes the holes. The tactic of each template is the one  *)
(* of the generic classification of s2n_inv_zone.ml with the cases of the    *)
(* zone with holes: a field is in a piece (S2N_IKH_ZONE_CONN), a pointer     *)
(* field is in a live block (S2N_IKH_ZONE_PTR_FIELD), a known region         *)
(* (S2N_IKH_ZONE_KNOWN), a range of a stuffer is in its block                *)
(* (S2N_IKH_ZC_RANGE).                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_zone.ml";;

(* ========================================================================= *)
(* The tactics of the classification lemmas                                  *)
(* ========================================================================= *)

(* the numeric side condition of a field of the connection: the range is   *)
(* inside a piece of the zone (CP is a list of numerals); a range of a     *)
(* symbolic length is decided with the facts of the assumptions            *)
let S2N_IKH_CONN_SIDE_TAC : tactic =
  FIRST [REWRITE_TAC[EX; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV THEN
         NO_TAC;
         REWRITE_TAC[EX; FST; SND] THEN ASM_ARITH_TAC];;

(* the same for states with many assumptions: no ASM_ARITH_TAC *)
let S2N_IKH_CONN_SIDE2_TAC : tactic =
  FIRST [REWRITE_TAC[EX; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV THEN
         NO_TAC;
         REWRITE_TAC[EX; FST; SND] THEN
         FIRST_ASSUM(fun th -> MP_TAC th THEN ARITH_TAC)];;

let S2N_IKH_FIELDS_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
  S2N_IKH_CONN_SIDE_TAC;;

(* the known regions: the candidates are those of the statement *)
let S2N_IKH_KNOWN_ATOM_TAC : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_KNOWN THEN
  FIRST (map (fun b ->
    (EXISTS_TAC b THEN CONJ_TAC THENL
      [REWRITE_TAC[MEM; PAIR_EQ] THEN NO_TAC;
       FIRST [REWRITE_TAC[CONTAINED_REFL] THEN NO_TAC;
              MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN
              CONV_TAC NUM_REDUCE_CONV]]) THEN NO_TAC)
    [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
     `(word(pc + 1016080):int64,205832)`; `(ka:int64,kl:num)`;
     `(io:int64,iol:num)`]);;

(* the facts of the package, as assumptions (the facts that need the      *)
(* membership of offsets in the list of the stuffers are decided)          *)
let S2N_IKH_PKG_ASM_TAC : thm -> tactic =
  fun th -> MAP_EVERY ASSUME_TAC (S2N_IKH_PKG_FACTS th);;

(* a region (word_add P (word K), n) of a block pointed to by P, a pointer *)
(* that is NULL or a block of L (the fact is among the assumptions)        *)
let S2N_IKH_PTR_TAC : tactic =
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

let S2N_IKH_ATOM_TAC : tactic =
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
         S2N_IKH_CONN_SIDE_TAC;
         S2N_IKH_PTR_TAC;
         S2N_IKH_KNOWN_ATOM_TAC];;

let S2N_IKH_FIELDS_PTR_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
         S2N_IKH_CONN_SIDE_TAC;
         S2N_IKH_PTR_TAC];;

let S2N_IKH_LIST_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN S2N_IKH_ATOM_TAC;;

let S2N_IKH_HEAP_TAC (defs:thm list) : tactic =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IKH_PKG_FACTS) THEN
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKH_ATOM_TAC];;

(* the facts of the shape, the buffers and the package, as assumptions *)
let S2N_IKH_FACTS_TAC : tactic =
  DISCH_THEN(fun th ->
    let (hp,bf,pk) = (match CONJUNCTS th with
      hp::bf::pk::_ -> (hp,bf,pk) | _ -> failwith "S2N_IKH_FACTS_TAC") in
    let shape = find (negw_has_head "s2n_int_shape")
                  (CONJUNCTS (REWRITE_RULE[s2n_int_heap] hp)) in
    let shf = CONJUNCTS (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF;
                                      LET_END_DEF; S2N_WORD_ADD_NEST] shape) in
    let pkf = S2N_IKH_PKG_FACTS pk in
    let bfs = CONJUNCTS (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL;
                           LET_DEF; LET_END_DEF; S2N_WORD_ADD_NEST] bf) in
    let eq5 = find (fun t -> try (rand(concl t) = `word 5:int32`) with _ ->
      false) shf in
    let v5 = CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
               (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
                  (AP_TERM `val:int32->num` eq5)) in
    MAP_EVERY ASSUME_TAC (v5 :: shf @ pkf @ bfs)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

let S2N_IKH_RANGE_ATOM_TAC : tactic =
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

let S2N_IKH_ATOM2_TAC : tactic =
  FIRST [(DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
          S2N_IKH_CONN_SIDE2_TAC) THEN NO_TAC;
         S2N_IKH_PTR_TAC THEN NO_TAC;
         S2N_IKH_KNOWN_ATOM_TAC THEN NO_TAC];;

let S2N_IKH_LIVE_ATOM_TAC (blk:term) : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_LIVE THEN EXISTS_TAC blk THEN
  REWRITE_TAC[CONTAINED_REFL; PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

(* ========================================================================= *)
(* The templates: the parts that read fields and blocks                      *)
(*                                                                           *)
(* Each template is (name, statement over CP, K, L, SEL, tactic).            *)
(* ========================================================================= *)

let ikh_templates : (string * term * tactic) list = [
 "FIELDS",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_fields conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_fields];

 "HIO",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_hio conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_hio];

 "IN_STATUS",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_in_status conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_in_status];

 "CB",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_cb conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_cb];

 "HEAP",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_heap conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_heap];

 "MISC",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_misc conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_misc];

 "BUFS5",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_bufs conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_bufs; s2n_fp_stuffer];

 "SCHEME",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_scheme conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_scheme];

 "POS",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_pos conn)`,
  S2N_IKH_FIELDS_TAC [s2n_fpl_pos];

 "ENV",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_env pc)`,
  REWRITE_TAC[s2n_fpl_env; S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN S2N_IKH_KNOWN_ATOM_TAC;

 "IO",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_io io iol)`,
  REWRITE_TAC[s2n_fpl_io; S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN S2N_IKH_KNOWN_ATOM_TAC;

 "REL_REC",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_rel_rec conn s)`,
  DISCH_THEN S2N_IKH_PKG_ASM_TAC THEN
  S2N_IKH_FIELDS_PTR_TAC [s2n_fpl_rel_rec];

 "AEAD",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_aead ka kl conn s)`,
  DISCH_THEN S2N_IKH_PKG_ASM_TAC THEN
  S2N_IKH_LIST_TAC [s2n_fpl_aead; s2n_fpl_aead_c];

 "INT_OUT",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_int_out conn s)`,
  DISCH_THEN S2N_IKH_PKG_ASM_TAC THEN
  S2N_IKH_LIST_TAC [s2n_fpl_int_out; s2n_fp_stuffer];

 "SECRETS",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_fpl_secrets conn (ms:(byte list)list))`,
  MP_TAC(SPEC `tls_ms_suite ms` S2N_HL_LE) THEN DISCH_TAC THEN
  S2N_IKH_LIST_TAC [s2n_fpl_secrets; s2n_tls13_secret_slot_gcc13_O2];

 "CFG_REL",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_cfg_rel ka kl cfg conn s)`,
  S2N_IKH_HEAP_TAC [s2n_fpl_cfg_rel; s2n_fpl_cfg_rel_c];

 "MAP",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_map conn s)`,
  DISCH_THEN S2N_IKH_PKG_ASM_TAC THEN
  REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
              S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
  CONJ_TAC THENL
   [S2N_IKH_ATOM_TAC;
    MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];

 "SUITE",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_suite conn s)`,
  S2N_IKH_HEAP_TAC [s2n_fpl_suite; s2n_fpl_roots; s2n_fpl_pol;
                    s2n_fpl_polbase];

 "CHOICE",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_choice ms conn s)`,
  S2N_IKH_HEAP_TAC [s2n_fpl_choice; s2n_fpl_roots; s2n_fp_default_certs;
                    MAP];

 "KEX",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_kex ka kl conn s)`,
  S2N_IKH_HEAP_TAC [s2n_fpl_kex]];;

(* ========================================================================= *)
(* The templates: the parts that read the buffers, the heap and the policy   *)
(* ========================================================================= *)

let ikh_pkg_asm : thm -> tactic = S2N_IKH_PKG_ASM_TAC;;

(* the arguments of the package that is among the assumptions *)
let ikh_pkg_args (asl:(string*thm)list) : term list =
  snd(strip_comb(concl(snd(find (fun (_,th) ->
    ikh_head_is "s2n_ikh_pkg" (concl th)) asl))));;

let ikh_fresh_curve_tac : tactic =
  fun (asl,w) ->
    let args = ikh_pkg_args asl in
    let sel = el 4 args and pc = el 5 args and ka = el 6 args
    and kl = el 7 args and cfg = el 8 args and ms0 = el 9 args
    and s = el 10 args in
    FIRST (map (fun j ->
      MATCH_MP_TAC S2N_IKH_ZC_CURVE_PTR THEN
      MAP_EVERY EXISTS_TAC [sel; pc; ka; kl; cfg; ms0; s; mk_small_numeral j]
      THEN ASM_REWRITE_TAC[MEM; PAIR_EQ] THEN NO_TAC) [0;1;2;3]) (asl,w);;

let ikh_templates2 : (string * term * tactic) list = [
 "PENDING_IN",
  `s2n_int_heap pc cfg conn (live:H->(int64#num)list) (h:H)
     (ms:(byte list)list) (s:armstate) /\
   s2n_int_bufs conn live h s /\
   s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) ms s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_pending_in conn s)`,
  S2N_IKH_FACTS_TAC THEN
  (SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1660)))
                     (s:armstate)) <= 5` ASSUME_TAC THENL
    [MAP_EVERY UNDISCH_TAC
      [`val(read (memory :> bytes32 (word_add conn (word 1660))) (s:armstate))
        <= val(read (memory :> bytes32 (word_add conn (word 1664))) s)`;
       `val(read (memory :> bytes32 (word_add conn (word 1664))) (s:armstate))
        <= val(read (memory :> bytes32 (word_add conn (word 1640))) s)`;
       `val(read (memory :> bytes32 (word_add conn (word 1640))) (s:armstate))
        = 5`] THEN ARITH_TAC;
     ALL_TAC]) THEN
  REWRITE_TAC[s2n_fpl_pending_in; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_IKH_ATOM2_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THENL
     [MATCH_MP_TAC S2N_IKH_ZC_IN_RANGE THEN
      MAP_EVERY EXISTS_TAC
       [`read (memory :> bytes64 (word_add conn (word 1672))) s`;
        `val(read (memory :> bytes32 (word_add conn (word 1680))) s)`;
        `val(read (memory :> bytes32 (word_add conn (word 1720))) s)`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1744)))
                          (s:armstate))` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[S2N_RD32_LT];
        REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                     FIRST_ASSUM ACCEPT_TAC)]];
      S2N_IKH_RANGE_ATOM_TAC]];

 "OUT",
  `s2n_int_heap pc cfg conn (live:H->(int64#num)list) (h:H)
     (ms:(byte list)list) (s:armstate) /\
   s2n_int_bufs conn live h s /\
   s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) ms s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_out conn s)`,
  S2N_IKH_FACTS_TAC THEN
  REWRITE_TAC[s2n_fpl_out; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_IKH_ATOM2_TAC; S2N_IKH_RANGE_ATOM_TAC];

 "SID",
  `s2n_int_sid (conn:int64) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn (CP:(num#num)list) (K:(int64#num)list)
         (L:(int64#num)list) (s2n_fpl_sid conn ms)`,
  DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ch:tls_client_hello`
    ASSUME_TAC) (ISPEC `tls_ms_ch ms` (cases "option")) THENL
   [ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKH_ZC_CONS;
                    S2N_IKH_ZC_NIL] THEN
    S2N_IKH_ATOM_TAC;
    ASM_CASES_TAC `ms:(byte list)list = []` THENL
     [UNDISCH_TAC `tls_ms_ch ms = SOME (ch:tls_client_hello)` THEN
      ASM_REWRITE_TAC[tls_ms_ch; tls_last_dec; distinctness "option"];
      UNDISCH_TAC `s2n_int_sid conn ms (s:armstate)` THEN
      ASM_REWRITE_TAC[s2n_int_sid; tls_opt_all] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_IKH_ZC_CONS;
                      S2N_IKH_ZC_NIL] THEN
      CONJ_TAC THENL
       [S2N_IKH_ATOM_TAC;
        DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
        MP_TAC(SPECL [`word_add (conn:int64) (word
          s2n_connection__session_id_len)`;
                      `s:armstate`] S2N_RD8_LT) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[EX; FST; SND] THEN ARITH_TAC]]];

 "CFG_OK",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_ikh_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_cfg_ok pc conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_ikh_pkg" (concl pk) then
      let facts = S2N_IKH_PKG_FACTS pk in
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
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKH_ATOM_TAC];

 "FRESH",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate) /\
   s2n_int_fresh conn (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_fresh conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_ikh_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IKH_PKG_FACTS pk) else NO_TAC) THEN
  MP_TAC(MATCH_MP S2N_FRESH_CURVE_PTRS
    (ASSUME `s2n_int_fresh (conn:int64) (ms:(byte list)list)
                           (s:armstate)`)) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_fresh; s2n_fpl_fresh_c; s2n_fpl_fresh_sni;
              s2n_fpl_fresh_curves; s2n_fpl_pol; s2n_fpl_polbase; MAP;
              S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ikh_fresh_curve_tac; S2N_IKH_ATOM_TAC];

 "HEAP_INT",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_ikh_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_heap_int cfg conn ms s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_ikh_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IKH_PKG_FACTS pk) else NO_TAC) THEN
  REWRITE_TAC[s2n_fpl_heap_int; LET_DEF; LET_END_DEF; S2N_IKH_ZC_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_IKH_FIELDS_TAC [s2n_fpl_hi_c; s2n_fpl_hi_stuffer];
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
    REWRITE_TAC[s2n_fp_foreign; S2N_IKH_ZC_APPEND] THEN ASM_REWRITE_TAC[]];

 "HASHES",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate) /\
   s2n_int_hashes pc mds mdr ka kl P conn ms fl s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_hashes pc ka kl conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_ikh_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IKH_PKG_FACTS pk) else NO_TAC) THEN
  SUBGOAL_THEN `~(read (memory :> bytes64 (word_add conn (word 1912)))
                    (s:armstate) = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_hashes" th then
       ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_int_hashes; LET_DEF;
                                         LET_END_DEF] th))
       else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (read (memory :> bytes64 (word_add conn (word 1912)))
                       (s:armstate),496) (L:(int64#num)list)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
        can (find_term (fun t -> t = `1912`)) (concl th) then
        DISJ_CASES_THEN2
          (fun h0 -> FIRST_X_ASSUM(fun nz -> CONTR_TAC(MP (NOT_ELIM nz) h0)))
          ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[s2n_fpl_hashes; s2n_fpl_hashes_c; s2n_fpl_roots;
              S2N_IKH_ZC_APPEND; S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (S2N_IKH_LIVE_ATOM_TAC
           `(read (memory :> bytes64 (word_add conn (word 1912)))
               (s:armstate),496)` THEN NO_TAC);
         S2N_IKH_ATOM_TAC]];;

let ikh_templates3 : (string * term * tactic) list = [
 "CH",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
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
   [REPEAT CONJ_TAC THEN S2N_IKH_ATOM_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS] THEN
  FIRST_ASSUM(fun fact -> if is_neg(concl fact) then
    FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_ch" th then
       MAP_EVERY ASSUME_TAC
         (CONJUNCTS (REWRITE_RULE [s2n_int_ch; LET_DEF; LET_END_DEF; fact]
                       th))
       else NO_TAC) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if ikh_head_is "s2n_ikh_pkg" (concl th) then
    ASSUME_TAC(find (fun t -> ikh_head_is "s2n_ikh_blk_ok" (concl t))
                 (S2N_IKH_PKG_FACTS th)) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if ikh_head_is "s2n_ikh_blk_ok" (concl th) then
    ASSUME_TAC(REWRITE_RULE
      [ASSUME `val (read (memory :> bytes32
                 (word_add conn (word 2760))) (s:armstate)) =
               LENGTH (LAST (FILTER (\m. ~(m = []) /\
                 HD m = tls_msg_client_hello) (ms:(byte list)list))) - 4`]
      th) else NO_TAC) THEN
  MATCH_MP_TAC S2N_IKH_ZC_BLOCK2 THEN ASM_REWRITE_TAC[]];;

let ikh_templates_all = ikh_templates @ ikh_templates2 @ ikh_templates3;;

(* ========================================================================= *)
(* The generator                                                             *)
(* ========================================================================= *)

let ikh_inst (cp:term) (k:term) (sel:term) (tm:term) : term =
  vsubst [cp,`CP:(num#num)list`; k,`K:(int64#num)list`;
          sel,`SEL:num list`] tm;;

let ikh_prove_one (cp:term) (k:term) (sel:term)
    ((name,tm,tac):string * term * tactic) : thm =
  let tm' = ikh_inst cp k sel tm in
  let th = prove(tm',tac) in
  GENL (frees (concl th)) th;;

(* all the lemmas of a list of templates; the names of those that fail *)
let ikh_prove_all (cp:term) (k:term) (sel:term)
    (tpls:(string * term * tactic) list)
    : (string * thm) list * string list =
  let res = map (fun ((name,_,_) as t) ->
    (name, (try Some (ikh_prove_one cp k sel t)
            with e -> (Printf.printf "ikh: %s failed: %s\n%!" name
                        (match e with Failure s -> s
                                    | Stack_overflow -> "Stack_overflow"
                                    | _ -> "exception"); None)))) tpls in
  (List.concat (map (fun (n,r) -> match r with Some th -> [n,th]
                                              | None -> []) res),
   List.concat (map (fun (n,r) -> match r with None -> [n] | Some _ -> [])
                  res));;

(* ========================================================================= *)
(* The transfer lemmas                                                       *)
(* ========================================================================= *)

let S2N_IKH_AGREE_BUFS5 = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_bufs conn) s s'
     ==> (s2n_hsl_int_bufs_nohio conn live h s' <=>
          s2n_hsl_int_bufs_nohio conn live h s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_bufs; s2n_fp_stuffer]
   [s2n_hsl_int_bufs_nohio; s2n_int_stuffer; ALL] []);;

(* the lemma  zf /\ agreeW /\ facts /\ P s ==> P s'  for a part P with an    *)
(* agreement lemma and a classification lemma for the zone of the window     *)
let s2n_ikh_xf_build (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let (r,s,s') = xf_dest_agree agr in
  let (q',q,use_eq) =
    (match acon with
       Comb(Comb(Const("=",_),l),rr) -> (l,rr,true)
     | _ -> (acon, last aants, false)) in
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
  let ant = list_mk_conj ([zf; agw] @ zants1 @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and agw_th = el 1 facts in
  let zca = ISPECL (zargs @ [w; r; s; s']) S2N_IKH_ZC_AGREE in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th agw_th)) in
  let eq_th = MP a ag_th in
  let res = if use_eq then EQ_MP (SYM eq_th) (last facts)
            else MP eq_th (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

(* the parts of s2n_hsl_rest (and s2n_int_hio, s2n_srv_in_status,         *)
(* s2n_drv_secrets): the head of the part, its agreement lemma, and the   *)
(* classification template of its read set                                *)
let ikh_parts : (string * thm * string) list = [
  "s2n_srv_env", S2N_AGREE_ENV, "ENV";
  "s2n_srv_fields_in", S2N_AGREE_FIELDS_IN, "FIELDS";
  "s2n_srv_pending_in_h", S2N_AGREE_PENDING_IN_H, "PENDING_IN";
  "s2n_srv_cb", S2N_AGREE_CB, "CB";
  "s2n_cfg_rel", S2N_AGREE_CFG_REL, "CFG_REL";
  "s2n_cfg_ok", S2N_AGREE_CFG_OK, "CFG_OK";
  "s2n_srv_out", S2N_AGREE_OUT, "OUT";
  "s2n_rel_rec", S2N_AGREE_REL_REC, "REL_REC";
  "s2n_hsl_int_bufs_nohio", S2N_IKH_AGREE_BUFS5, "BUFS5";
  "s2n_int_sid", S2N_AGREE_SID, "SID";
  "s2n_int_ch", S2N_AGREE_CH, "CH";
  "s2n_int_misc", S2N_AGREE_MISC, "MISC";
  "s2n_int_hashes", S2N_AGREE_HASHES, "HASHES";
  "s2n_int_secrets", S2N_AGREE_SECRETS, "SECRETS";
  "s2n_int_choice", S2N_AGREE_CHOICE, "CHOICE";
  "s2n_int_aead", S2N_AGREE_AEAD, "AEAD";
  "s2n_int_kex", S2N_AGREE_KEX, "KEX";
  "s2n_int_heap", S2N_AGREE_HEAP_INT, "HEAP_INT";
  "s2n_int_fresh", S2N_AGREE_FRESH, "FRESH";
  "s2n_int_suite", S2N_AGREE_SUITE, "SUITE";
  "s2n_int_scheme", S2N_AGREE_SCHEME, "SCHEME";
  "s2n_int_out", S2N_AGREE_INT_OUT, "INT_OUT";
  "s2n_int_map", S2N_AGREE_MAP, "MAP";
  "s2n_srv_heap", S2N_AGREE_HEAP, "HEAP";
  "s2n_srv_pos_ok", S2N_AGREE_POS_OK, "POS";
  "s2n_srv_fl_pos", S2N_AGREE_FL_POS, "POS";
  "s2n_int_hio", S2N_AGREE_HIO, "HIO";
  "s2n_srv_in_status", S2N_AGREE_IN_STATUS, "IN_STATUS";
  "s2n_drv_secrets", S2N_AGREE_DRV_SECRETS, "SECRETS"];;

(* the transfer lemmas of a zone: (CP, K, SEL) as terms; the parts whose   *)
(* read sets are not in the zone are returned (the lemmas that do not      *)
(* prove): they have to be proved by hand                                  *)
let ikh_build_table (cp:term) (k:term) (sel:term)
    : (string * thm) list * thm option * string list =
  let (ok,bad) = ikh_prove_all cp k sel ikh_templates_all in
  let tbl = List.concat (map (fun (n,a,t) ->
      try [n, s2n_ikh_xf_build a (assoc t ok)] with Failure _ -> [])
    ikh_parts) in
  let tie = (try Some(s2n_ikh_xf_build S2N_AGREE_TIE (assoc "IO" ok))
             with Failure _ -> None) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) tbl then [] else [n ^ " (" ^ t ^ ")"]) ikh_parts) in
  (tbl, tie, uncovered);;

(* the transfer tactic: the lemma of the head of the goal, from a table *)
let S2N_IKH_XFER_TAC (tbl:(string * thm) list) : tactic =
  fun (asl,w) ->
    let (h,_) = strip_comb w in
    let name = (try fst(dest_const h)
                with Failure _ -> failwith "S2N_IKH_XFER_TAC: head") in
    let xf = (try assoc name tbl
              with Failure _ ->
                failwith ("S2N_IKH_XFER_TAC: no lemma for " ^ name)) in
    S2N_XFER_TAC xf (asl,w);;

(* ========================================================================= *)
(* The transfer lemmas for the statements of the read driver                 *)
(*                                                                           *)
(* s2n_ikh_xf_build_rio and ikh_build_table_rio are the variants of          *)
(* s2n_ikh_xf_build and ikh_build_table for states that agree outside the    *)
(* window W except on the free bytes of the allocator (s2n_rio_blind of      *)
(* s2n_rio_kblind_spec.ml): the lemma has the hypotheses zf, the agreement   *)
(* of the bytes in the form of the definition of s2n_rio_blind (with the     *)
(* regions of the allocator and the list lv of its live blocks), the         *)
(* hypothesis of S2N_IKH_ZONE_RIO on the zone, the facts of the package and  *)
(* P s; the conclusion is P s'. S2N_XFER_TAC and S2N_IKH_XFER_TAC apply it   *)
(* as before.                                                                *)
(* ========================================================================= *)

let s2n_ikh_xf_build_rio (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let (r,s,s') = xf_dest_agree agr in
  let (q',q,use_eq) =
    (match acon with
       Comb(Comb(Const("=",_),l),rr) -> (l,rr,true)
     | _ -> (acon, last aants, false)) in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let regions = mk_var("regions_x",`:(int64#num)list`) in
  let lv = mk_var("lv_x",`:(int64#num)list`) in
  let zf = list_mk_icomb "s2n_ikh_zf" (zargs @ [w]) in
  let zone = list_mk_icomb "s2n_ikh_zone" zargs in
  let zrio = vsubst [zone,`ZN:(int64#num)list`;
                     regions,`regions:(int64#num)list`;
                     lv,`lv:(int64#num)list`]
    `ALL (\z:int64#num.
            ALL (nonoverlapping z) regions \/ EX (contained z) lv) ZN` in
  let bag = vsubst [w,`W:(int64#num)list`;
                    regions,`regions:(int64#num)list`;
                    lv,`lv:(int64#num)list`; s,`s:armstate`; s',`s':armstate`]
    `!a:int64. ALL (nonoverlapping (a,1)) W /\
               (ALL (nonoverlapping (a,1)) regions \/
                EX (contained (a,1)) lv)
               ==> read (memory :> bytes8 a) s' =
                   read (memory :> bytes8 a) s` in
  let ant = list_mk_conj ([zf; bag; zrio] @ zants1 @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and bag_th = el 1 facts and zrio_th = el 2 facts in
  let zca = ISPECL (zargs @ [w; r; s; s'; regions; lv]) S2N_IKH_ZC_AGREE_RIO in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th (CONJ zrio_th bag_th))) in
  let eq_th = MP a ag_th in
  let res = if use_eq then EQ_MP (SYM eq_th) (last facts)
            else MP eq_th (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

let ikh_build_table_rio (cp:term) (k:term) (sel:term)
    : (string * thm) list * thm option * string list =
  let (ok,bad) = ikh_prove_all cp k sel ikh_templates_all in
  let tbl = List.concat (map (fun (n,a,t) ->
      try [n, s2n_ikh_xf_build_rio a (assoc t ok)] with Failure _ -> [])
    ikh_parts) in
  let tie = (try Some(s2n_ikh_xf_build_rio S2N_AGREE_TIE (assoc "IO" ok))
             with Failure _ -> None) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) tbl then [] else [n ^ " (" ^ t ^ ")"]) ikh_parts) in
  (tbl, tie, uncovered);;

(* ========================================================================= *)
(* The facts of the environment that the windows need                        *)
(* ========================================================================= *)

let S2N_IKH_ENV_FACTS_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let hyp = mk_conj(env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  let concl_ =
    `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h) /\
     ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
         (s2n_negw_known pc ka kl io iol) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_negw_known pc ka kl io iol))
         (live h)` in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let S2N_IKH_ENV_FACTS = prove(S2N_IKH_ENV_FACTS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  negw_env_facts_tac THEN
  (SUBGOAL_THEN `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_ALL_CONTAINED THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h)`
     ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_PAIRWISE THEN
     MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `EX (contained (conn:int64,s2n_connection_size))
                    (regions:(int64#num)list)` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       `(conn:int64,s2n_connection_size)`] S2N_NEGW_LIVE_CONTAINED) THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;
