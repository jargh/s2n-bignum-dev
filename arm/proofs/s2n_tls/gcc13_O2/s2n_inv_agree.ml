(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE AGREEMENT FRAMEWORK of the invariant of the top-level statement: the  *)
(* infrastructure (the agreement of two states on a list of regions, the     *)
(* tactics that prove that a part of the invariant has the same truth value  *)
(* at two states that agree on its read set) and the helper lemmas for the   *)
(* recursive readers of the configuration (the suites, the codes, the chains *)
(* of certificates, the domain-name map), whose read sets are the functions  *)
(* s2n_fp_* of toplevel_foot.ml.                                             *)
(*                                                                           *)
(* s2n_agree R s s' says that the states s and s' have the same contents on  *)
(* every region of the list R. A part P of the invariant that reads memory   *)
(* has a read set s2n_fpl_P (s2n_inv_foot.ml), the list of the regions that  *)
(* it reads with the pointers followed from the state s, and a lemma         *)
(* s2n_agree (s2n_fpl_P args s) s s' ==> (P args s' <=> P args s). The proof *)
(* is one tactic, S2N_AGREE_LEAF_TAC: the agreement is expanded into one     *)
(* equation per region, every read of the definition is turned into a read   *)
(* of a region (S2N_RD_NORM), the helper lemmas for the recursive readers    *)
(* are applied to the agreement facts they need (S2N_DERIVE_TAC), and the    *)
(* rewriting turns each read at s' into the read at s. A part that reads a   *)
(* region that its read set does not list does not go through: the lists     *)
(* are exact (up to the extents that bound the lengths that depend on the    *)
(* state).                                                                   *)
(*                                                                           *)
(* S2N_AGREE_OUTSIDE and S2N_FP_BLIND_OF_AGREE turn the agreement into       *)
(* blindness: a state that has P keeps it when the bytes outside a list of   *)
(* regions W change, if the read set is apart from W.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_foot.ml";;

(* ----------------------------------------------------------------------- *)
(* AGREEMENT OF TWO STATES ON A LIST OF REGIONS, and the way a change      *)
(* outside a footprint is such an agreement.                               *)
(* ----------------------------------------------------------------------- *)

let s2n_agree = new_definition
 `s2n_agree (R:(int64#num)list) (s:armstate) (s':armstate) <=>
    ALL (\r. read (memory :> bytes r) s' = read (memory :> bytes r) s) R`;;

let S2N_AGREE_NIL = prove
 (`!(s:armstate) (s':armstate). s2n_agree [] s s'`,
  REWRITE_TAC[s2n_agree; ALL]);;

let S2N_AGREE_CONS = prove
 (`!(r:int64#num) R (s:armstate) (s':armstate).
     s2n_agree (CONS r R) s s' <=>
     read (memory :> bytes r) s' = read (memory :> bytes r) s /\
     s2n_agree R s s'`,
  REWRITE_TAC[s2n_agree; ALL]);;

let S2N_AGREE_APPEND = prove
 (`!(A:(int64#num)list) B (s:armstate) (s':armstate).
     s2n_agree (APPEND A B) s s' <=> s2n_agree A s s' /\ s2n_agree B s s'`,
  REWRITE_TAC[s2n_agree; ALL_APPEND]);;

let S2N_AGREE_MEM = prove
 (`!(L:(int64#num)list) (r:int64#num) (s:armstate) (s':armstate).
     s2n_agree L s s' /\ MEM r L
     ==> read (memory :> bytes r) s' = read (memory :> bytes r) s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; S2N_AGREE_CONS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_AGREE_SYM = prove
 (`!(R:(int64#num)list) (s:armstate) (s':armstate).
     s2n_agree R s s' ==> s2n_agree R s' s`,
  REWRITE_TAC[s2n_agree] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(SYM(CONJUNCT1 th)) THEN
                       ASSUME_TAC(CONJUNCT2 th)) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_ALL_LIST_OF_SEQ = prove
 (`!(P:A->bool) f n. ALL P (list_of_seq f n) <=> (!i. i < n ==> P (f i))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[LT]);;

let S2N_RD8 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RD16 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RD32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)`,
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RD64 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)`,
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RDLIST = prove
 (`!(a:int64) n (s:armstate).
     read (memory :> bytelist(a,n)) s =
     bytelist_of_num n (read (memory :> bytes(a,n)) s)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; through; read]);;

let S2N_AGREE_READ8 = prove
 (`!(L:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     s2n_agree L s s' /\ MEM (a,1) L
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RD8] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_AGREE_MEM THEN EXISTS_TAC `L:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;

let S2N_AGREE_READ16 = prove
 (`!(L:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     s2n_agree L s s' /\ MEM (a,2) L
     ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RD16] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_AGREE_MEM THEN EXISTS_TAC `L:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;

let S2N_AGREE_READ32 = prove
 (`!(L:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     s2n_agree L s s' /\ MEM (a,4) L
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RD32] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_AGREE_MEM THEN EXISTS_TAC `L:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;

let S2N_AGREE_READ64 = prove
 (`!(L:(int64#num)list) (a:int64) (s:armstate) (s':armstate).
     s2n_agree L s s' /\ MEM (a,8) L
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_AGREE_MEM THEN EXISTS_TAC `L:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;


let S2N_AGREE_BYTES_0 = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(a,0)) s' = read (memory :> bytes(a,0)) s`,
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8; LT]);;

let S2N_AGREE_TRANSFER = prove
 (`!(R:(int64#num)list) (f:int64#num->num) (s:armstate) (s':armstate).
     s2n_agree R s s' /\ ALL (\r. read (memory :> bytes r) s = f r) R
     ==> ALL (\r. read (memory :> bytes r) s' = f r) R`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; S2N_AGREE_CONS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:int64#num->num`; `s:armstate`;
                                `s':armstate`]) THEN
  ASM_REWRITE_TAC[]);;

let ALL_MONO_LIST = prove
 (`!(P:A->bool) Q l. (!x. P x ==> Q x) /\ ALL P l ==> ALL Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[]);;

let S2N_AGREE_REGION = prove
 (`!(a:int64) n (W:(int64#num)list) (s:armstate) (s':armstate).
     (!x:int64. ALL (nonoverlapping (x,1)) W
                ==> read (memory :> bytes8 x) s' =
                    read (memory :> bytes8 x) s) /\
     ALL (\w. nonoverlapping w (a,n)) W
     ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`\w:int64#num. nonoverlapping w (a:int64,n:num)`;
                 `nonoverlapping (word_add (a:int64) (word (i:num)),1)`;
                 `W:(int64#num)list`] ALL_MONO_LIST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:int64#num` THEN BETA_TAC THEN
    DISCH_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64),(n:num)` THEN ASM_SIMP_TAC[CONTAINED_BYTE];
    SIMP_TAC[]]);;

let S2N_AGREE_REGION_P = prove
 (`!(r:int64#num) (W:(int64#num)list) (s:armstate) (s':armstate).
     (!x:int64. ALL (nonoverlapping (x,1)) W
                ==> read (memory :> bytes8 x) s' =
                    read (memory :> bytes8 x) s) /\
     ALL (\w. nonoverlapping w r) W
     ==> read (memory :> bytes r) s' = read (memory :> bytes r) s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN ACCEPT_TAC S2N_AGREE_REGION);;

let ALL_CONJ_LIST = prove
 (`!(P:A->bool) Q l. ALL (\x. P x /\ Q x) l <=> ALL P l /\ ALL Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  CONV_TAC TAUT);;

let ALL_NONOV_CONS = prove
 (`!(W:(int64#num)list) (r:int64#num) R.
     ALL (\w. ALL (nonoverlapping w) (CONS r R)) W
     ==> ALL (\w. nonoverlapping w r) W /\
         ALL (\w. ALL (nonoverlapping w) R) W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALL_CONJ_LIST] THEN
  CONV_TAC TAUT);;

let S2N_AGREE_OUTSIDE = prove
 (`!(W:(int64#num)list) (s:armstate) (s':armstate) (R:(int64#num)list).
     (!a:int64. ALL (nonoverlapping (a,1)) W
                ==> read (memory :> bytes8 a) s' =
                    read (memory :> bytes8 a) s) /\
     ALL (\w. ALL (nonoverlapping w) R) W
     ==> s2n_agree R s s'`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_AGREE_NIL] THEN
  STRIP_TAC THEN REWRITE_TAC[S2N_AGREE_CONS] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALL_NONOV_CONS) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_AGREE_REGION_P THEN EXISTS_TAC `W:(int64#num)list` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let s2n_fp_blind = new_definition
 `s2n_fp_blind (J:armstate->bool) (W:(int64#num)list) (s:armstate) <=>
    !s':armstate.
      (!a:int64. ALL (nonoverlapping (a,1)) W
                 ==> read (memory :> bytes8 a) s' =
                     read (memory :> bytes8 a) s)
      ==> J s'`;;

let S2N_FP_BLIND_OF_AGREE = prove
 (`!(J:armstate->bool) (R:(int64#num)list) (W:(int64#num)list) (s:armstate).
     J s /\
     (!s':armstate. s2n_agree R s s' ==> (J s' <=> J s)) /\
     ALL (\w. ALL (nonoverlapping w) R) W
     ==> s2n_fp_blind J W s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_fp_blind] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_agree (R:(int64#num)list) s s'` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AGREE_OUTSIDE THEN EXISTS_TAC `W:(int64#num)list` THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* a region inside a region on which the states agree: at a constant      *)
(* address (the data of the image) and at a pointer plus an offset         *)

let S2N_AGREE_SUB_NUM = prove
 (`!(s:armstate) (s':armstate) c n e m.
     read (memory :> bytes(word c:int64,n)) s' =
     read (memory :> bytes(word c:int64,n)) s /\
     c <= e /\ e + m <= c + n
     ==> read (memory :> bytes(word e:int64,m)) s' =
         read (memory :> bytes(word e:int64,m)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_add (word e:int64) (word j) =
                word_add (word c) (word((e - c) + j))`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `(e - c) + j`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]]);;

let S2N_AGREE_SUBREG = prove
 (`!(s:armstate) (s':armstate) (a:int64) k n m.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s' =
         read (memory :> bytes(word_add a (word k),m)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k + j`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* ----------------------------------------------------------------------- *)
(* THE TACTICS that prove the agreement lemmas.                            *)
(* ----------------------------------------------------------------------- *)

let S2N_RD_NORM = [S2N_RD8; S2N_RD16; S2N_RD32; S2N_RD64; S2N_RDLIST];;

let S2N_DERIVE_TAC (lemmas:thm list) : tactic =
  fun (asl,w) ->
    let hyps = map snd asl in
    let is_lemma th = is_imp (snd(strip_forall(concl th))) in
    let facts = filter (fun th -> not(is_lemma th)) hyps in
    let ihs = filter is_lemma hyps in
    let step pool =
      List.concat (map (fun th ->
         List.concat (mapfilter (fun l -> CONJUNCTS (MATCH_MP l th)) pool))
         facts) in
    let (res1,concrete1) = partition is_lemma (step (lemmas @ ihs)) in
    let concrete2 = if res1 = [] then [] else step res1 in
    MAP_EVERY ASSUME_TAC (concrete1 @ concrete2) (asl,w);;

(* the leaf tactic, version 2: the agreement atoms stay among the           *)
(* assumptions (the helper lemmas are applied to them) and their expansions *)
(* into equations on regions are added                                      *)

let is_agree_atom th =
  try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_agree"
  with Failure _ -> false;;

(* the reads of a region inside a region on which the states agree: for    *)
(* each read  read (memory :> bytes (word_add a (word k),m)) s'  of the     *)
(* goal and each agreement equation on (a,n) among the assumptions with     *)
(* k + m <= n, the equation for the inner region (S2N_AGREE_SUBREG)         *)

let s2n_dest_read_bytes tm =
  let (rc,st) = dest_comb tm in
  let (rd,c) = dest_comb rc in
  if fst(dest_const rd) <> "read" then failwith "s2n_dest_read_bytes" else
  let (_,bt) = dest_comb c in
  let (bn,pr) = dest_comb bt in
  if fst(dest_const bn) <> "bytes" then failwith "s2n_dest_read_bytes" else
  let (a,n) = dest_pair pr in
  (a,n,st);;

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
      let (b,wk) = dest_binop `word_add:int64->int64->int64` a' in
      let k = rand wk in
      let (th,a,n,s,s') = find (fun (_,a,_,_,s') -> a = b && s' = st) eqs in
      let le = ARITH_RULE (mk_binop `(<=):num->num->bool`
                 (mk_binop `(+):num->num->num` k m) n) in
      MP (SPECL [s; s'; a; k; n; m] S2N_AGREE_SUBREG) (CONJ th le) in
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

(* ----------------------------------------------------------------------- *)
(* AGREEMENT for the recursive readers of the configuration.               *)
(* ----------------------------------------------------------------------- *)

let S2N_AGREE_BE16 = prove
 (`!(s:armstate) (s':armstate) (a:int64).
     s2n_agree (s2n_fp_be16 a) s s' ==> s2n_rd_be16 a s' = s2n_rd_be16 a s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fp_be16; S2N_AGREE_CONS; S2N_AGREE_NIL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_rd_be16; S2N_RD8] THEN ASM_REWRITE_TAC[]);;

let S2N_AGREE_DEFAULT_CERTS = prove
 (`!(s:armstate) (s':armstate) (config:int64).
     s2n_agree (s2n_fp_default_certs config) s s'
     ==> s2n_default_certs config s' = s2n_default_certs config s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_default_certs; MAP; S2N_RD64] THEN ASM_REWRITE_TAC[]);;


let S2N_SUITES_AGREE = prove
 (`!(s:armstate) (s':armstate) cs (arr:int64).
     s2n_agree (s2n_fp_suites arr cs s) s s'
     ==> (s2n_suites_rel arr cs s' <=> s2n_suites_rel arr cs s) /\
         s2n_fp_suites arr cs s' = s2n_fp_suites arr cs s`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_fp_suites; s2n_suites_rel] THEN GEN_TAC THEN
  S2N_AGREE_BODY_TAC [] [] [S2N_AGREE_BE16]);;

(* a159 scratch: more helper lemmas *)

let S2N_CODES_AGREE = prove
 (`!(s:armstate) (s':armstate) cs (arr:int64).
     s2n_agree (s2n_fp_codes arr cs s) s s'
     ==> (s2n_codes_rel arr cs s' <=> s2n_codes_rel arr cs s) /\
         s2n_fp_codes arr cs s' = s2n_fp_codes arr cs s`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_fp_codes; s2n_codes_rel] THEN GEN_TAC THEN
  S2N_AGREE_BODY_TAC [] [] []);;

let S2N_READ_CODES_AGREE = prove
 (`!(s:armstate) (s':armstate) n (arr:int64).
     s2n_agree (s2n_fp_read_codes arr n s) s s'
     ==> s2n_read_codes arr n s' = s2n_read_codes arr n s /\
         s2n_fp_read_codes arr n s' = s2n_fp_read_codes arr n s`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_fp_read_codes; s2n_read_codes] THEN GEN_TAC THEN
  S2N_AGREE_BODY_TAC [] [] []);;

let S2N_CHAIN_AGREE = prove
 (`!(s:armstate) (s':armstate) cs (link:int64).
     s2n_agree (s2n_fp_chain link cs s) s s'
     ==> (s2n_chain_rel link cs s' <=> s2n_chain_rel link cs s) /\
         s2n_fp_chain link cs s' = s2n_fp_chain link cs s`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_fp_chain; s2n_chain_rel] THEN GEN_TAC THEN
  S2N_AGREE_BODY_TAC [] [] []);;

(* a159 scratch: certificates and the domain-name map *)

let S2N_CERT_AGREE = prove
 (`!(s:armstate) (s':armstate) pkv ka kl schemes t (chk:int64) cert.
     read (memory :> bytes(ka,kl)) s' = read (memory :> bytes(ka,kl)) s
     ==> s2n_agree (s2n_fp_cert chk cert s) s s'
     ==> (s2n_cert_rel pkv ka kl schemes t chk cert s' <=>
          s2n_cert_rel pkv ka kl schemes t chk cert s) /\
         s2n_fp_cert chk cert s' = s2n_fp_cert chk cert s`,
  S2N_AGREE_LEAF_TAC [s2n_fp_cert] [s2n_cert_rel; s2n_fp_cert]
    [S2N_CHAIN_AGREE]);;

(* a159 scratch: certs list and the domain-name map *)

let S2N_CERTS_AGREE = prove
 (`!(s:armstate) (s':armstate) pkv ka kl schemes ps (cs:tls_cert list).
     read (memory :> bytes(ka,kl)) s' = read (memory :> bytes(ka,kl)) s
     ==> s2n_agree (s2n_fp_certs ps cs s) s s'
     ==> (s2n_certs_rel pkv ka kl schemes ps cs s' <=>
          s2n_certs_rel pkv ka kl schemes ps cs s) /\
         s2n_fp_certs ps cs s' = s2n_fp_certs ps cs s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
    REWRITE_TAC[s2n_certs_rel; s2n_fp_certs];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THENL
     [REWRITE_TAC[s2n_certs_rel; s2n_fp_certs];
      REWRITE_TAC[s2n_certs_rel; s2n_fp_certs] THEN
      S2N_AGREE_BODY_TAC [] []
       [S2N_CERT_AGREE]]]);;

(* ----------------------------------------------------------------------- *)
(* AGREEMENT for the certificates, the domain-name map and the             *)
(* configuration.                                                          *)
(* ----------------------------------------------------------------------- *)

let S2N_FP_CERT_AGREE = prove
 (`!(s:armstate) (s':armstate) (chk:int64) cert.
     s2n_agree (s2n_fp_cert chk cert s) s s'
     ==> s2n_fp_cert chk cert s' = s2n_fp_cert chk cert s`,
  S2N_AGREE_LEAF_TAC [s2n_fp_cert] [s2n_fp_cert]
    [S2N_CHAIN_AGREE]);;

let S2N_FP_CERTS_AGREE = prove
 (`!(s:armstate) (s':armstate) ps (cs:tls_cert list).
     s2n_agree (s2n_fp_certs ps cs s) s s'
     ==> s2n_fp_certs ps cs s' = s2n_fp_certs ps cs s`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
    REWRITE_TAC[s2n_fp_certs];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THENL
     [REWRITE_TAC[s2n_fp_certs];
      REWRITE_TAC[s2n_fp_certs] THEN
      S2N_AGREE_BODY_TAC [] []
       [S2N_FP_CERT_AGREE]]]);;

let S2N_MAP_ENTRY_AGREE = prove
 (`!(s:armstate) (s':armstate) (tbl:int64) n (config:int64).
     s2n_agree (s2n_fp_default_certs config) s s'
     ==> s2n_agree (s2n_fp_map_entry tbl n s) s s'
     ==> (s2n_map_entry_ok tbl n config s' <=>
          s2n_map_entry_ok tbl n config s) /\
         s2n_fp_map_entry tbl n s' = s2n_fp_map_entry tbl n s`,
  S2N_AGREE_CASE_TAC
   `read (memory :> bytes32
      (word_add (word_add tbl (word (48 * n)))
                (word (s2n_map_entry__key + s2n_blob__size)))) (s:armstate) =
    word 0`
   [s2n_fp_map_entry; s2n_fp_default_certs]
   [s2n_map_entry_ok; s2n_fp_map_entry; ALL] []);;

let S2N_MAP_ONLY_AGREE = prove
 (`!(s:armstate) (s':armstate) n (tbl:int64) (config:int64).
     s2n_agree (s2n_fp_default_certs config) s s'
     ==> s2n_agree (s2n_fp_map_only tbl n s) s s'
     ==> (s2n_map_only tbl n config s' <=> s2n_map_only tbl n config s) /\
         s2n_fp_map_only tbl n s' = s2n_fp_map_only tbl n s`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_fp_map_only; s2n_map_only] THEN REPEAT GEN_TAC THEN
  S2N_AGREE_BODY_TAC [] []
   [S2N_MAP_ENTRY_AGREE]);;

(* the lists alone: they do not depend on the default certificates *)

let S2N_FP_MAP_ENTRY_EQ = prove
 (`!(s:armstate) (s':armstate) (tbl:int64) n.
     s2n_agree (s2n_fp_map_entry tbl n s) s s'
     ==> s2n_fp_map_entry tbl n s' = s2n_fp_map_entry tbl n s`,
  S2N_AGREE_CASE_TAC
   `read (memory :> bytes32
      (word_add (word_add tbl (word (48 * n)))
                (word (s2n_map_entry__key + s2n_blob__size)))) (s:armstate) =
    word 0`
   [s2n_fp_map_entry] [s2n_fp_map_entry] []);;

let S2N_FP_MAP_ONLY_EQ = prove
 (`!(s:armstate) (s':armstate) n (tbl:int64).
     s2n_agree (s2n_fp_map_only tbl n s) s s'
     ==> s2n_fp_map_only tbl n s' = s2n_fp_map_only tbl n s`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_fp_map_only] THEN GEN_TAC THEN
  S2N_AGREE_BODY_TAC [] [] [S2N_FP_MAP_ENTRY_EQ]);;
