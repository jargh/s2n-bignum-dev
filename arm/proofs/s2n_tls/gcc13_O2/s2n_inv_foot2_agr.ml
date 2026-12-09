(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* HELPERS OF THE AGREEMENT LEMMAS OF THE STORED HELLO AND THE HASHES        *)
(* (s2n_inv_foot2_ch.ml, s2n_inv_foot2_hashes.ml).                           *)
(*                                                                           *)
(* The leaf tactic of s2n_inv_agree.ml turns every read of a definition into *)
(* a read of a region and rewrites the reads at the state s' into reads at   *)
(* the state s with the equations of the agreement. It does not simplify the *)
(* arithmetic of the addresses: S2N_AGR_BODY_TAC is the same tactic with a   *)
(* normalisation (numerals, conditionals on numerals, offsets added to an    *)
(* address that already has an offset) of the assumptions and of the goal,   *)
(* which the representations that read their fields at the offsets of a      *)
(* pointer need (the eight hash states of the handshake hashes).             *)
(*                                                                           *)
(* The fields of a structure at an offset of the connection that is not the  *)
(* base of the region of the read set are derived by S2N_AGR_CSUB_TAC from   *)
(* the agreement on the region, as S2N_SUBREG_TAC does for a pointer.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_eq.ml";;

(* ----------------------------------------------------------------------- *)
(* The leaf tactic with the normalisation of the arithmetic of addresses.  *)
(* ----------------------------------------------------------------------- *)

let S2N_AGR_WORD_ADD_NEST = prove
 (`!(c:int64) a b. word_add (word_add c (word a)) (word b) =
                   word_add c (word (a + b))`,
  REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;

let s2n_agr_norm =
  let l = [ARITH; COND_CLAUSES; NOT_CLAUSES; S2N_AGR_WORD_ADD_NEST;
           WORD_ADD_0] in
  fun () -> l;;

let S2N_AGR_BODY_TAC fpdefs defs lemmas : tactic =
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
  RULE_ASSUM_TAC (REWRITE_RULE (S2N_RD_NORM @ s2n_agr_norm () @
                                [LET_DEF; LET_END_DEF])) THEN
  S2N_DERIVE_TAC lemmas THEN
  REWRITE_TAC (defs @ S2N_RD_NORM @ s2n_agr_norm () @
               [LET_DEF; LET_END_DEF]) THEN
  ASM_REWRITE_TAC[] THEN S2N_SUBREG_TAC THEN ASM_REWRITE_TAC[];;

let S2N_AGR_LEAF_TAC fpdefs defs lemmas =
  REPEAT GEN_TAC THEN S2N_AGR_BODY_TAC fpdefs defs lemmas;;

(* the agreement atoms among the assumptions expanded into one equation    *)
(* per region of the read set (the first steps of the body tactic)         *)

let S2N_AGR_EXPAND_TAC fpdefs : tactic =
  let expand = fpdefs @ [S2N_AGREE_NIL; S2N_AGREE_CONS; S2N_AGREE_APPEND;
                         MAP; LET_DEF; LET_END_DEF] in
  fun (asl,w) ->
    let facts = filter (fun th -> not(is_agree_atom th) &&
                                 (is_eq(concl th) || is_neg(concl th)))
                       (map snd asl) in
    let atoms = filter is_agree_atom (map snd asl) in
    let exps = List.concat (map (fun th ->
        let th' = REWRITE_RULE (expand @ facts) th in
        if concl th' = `T` then [] else CONJUNCTS th') atoms) in
    MAP_EVERY ASSUME_TAC exps (asl,w);;

(* an assumption whose head is the constant of the given name *)

let s2n_agr_is_head name th =
  try fst(dest_const(fst(strip_comb(concl th)))) = name
  with Failure _ -> false;;

(* ----------------------------------------------------------------------- *)
(* Regions inside a region on which the states agree.                      *)
(* ----------------------------------------------------------------------- *)

(* a region contained in a region of the agreement (a pointer and a size   *)
(* inside a block, for instance)                                           *)

let S2N_AGR_CONTAINED = prove
 (`!(p:int64) k (md:int64) n (s:armstate) (s':armstate).
     read (memory :> bytes(md,n)) s' = read (memory :> bytes(md,n)) s /\
     contained (p,k) (md,n)
     ==> read (memory :> bytes(p,k)) s' = read (memory :> bytes(p,k)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8; CONTAINED] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* a field of a structure at an offset b of a base pointer: the region at  *)
(* the offset k of the same base inside it                                 *)

let S2N_AGR_CONN_SUB = prove
 (`!(conn:int64) b nn k m (s:armstate) (s':armstate).
     read (memory :> bytes(word_add conn (word b),nn)) s' =
     read (memory :> bytes(word_add conn (word b),nn)) s /\
     b <= k /\ k + m <= b + nn
     ==> read (memory :> bytes(word_add conn (word k),m)) s' =
         read (memory :> bytes(word_add conn (word k),m)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `word_add conn (word b):int64`;
                `k - b`; `nn:num`; `m:num`] S2N_AGREE_SUBREG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_AGR_WORD_ADD_NEST] THEN
  SUBGOAL_THEN `b + (k - b) = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

(* for each read  read (memory :> bytes (word_add c (word K),m)) s'  of    *)
(* the goal and each agreement equation on (word_add c (word B),N) among   *)
(* the assumptions with B <= K and K + m <= B + N: the equation for the    *)
(* inner region (the numerals must be normalised)                          *)

let S2N_AGR_CSUB_TAC : tactic =
  fun (asl,w) ->
    let num_of t = Num.int_of_num(dest_numeral t) in
    let eqs = mapfilter (fun (_,th) ->
      let (l,r) = dest_eq(concl th) in
      let (a,n,s') = s2n_dest_read_bytes l in
      let (a2,n2,s) = s2n_dest_read_bytes r in
      if a = a2 && n = n2 then
        (let (b,wb) = dest_binop `word_add:int64->int64->int64` a in
         let bb = rand wb in
         (th,b,num_of bb,num_of n,bb,n,s,s'))
      else failwith "eq") asl in
    if eqs = [] then ALL_TAC (asl,w) else
    let targets = setify (find_terms (fun t ->
      can s2n_dest_read_bytes t) w) in
    let mk tm =
      let (a',m,st) = s2n_dest_read_bytes tm in
      let (b,wk) = dest_binop `word_add:int64->int64->int64` a' in
      let k = rand wk in
      let ki = num_of k and mi = num_of m in
      let (th,_,_,_,bb,n,s,s') =
        find (fun (_,b2,bi,ni,_,_,_,s2') ->
                b2 = b && s2' = st && bi <= ki && ki + mi <= bi + ni
                && not(bi = ki && ni = mi)) eqs in
      let le1 = ARITH_RULE (mk_binop `(<=):num->num->bool` bb k) in
      let le2 = ARITH_RULE (mk_binop `(<=):num->num->bool`
                  (mk_binop `(+):num->num->num` k m)
                  (mk_binop `(+):num->num->num` bb n)) in
      MP (SPECL [b; bb; n; k; m; s; s'] S2N_AGR_CONN_SUB)
         (CONJ th (CONJ le1 le2)) in
    let new_eqs = mapfilter mk targets in
    MAP_EVERY ASSUME_TAC new_eqs (asl,w);;
