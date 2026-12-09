(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TRANSPORT OF FACTS ABOUT THE CONFIGURATION AND THE POLICY from the    *)
(* entry state to the exit state of the chain of s2n_establish_session       *)
(* (message type 1): the proofs of s2n_hsl_ch_transport_spec.ml.             *)
(*                                                                           *)
(* The argument of each block: a read at the exit state of a region that is  *)
(* inside a region of the foreign list of the entry state (or in the first   *)
(* page, or in a piece of the connection that the chain leaves alone) has    *)
(* the value that it has at the entry (S2N_HCK_FOREIGN_KEPT and              *)
(* S2N_HCK_FACTS_SAME of the lemmas of the kept parts, S2N_HCP_AGREE). The   *)
(* work is to find the region of each read: the lemmas of the policy chain   *)
(* (the S2N_HCT_POL_ lemmas and the list membership lemmas) show that the    *)
(* policy, the cipher preferences, the arrays of suites, schemes and curves, *)
(* the suites, the schemes and the curves are members of s2n_pol_regions, a  *)
(* part of s2n_fp_foreign, and the lemmas of the certificates (the           *)
(* S2N_HCT_FP_CERT lemmas and S2N_HCT_DC_FOREIGN) show that the structs      *)
(* behind the default certificates are members of s2n_fp_certs, another part *)
(* of it. The blocks then give each conjunct to the tactics S2N_HCT_FR (a    *)
(* read in a foreign region), S2N_HCT_SR (a read in the first page, the      *)
(* image or its data) and S2N_HCT_CR (a read in the connection).             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_transport_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_agree.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* Small lemmas about regions.                                               *)
(* ------------------------------------------------------------------------- *)

(* the bytes of a region inside a region on which the states agree           *)

let S2N_HCT_SUBREGION = prove
 (`!(r:int64#num) (X:int64#num) (s0:armstate) (s1:armstate).
     contained r X /\
     read (memory :> bytes X) s1 = read (memory :> bytes X) s0
     ==> read (memory :> bytes r) s1 = read (memory :> bytes r) s0`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `b:int64`; `m:num`;
                       `s0:armstate`; `s1:armstate`] THEN
  REWRITE_TAC[CONTAINED; READ_MEMORY_BYTES_EQ_BYTES8] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "word_add"))
        (concl th) && is_forall(concl th) &&
    can (find_term (fun t -> is_var t && fst(dest_var t) = "j"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCT_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_HCT_ALL_NONOV = prove
 (`!(X:int64#num) (r:int64#num) (WL:(int64#num)list).
     contained r X /\ ALL (nonoverlapping X) WL
     ==> ALL (\w. nonoverlapping w r) WL`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_HCT_NOV_SYM; CONTAINED_NONOVERLAPPING]);;

let S2N_HCT_EX_ALL = prove
 (`!(L:(int64#num)list) (r:int64#num) (WL:(int64#num)list).
     EX (contained r) L /\ ALL (\x. ALL (nonoverlapping x) WL) L
     ==> ALL (\w. nonoverlapping w r) WL`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_HCT_ALL_NONOV THEN EXISTS_TAC `h:int64#num` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* a region at an offset of a block, and a prefix of a block *)

let S2N_HCT_CONTAINED_OFF = prove
 (`!(b:int64) k m n. k + m <= n ==> contained (word_add b (word k),m) (b,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `k + i:num` THEN
  CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]]);;

let S2N_HCT_CONTAINED_LE = prove
 (`!(b:int64) m n. m <= n ==> contained (b,m) (b,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `0`; `m:num`; `n:num`] S2N_HCT_CONTAINED_OFF) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

(* the conjuncts of a theorem, and the tactic that assumes them all *)

let s2n_hct_conjs th =
  let rec go th =
    if is_conj (concl th) then go (CONJUNCT1 th) @ go (CONJUNCT2 th)
    else [th] in
  go th;;

let S2N_HCT_CONJS_TAC : tactic =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o s2n_hct_conjs);;

(* ------------------------------------------------------------------------- *)
(* The generic lemmas.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_READ_KEPT = prove(S2N_HCT_READ_KEPT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_ENTRY; S2N_HCK_EXIT] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCT_SUBREGION THEN EXISTS_TAC `r:int64#num` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCK_FACTS_SAME THEN
  MAP_EVERY EXISTS_TAC
   [`conn:int64`;
    `S2N_HCH_BLOCKS_OF (live:H->(int64#num)list) (conn:int64)
       (read (memory :> bytes64
        (word_add conn (word s2n_connection__config))) s0)
       (read (memory :> bytes64
        (word_add conn
          (word s2n_connection__client_hello__raw_message__data))) s0)
       (h:H)`;
    `read (memory :> bytes64
        (word_add conn (word s2n_connection__secure))) s0`;
    `WL:(int64#num)list`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCK_FOREIGN_KEPT THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `pc:num`; `cfg:tls_cfg`;
    `ms:(byte list)list`; `s0:armstate`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCT_STATIC_KEPT = prove(S2N_HCT_STATIC_KEPT_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HCK_ENTRY; S2N_HCK_EXIT; S2N_HCK_FACTS] THEN
  S2N_HCT_CONJS_TAC THEN MATCH_MP_TAC S2N_AGREE_REGION THEN
  EXISTS_TAC `WL:(int64#num)list` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_forall (concl th) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) = "bytes8"))
         (concl th) then ACCEPT_TAC th else failwith "x");
    MATCH_MP_TAC S2N_HCT_EX_ALL THEN
    EXISTS_TAC `[word 0,4096; word pc,libs2n_size;
                 word(pc + libs2n_data),libs2n_data_size]:(int64#num)list` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCT_CONN_KEPT = prove(S2N_HCT_CONN_KEPT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCP_AGREE; S2N_HCP_GAPEX] THEN
  SPEC_TAC(`S2N_HCP_GAPS`,`L:(num#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; EX] THEN
  MP_TAC(ISPEC `h:num#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  MP_TAC(SPECL [`s0:armstate`; `s1:armstate`; `word_add conn (word a):int64`;
                `k - a`; `b:num`; `l:num`] S2N_AGREE_SUBREG) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_add conn (word a)) (word (k - a)):int64 =
                word_add conn (word k)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same lemmas for the reads of a word of 8, 16, 32 or 64 bits, with the *)
(* entry and exit facts as the only hypotheses (they are found among the     *)
(* assumptions of the goal by the tactics below).                            *)
(* ------------------------------------------------------------------------- *)

let s2n_hct_rd_thm bits =
  if bits = 8 then S2N_RD8 else if bits = 16 then S2N_RD16
  else if bits = 32 then S2N_RD32 else S2N_RD64;;

let s2n_hct_ty bits =
  if bits = 8 then "byte" else Printf.sprintf "int%d" bits;;

let s2n_hct_ctx =
 "S2N_HCK_ENTRY regions align (heap_repr:H->armstate->bool) live alloc free \
  pc cfg (conn:int64) (h:H) ms (s0:armstate) WL /\\ \
  S2N_HCK_EXIT conn live h WL s0 s1";;

let s2n_hct_foreign_kept_stmt bits =
  parse_term (Printf.sprintf
   "!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg \
     (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) \
     (WL:(int64#num)list). \
     %s ==> !(r:int64#num) (a:int64) (v:%s). \
       MEM r (s2n_fp_foreign cfg conn ms s0) /\\ contained (a,%d) r /\\ \
       read (memory :> bytes%d a) s0 = v \
       ==> read (memory :> bytes%d a) s1 = v"
   s2n_hct_ctx (s2n_hct_ty bits) (bits / 8) bits bits);;

let s2n_hct_foreign_kept_proof bits =
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[s2n_hct_rd_thm bits] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_HCT_READ_KEPT THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `pc:num`; `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
    `WL:(int64#num)list`; `r:int64#num`] THEN
  ASM_REWRITE_TAC[];;

let S2N_HCT_FK8 =
  prove(s2n_hct_foreign_kept_stmt 8, s2n_hct_foreign_kept_proof 8);;
let S2N_HCT_FK16 =
  prove(s2n_hct_foreign_kept_stmt 16, s2n_hct_foreign_kept_proof 16);;
let S2N_HCT_FK32 =
  prove(s2n_hct_foreign_kept_stmt 32, s2n_hct_foreign_kept_proof 32);;
let S2N_HCT_FK64 =
  prove(s2n_hct_foreign_kept_stmt 64, s2n_hct_foreign_kept_proof 64);;

let s2n_hct_static_kept_stmt bits =
  parse_term (Printf.sprintf
   "!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg \
     (conn:int64) (h:H) ms (s0:armstate) (s1:armstate) \
     (WL:(int64#num)list). \
     %s ==> !(a:int64) (v:%s). \
       EX (contained (a,%d)) [word 0,4096; word pc,libs2n_size; \
                              word(pc + libs2n_data),libs2n_data_size] /\\ \
       read (memory :> bytes%d a) s0 = v \
       ==> read (memory :> bytes%d a) s1 = v"
   s2n_hct_ctx (s2n_hct_ty bits) (bits / 8) bits bits);;

let s2n_hct_static_kept_proof bits =
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[s2n_hct_rd_thm bits] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_HCT_STATIC_KEPT THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `pc:num`; `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
    `WL:(int64#num)list`] THEN
  ASM_REWRITE_TAC[];;

let S2N_HCT_SK8 =
  prove(s2n_hct_static_kept_stmt 8, s2n_hct_static_kept_proof 8);;
let S2N_HCT_SK16 =
  prove(s2n_hct_static_kept_stmt 16, s2n_hct_static_kept_proof 16);;
let S2N_HCT_SK32 =
  prove(s2n_hct_static_kept_stmt 32, s2n_hct_static_kept_proof 32);;
let S2N_HCT_SK64 =
  prove(s2n_hct_static_kept_stmt 64, s2n_hct_static_kept_proof 64);;

let s2n_hct_conn_kept_stmt bits =
  parse_term (Printf.sprintf
   "!(conn:int64) (s0:armstate) (s1:armstate). \
     S2N_HCP_AGREE conn s0 s1 \
     ==> !k (v:%s). \
       S2N_HCP_GAPEX k %d /\\ \
       read (memory :> bytes%d (word_add conn (word k))) s0 = v \
       ==> read (memory :> bytes%d (word_add conn (word k))) s1 = v"
   (s2n_hct_ty bits) (bits / 8) bits bits);;

let s2n_hct_conn_kept_proof bits =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[s2n_hct_rd_thm bits] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_HCT_CONN_KEPT THEN ASM_REWRITE_TAC[];;

let S2N_HCT_CK8 =
  prove(s2n_hct_conn_kept_stmt 8, s2n_hct_conn_kept_proof 8);;
let S2N_HCT_CK16 =
  prove(s2n_hct_conn_kept_stmt 16, s2n_hct_conn_kept_proof 16);;
let S2N_HCT_CK32 =
  prove(s2n_hct_conn_kept_stmt 32, s2n_hct_conn_kept_proof 32);;
let S2N_HCT_CK64 =
  prove(s2n_hct_conn_kept_stmt 64, s2n_hct_conn_kept_proof 64);;

(* the bytes of a region (the suites are read as 104 bytes) *)

let S2N_HCT_KEPT_BYTES_STMT =
 `!regions align (heap_repr:H->armstate->bool) live alloc free pc cfg
    (conn:int64) (h:H) ms (s0:armstate) (s1:armstate)
    (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms
      s0 WL /\
    S2N_HCK_EXIT conn live h WL s0 s1
    ==> !(r:int64#num) (a:int64) (n:num) (v:num).
          MEM r (s2n_fp_foreign cfg conn ms s0) /\ contained (a,n) r /\
          read (memory :> bytes(a,n)) s0 = v
          ==> read (memory :> bytes(a,n)) s1 = v`;;

let S2N_HCT_KEPT_BYTES = prove(S2N_HCT_KEPT_BYTES_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC S2N_HCT_READ_KEPT THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `pc:num`; `cfg:tls_cfg`; `conn:int64`; `h:H`; `ms:(byte list)list`;
    `WL:(int64#num)list`; `r:int64#num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the blocks. The entry and exit facts are found among the   *)
(* assumptions. S2N_HCT_FR bits r: the goal is the read of a word of `bits'  *)
(* bits at the exit state, and r is a foreign region that contains it: the   *)
(* assumptions have the membership of r and the read at the entry state.     *)
(* ------------------------------------------------------------------------- *)

let s2n_hct_ctx_of (asl:(string*thm)list) : thm =
  let find_h h =
    snd (find (fun (_,th) ->
      try fst(dest_const(fst(strip_comb(concl th)))) = h with Failure _ ->
        false) asl) in
  CONJ (find_h "S2N_HCK_ENTRY") (find_h "S2N_HCK_EXIT");;

let s2n_hct_pick bits (l:thm list) =
  el (if bits = 8 then 0 else if bits = 16 then 1 else if bits = 32 then 2
      else 3) l;;

let s2n_hct_fk = [S2N_HCT_FK8; S2N_HCT_FK16; S2N_HCT_FK32; S2N_HCT_FK64];;
let s2n_hct_sk = [S2N_HCT_SK8; S2N_HCT_SK16; S2N_HCT_SK32; S2N_HCT_SK64];;
let s2n_hct_ck = [S2N_HCT_CK8; S2N_HCT_CK16; S2N_HCT_CK32; S2N_HCT_CK64];;

(* the containment goals of the reads *)

let S2N_HCT_CONTAINED_TAC : tactic =
  FIRST
   [MATCH_MP_TAC S2N_HCT_CONTAINED_OFF THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_HCT_CONTAINED_LE THEN ASM_ARITH_TAC];;

let S2N_HCT_FR bits (r:term) : tactic =
  fun (asl,w) ->
    let k = MATCH_MP (s2n_hct_pick bits s2n_hct_fk) (s2n_hct_ctx_of asl) in
    (MATCH_MP_TAC k THEN EXISTS_TAC r THEN REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HCT_CONTAINED_TAC]) (asl,w);;

let S2N_HCT_FRB (r:term) : tactic =
  fun (asl,w) ->
    let k = MATCH_MP S2N_HCT_KEPT_BYTES (s2n_hct_ctx_of asl) in
    (MATCH_MP_TAC k THEN EXISTS_TAC r THEN REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HCT_CONTAINED_TAC]) (asl,w);;

(* the same for a region of the first page, the image or its data *)

let S2N_HCT_SR bits : tactic =
  fun (asl,w) ->
    let k = MATCH_MP (s2n_hct_pick bits s2n_hct_sk) (s2n_hct_ctx_of asl) in
    (MATCH_MP_TAC k THEN CONJ_TAC THENL
      [REWRITE_TAC[EX] THEN
       FIRST [DISJ1_TAC THEN MATCH_MP_TAC S2N_HCT_CONTAINED_LE THEN
              ASM_ARITH_TAC;
              DISJ1_TAC THEN MATCH_MP_TAC S2N_HCT_CONTAINED_OFF THEN
              ASM_ARITH_TAC];
       FIRST_ASSUM ACCEPT_TAC]) (asl,w);;

(* a read in the connection, in a piece that the chain leaves alone *)

let S2N_HCT_CR bits : tactic =
  fun (asl,w) ->
    let agree = snd(find (fun (_,th) -> try
         fst(dest_const(fst(strip_comb(concl th)))) = "S2N_HCP_AGREE"
         with Failure _ -> false) asl) in
    let k = MATCH_MP (s2n_hct_pick bits s2n_hct_ck) agree in
    (MATCH_MP_TAC k THEN CONJ_TAC THENL
      [REWRITE_TAC[S2N_HCP_GAPEX; S2N_HCP_GAPS; EX] THEN
       CONV_TAC(DEPTH_CONV GEN_BETA_CONV THENC NUM_REDUCE_CONV);
       FIRST_ASSUM ACCEPT_TAC]) (asl,w);;

(* the discharge of the antecedent of a lemma instance by the assumptions *)

let S2N_HCT_ANTS_TAC : tactic =
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];;

let s2n_hct_has_const (c:string) (tm:term) =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) tm;;

(* the instance at i of an assumption !i. G i ==> P i (selected by a test    *)
(* on its statement): the conjuncts of P i are assumed; and the instance as  *)
(* an implication, which the goal gets as the antecedent                     *)

let s2n_hct_use (p:term->bool) (i:term) : tactic =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && p (concl th)
    then MP_TAC(SPEC i th) THEN ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           DISCH_THEN(MAP_EVERY ASSUME_TAC o s2n_hct_conjs)]
    else failwith "s2n_hct_use");;

let s2n_hct_inst (p:term->bool) (i:term) : tactic =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && p (concl th)
    then MP_TAC(SPEC i th) else failwith "s2n_hct_inst");;

(* the goal is a conjunct of an instance of an assumption (a membership in   *)
(* the foreign list); the other assumptions rewrite its reads                *)

let S2N_HCT_FROM_INST (p:term->bool) (i:term) : tactic =
  s2n_hct_inst p i THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];;

(* drop the assumption  pol = (if ...) *)

let s2n_hct_drop_pol : tactic =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_var(lhs c) && fst(dest_var(lhs c)) = "pol" &&
       is_cond(rhs c) then ALL_TAC else failwith "s2n_hct_drop_pol");;

(* ------------------------------------------------------------------------- *)
(* The policy chain: membership of its regions in s2n_pol_regions, and so in *)
(* the foreign list.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_ARR_MEM = prove
 (`!n (arr:int64) (s:armstate) i.
     i < n
     ==> MEM (read (memory :> bytes64 (word_add arr (word (8 * i)))) s)
             (s2n_pol_arr arr n s)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[LT];
    REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pol_arr; MEM] THEN
    STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THENL
     [REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0];
      REWRITE_TAC[LT_SUC] THEN DISCH_TAC THEN DISJ2_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`word_add arr (word 8):int64`;
                                    `s:armstate`; `n':num`]) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                  ARITH_RULE `8 + 8 * j = 8 * SUC j`]]]);;

let S2N_HCT_ITLIST_MEM = prove
 (`!(f:A->(int64#num)list) (l:A list) x r.
     MEM x l /\ MEM r (f x)
     ==> MEM r (ITLIST (\x acc. APPEND (f x) acc) l ([]:(int64#num)list))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; ITLIST; MEM_APPEND] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]]);;

let S2N_HCT_POL_IN_FOREIGN = prove
 (`!cfg (conn:int64) ms (s:armstate) (r:int64#num).
     MEM r (s2n_pol_regions conn s)
     ==> MEM r (s2n_fp_foreign cfg conn ms s)`,
  REWRITE_TAC[s2n_fp_foreign; MEM_APPEND] THEN MESON_TAC[]);;

let S2N_HCT_CFG_IN_FOREIGN = prove
 (`!cfg (conn:int64) ms (s:armstate).
     MEM (read (memory :> bytes64
                 (word_add conn (word s2n_connection__config))) s,
          s2n_config_size) (s2n_fp_foreign cfg conn ms s)`,
  REWRITE_TAC[s2n_fp_foreign; s2n_fp_config; MEM_APPEND; MEM]);;

let S2N_HCT_POL_ROOT = prove
 (`!(conn:int64) (s:armstate).
     MEM (s2n_policy_of conn s,s2n_security_policy_size)
         (s2n_pol_regions conn s)`,
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM]);;

let S2N_HCT_POL_CP = prove
 (`!(conn:int64) (s:armstate).
     MEM (s2n_pol_cp conn s,s2n_cipher_preferences_size)
         (s2n_pol_regions conn s)`,
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM]);;

let S2N_HCT_POL_SUITES = prove
 (`!(conn:int64) (s:armstate).
     MEM (read (memory :> bytes64
          (word_add (s2n_pol_cp conn s) (word s2n_cipher_preferences__suites)))
          s,
          8 * val(read (memory :> bytes16 (s2n_pol_cp conn s)) s))
         (s2n_pol_regions conn s)`,
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM]);;

let S2N_HCT_POLICY_OF = prove
 (`!(conn:int64) (s:armstate) (config:int64) (override:int64)
    (cpolicy:int64) (pol:int64).
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     read (memory :> bytes64 (word_add conn (word 16))) s = override /\
     read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
     pol = (if override = word 0 then cpolicy else override)
     ==> s2n_policy_of conn s = pol`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCT_POL_SUITE_MEM = prove
 (`!(conn:int64) (s:armstate) (cs:int64).
     MEM cs (s2n_pol_suite_list conn s)
     ==> MEM (cs,s2n_cipher_suite_size) (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  MP_TAC(ISPECL [`\cs. s2n_pol_suite_regions cs (s:armstate)`;
                 `s2n_pol_suite_list conn (s:armstate)`; `cs:int64`;
                 `(cs:int64,s2n_cipher_suite_size)`] S2N_HCT_ITLIST_MEM) THEN
  ASM_REWRITE_TAC[s2n_pol_suite_regions; LET_DEF; LET_END_DEF; MEM]);;

let S2N_HCT_SUITE_LIST_MEM = prove
 (`!(conn:int64) (s:armstate) i.
     i < val(read (memory :> bytes16 (s2n_pol_cp conn s)) s)
     ==> MEM (read (memory :> bytes64
                (word_add (read (memory :> bytes64
                   (word_add (s2n_pol_cp conn s)
                             (word s2n_cipher_preferences__suites))) s)
                          (word (8 * i)))) s)
             (s2n_pol_suite_list conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_suite_list; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC S2N_HCT_ARR_MEM THEN ASM_REWRITE_TAC[]);;

(* the ECC preferences and the curves *)

let S2N_HCT_POL_EP = prove
 (`!(conn:int64) (s:armstate).
     ~(s2n_pol_ep conn s = word 0)
     ==> MEM (s2n_pol_ep conn s,16) (s2n_pol_regions conn s) /\
         MEM (read (memory :> bytes64
               (word_add (s2n_pol_ep conn s)
                         (word s2n_ecc_preferences__ecc_curves))) s,
              8 * val(read (memory :> bytes8 (s2n_pol_ep conn s)) s))
             (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  ASM_REWRITE_TAC[MEM]);;

let S2N_HCT_CURVE_LIST_MEM = prove
 (`!(conn:int64) (s:armstate) i.
     ~(s2n_pol_ep conn s = word 0) /\
     i < val(read (memory :> bytes8 (s2n_pol_ep conn s)) s)
     ==> MEM (read (memory :> bytes64
                (word_add (read (memory :> bytes64
                   (word_add (s2n_pol_ep conn s)
                             (word s2n_ecc_preferences__ecc_curves))) s)
                          (word (8 * i)))) s)
             (s2n_pol_curve_list conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_pol_curve_list; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCT_ARR_MEM THEN ASM_REWRITE_TAC[]);;

let S2N_HCT_POL_CURVE_MEM = prove
 (`!(conn:int64) (s:armstate) (cu:int64).
     MEM cu (s2n_pol_curve_list conn s) /\ ~(cu = word 0)
     ==> MEM (cu,8) (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ1_TAC THEN REWRITE_TAC[MEM_MAP; s2n_fp_blk] THEN
  EXISTS_TAC `cu:int64` THEN ASM_REWRITE_TAC[]);;

(* the signature preferences and the schemes *)

let S2N_HCT_POL_SP = prove
 (`!(conn:int64) (s:armstate).
     ~(s2n_pol_sp conn s = word 0)
     ==> MEM (s2n_pol_sp conn s,16) (s2n_pol_regions conn s) /\
         MEM (read (memory :> bytes64
               (word_add (s2n_pol_sp conn s)
                         (word s2n_signature_preferences__signature_schemes)))
              s,
              8 * val(read (memory :> bytes8 (s2n_pol_sp conn s)) s))
             (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  ASM_REWRITE_TAC[MEM]);;

let S2N_HCT_SCHEME_LIST_MEM = prove
 (`!(conn:int64) (s:armstate) i.
     ~(s2n_pol_sp conn s = word 0) /\
     i < val(read (memory :> bytes8 (s2n_pol_sp conn s)) s)
     ==> MEM (read (memory :> bytes64
                (word_add (read (memory :> bytes64
                   (word_add (s2n_pol_sp conn s)
                      (word s2n_signature_preferences__signature_schemes))) s)
                          (word (8 * i)))) s)
             (s2n_pol_scheme_list conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_pol_scheme_list; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCT_ARR_MEM THEN ASM_REWRITE_TAC[]);;

let S2N_HCT_POL_SCHEME_MEM = prove
 (`!(conn:int64) (s:armstate) (sc:int64).
     MEM sc (s2n_pol_scheme_list conn s) /\ ~(sc = word 0)
     ==> MEM (sc,s2n_signature_scheme_size) (s2n_pol_regions conn s) /\
         MEM (s2n_fp_blko (read (memory :> bytes64
                (word_add sc (word s2n_signature_scheme__signature_curve))) s)
                4 4)
             (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MP_TAC(ISPECL [`\sc. s2n_pol_scheme_regions sc (s:armstate)`;
                 `s2n_pol_scheme_list conn (s:armstate)`; `sc:int64`]
                S2N_HCT_ITLIST_MEM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[s2n_pol_scheme_regions; MEM]);;

(* ------------------------------------------------------------------------- *)
(* T1: the footprint of the policy chain, as memberships in the foreign list.*)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_SUITE_FOREIGN = prove(S2N_HCT_SUITE_FOREIGN_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_policy_of conn (s:armstate) = pol` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCT_POLICY_OF THEN
    MAP_EVERY EXISTS_TAC [`config:int64`; `override:int64`;
                          `cpolicy:int64`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  s2n_hct_drop_pol THEN
  SUBGOAL_THEN `s2n_pol_cp conn (s:armstate) = cp` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_cp] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`] S2N_HCT_CFG_IN_FOREIGN) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(pol:int64,72)`] S2N_HCT_POL_IN_FOREIGN) THEN
    MP_TAC(ISPECL [`conn:int64`; `s:armstate`] S2N_HCT_POL_ROOT) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(cp:int64,24)`] S2N_HCT_POL_IN_FOREIGN) THEN
    MP_TAC(ISPECL [`conn:int64`; `s:armstate`] S2N_HCT_POL_CP) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(suites:int64,8 * val(ncs:int16))`]
                  S2N_HCT_POL_IN_FOREIGN) THEN
    MP_TAC(ISPECL [`conn:int64`; `s:armstate`] S2N_HCT_POL_SUITES) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`;
                   `(read (memory :> bytes64
                       (word_add (suites:int64) (word (8 * i)))) (s:armstate),
                     104)`] S2N_HCT_POL_IN_FOREIGN) THEN
    MATCH_MP_TAC(ISPECL [`conn:int64`; `s:armstate`;
                   `read (memory :> bytes64
                       (word_add (suites:int64) (word (8 * i)))) (s:armstate)`]
                  S2N_HCT_POL_SUITE_MEM) THEN
    MP_TAC(ISPECL [`conn:int64`; `s:armstate`; `i:num`]
                  S2N_HCT_SUITE_LIST_MEM) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCT_GROUP_FOREIGN = prove(S2N_HCT_GROUP_FOREIGN_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_policy_of conn (s:armstate) = pol` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCT_POLICY_OF THEN
    MAP_EVERY EXISTS_TAC [`config:int64`; `override:int64`;
                          `cpolicy:int64`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  s2n_hct_drop_pol THEN
  SUBGOAL_THEN `s2n_pol_ep conn (s:armstate) = eccp` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_ep] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`conn:int64`; `s:armstate`] S2N_HCT_POL_EP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`] S2N_HCT_CFG_IN_FOREIGN) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(pol:int64,72)`] S2N_HCT_POL_IN_FOREIGN) THEN
    MP_TAC(ISPECL [`conn:int64`; `s:armstate`] S2N_HCT_POL_ROOT) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(eccp:int64,16)`]
                  S2N_HCT_POL_IN_FOREIGN) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(ecurves:int64,8 * val(ecnt:byte))`]
                  S2N_HCT_POL_IN_FOREIGN) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`;
                   `(read (memory :> bytes64
                      (word_add (ecurves:int64) (word (8 * i))))
                      (s:armstate),8)`] S2N_HCT_POL_IN_FOREIGN) THEN
    MATCH_MP_TAC(ISPECL [`conn:int64`; `s:armstate`;
                   `read (memory :> bytes64
                       (word_add (ecurves:int64) (word (8 * i))))
                       (s:armstate)`]
                  S2N_HCT_POL_CURVE_MEM) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`conn:int64`; `s:armstate`; `i:num`]
                  S2N_HCT_CURVE_LIST_MEM) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCT_SCHEME_FOREIGN = prove(S2N_HCT_SCHEME_FOREIGN_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_policy_of conn (s:armstate) = pol` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCT_POLICY_OF THEN
    MAP_EVERY EXISTS_TAC [`config:int64`; `override:int64`;
                          `cpolicy:int64`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  s2n_hct_drop_pol THEN
  SUBGOAL_THEN `s2n_pol_sp conn (s:armstate) = a_prefs` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_sp] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word a_count:byte) = a_count` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`conn:int64`; `s:armstate`] S2N_HCT_POL_SP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`] S2N_HCT_CFG_IN_FOREIGN) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(pol:int64,72)`] S2N_HCT_POL_IN_FOREIGN) THEN
    MP_TAC(ISPECL [`conn:int64`; `s:armstate`] S2N_HCT_POL_ROOT) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(a_prefs:int64,16)`]
                  S2N_HCT_POL_IN_FOREIGN) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s:armstate`; `(a_sarr:int64,8 * a_count)`]
                  S2N_HCT_POL_IN_FOREIGN) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `MEM (read (memory :> bytes64
                   (word_add (a_sarr:int64) (word (8 * i)))) (s:armstate))
                  (s2n_pol_scheme_list conn s)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `s:armstate`; `i:num`]
                    S2N_HCT_SCHEME_LIST_MEM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(read (memory :> bytes64
                   (word_add (a_sarr:int64) (word (8 * i)))) (s:armstate) =
                    word 0)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ALL")) (concl th) &&
          can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_pol_scheme_list")) (concl th) &&
          not(is_forall(concl th)) && not(is_conj(concl th)))) THEN
      DISCH_THEN(MP_TAC o SPEC `read (memory :> bytes64
                   (word_add (a_sarr:int64) (word (8 * i))))
                   (s:armstate)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`conn:int64`; `s:armstate`;
                   `read (memory :> bytes64
                     (word_add (a_sarr:int64) (word (8 * i)))) (s:armstate)`]
                  S2N_HCT_POL_SCHEME_MEM) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`;
                           `ms:(byte list)list`; `s:armstate`;
                   `(read (memory :> bytes64
                     (word_add (a_sarr:int64) (word (8 * i)))) (s:armstate),
                     56)`] S2N_HCT_POL_IN_FOREIGN) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `MEM (word_add (read (memory :> bytes64
                      (word_add (read (memory :> bytes64
                        (word_add (a_sarr:int64) (word (8 * i)))) (s:armstate))
                        (word 32))) s) (word 4),4) (s2n_pol_regions conn s)`
        ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "s2n_fp_blko"))
              (concl th))) THEN
        REWRITE_TAC[s2n_fp_blko] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`;
                           `ms:(byte list)list`; `s:armstate`;
                   `(word_add (read (memory :> bytes64
                      (word_add (read (memory :> bytes64
                        (word_add (a_sarr:int64) (word (8 * i)))) (s:armstate))
                        (word 32))) s) (word 4),4)`]
                  S2N_HCT_POL_IN_FOREIGN) THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* T2: the default certificates of the configuration: the structs of the     *)
(* chain-and-key, the chain and the leaf are in s2n_fp_certs, a part of      *)
(* s2n_fp_cfg_rel, if the certificates of the model are as many as the       *)
(* default certificates.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_FP_CERT_MEM = prove
 (`!(chk:int64) (cert:tls_cert) (s:armstate).
     MEM (chk,s2n_cert_chain_and_key_size) (s2n_fp_cert chk cert s) /\
     MEM (word_add (read (memory :> bytes64
            (word_add chk (word s2n_cert_chain_and_key__cert_chain))) s)
           (word s2n_cert_chain__head),8) (s2n_fp_cert chk cert s) /\
     MEM (word_add (read (memory :> bytes64
            (word_add (read (memory :> bytes64
              (word_add chk (word s2n_cert_chain_and_key__cert_chain))) s)
              (word s2n_cert_chain__head))) s)
           (word s2n_cert__pkey_type),4) (s2n_fp_cert chk cert s) /\
     MEM (word_add (read (memory :> bytes64
            (word_add (read (memory :> bytes64
              (word_add chk (word s2n_cert_chain_and_key__cert_chain))) s)
              (word s2n_cert_chain__head))) s)
           (word s2n_cert__info__public_key_nid),4) (s2n_fp_cert chk cert s)`,
  REWRITE_TAC[s2n_fp_cert; LET_DEF; LET_END_DEF; MEM_APPEND; MEM]);;

let S2N_HCT_FP_CERTS_ALL = prove
 (`!(ds:(num#int64)list) (cs:tls_cert list) (s:armstate).
     LENGTH ds = LENGTH cs
     ==> ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size)
                      (s2n_fp_certs ds cs s) /\
                  MEM (word_add (read (memory :> bytes64
                         (word_add (SND p)
                           (word s2n_cert_chain_and_key__cert_chain))) s)
                        (word s2n_cert_chain__head),8)
                      (s2n_fp_certs ds cs s) /\
                  MEM (word_add (read (memory :> bytes64
                         (word_add (read (memory :> bytes64
                           (word_add (SND p)
                             (word s2n_cert_chain_and_key__cert_chain))) s)
                           (word s2n_cert_chain__head))) s)
                        (word s2n_cert__pkey_type),4)
                      (s2n_fp_certs ds cs s) /\
                  MEM (word_add (read (memory :> bytes64
                         (word_add (read (memory :> bytes64
                           (word_add (SND p)
                             (word s2n_cert_chain_and_key__cert_chain))) s)
                           (word s2n_cert_chain__head))) s)
                        (word s2n_cert__info__public_key_nid),4)
                      (s2n_fp_certs ds cs s)) ds`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
  REWRITE_TAC[LENGTH; ALL; s2n_fp_certs; NOT_SUC; SUC_INJ] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`SND(h:num#int64)`; `h':tls_cert`; `s:armstate`]
                  S2N_HCT_FP_CERT_MEM) THEN
    REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[];
    POP_ASSUM MP_TAC THEN MATCH_MP_TAC MONO_ALL THEN
    GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]]);;

let S2N_HCT_CERTS_IN_FOREIGN = prove
 (`!cfg (conn:int64) ms (s:armstate) (r:int64#num).
     MEM r (s2n_fp_certs (s2n_default_certs (read (memory :> bytes64
        (word_add conn (word s2n_connection__config))) s) s)
        (tls_cfg_certs cfg) s)
     ==> MEM r (s2n_fp_foreign cfg conn ms s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fp_foreign; s2n_fp_cfg_rel; LET_DEF; LET_END_DEF;
              MEM_APPEND] THEN
  MESON_TAC[]);;

let S2N_HCT_DC_MEM = prove
 (`!(config:int64) (s:armstate) t.
     t < 4 /\
     ~(read (memory :> bytes64
          (word_add config (word (s2n_config__default_certs_by_type + 8 * t))))
          s = word 0)
     ==> MEM (t,read (memory :> bytes64
          (word_add config (word (s2n_config__default_certs_by_type + 8 * t))))
          s) (s2n_default_certs config s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_default_certs; MEM_FILTER; MEM_MAP] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    EXISTS_TAC `t:num` THEN REWRITE_TAC[] THEN
    REWRITE_TAC[MEM] THEN ASM_ARITH_TAC]);;

let S2N_HCT_DC_FOREIGN = prove(S2N_HCT_DC_FOREIGN_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64
      (word_add (config:int64) (word (24 + 8 * t)))) (s:armstate) =
      (dc:num->int64) t` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_forall(concl th) then
        ACCEPT_TAC (MP (SPEC `t:num` th) (ASSUME `t < 4`))
      else failwith "x"); ALL_TAC] THEN
  SUBGOAL_THEN `MEM (t:num,(dc:num->int64) t)
      (s2n_default_certs (config:int64) (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`config:int64`; `s:armstate`; `t:num`] S2N_HCT_DC_MEM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s2n_default_certs (config:int64) (s:armstate)`;
                 `tls_cfg_certs cfg`; `s:armstate`] S2N_HCT_FP_CERTS_ALL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(t:num,(dc:num->int64) t)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                       `s:armstate`] S2N_HCT_CERTS_IN_FOREIGN) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* What s2n_cfg_rel and s2n_pol_closed give: the pointers of the policy are  *)
(* not NULL, the default certificates are as many as those of the model, and *)
(* the schemes of the policy are not NULL (they are objects of the tables of *)
(* the data segment of the image).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_CFG_NONNULL = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate) (config:int64) (override:int64)
    (cpolicy:int64) (pol:int64) (cp:int64) (eccp:int64) (sp:int64).
     s2n_cfg_rel pkv ka kl conn cfg s /\
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     read (memory :> bytes64 (word_add conn (word 16))) s = override /\
     read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
     pol = (if override = word 0 then cpolicy else override) /\
     read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
     read (memory :> bytes64 (word_add pol (word 24))) s = sp /\
     read (memory :> bytes64 (word_add pol (word 40))) s = eccp
     ==> ~(config = word 0) /\ ~(pol = word 0) /\ ~(cp = word 0) /\
         ~(sp = word 0) /\ ~(eccp = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && is_cond(rhs(concl th))
                          then SUBST_ALL_TAC th else failwith "x") THEN
  UNDISCH_TAC `s2n_cfg_rel pkv ka kl conn cfg (s:armstate)` THEN
  REWRITE_TAC[s2n_cfg_rel; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCT_CERTS_REL_LENGTH = prove
 (`!pkv ka kl schemes (ds:(num#int64)list) (cs:tls_cert list) (s:armstate).
     s2n_certs_rel pkv ka kl schemes ds cs s ==> LENGTH ds = LENGTH cs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
  GEN_TAC THEN REWRITE_TAC[s2n_certs_rel; LENGTH] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_HCT_CFG_CERTS_LENGTH = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate) (config:int64).
     s2n_cfg_rel pkv ka kl conn cfg s /\
     read (memory :> bytes64 (word_add conn (word 8))) s = config
     ==> LENGTH (s2n_default_certs config s) = LENGTH (tls_cfg_certs cfg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_cfg_rel pkv ka kl conn cfg (s:armstate)` THEN
  REWRITE_TAC[s2n_cfg_rel; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_HCT_CERTS_REL_LENGTH th)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCT_TABLE_RANGE = prove
 (`ALL (\t. 0 < FST t /\ FST t < libs2n_data + libs2n_data_size)
       s2n_static_schemes_gcc13_O2 /\
   ALL (\t. 0 < FST t /\ FST t < libs2n_data + libs2n_data_size)
       s2n_static_curves_gcc13_O2 /\
   ALL (\t. 0 < FST t /\ FST t < libs2n_data + libs2n_data_size)
       s2n_static_suites_gcc13_O2`,
  REWRITE_TAC[s2n_static_schemes_gcc13_O2; s2n_static_curves_gcc13_O2;
              s2n_static_suites_gcc13_O2; ALL; FST] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCT_NONNULL_OF_TABLE = prove
 (`!(tbl:(num#B)list) pc (sc:int64).
     EX (\t. sc = word (pc + FST t)) tbl /\
     ALL (\t. 0 < FST t /\ pc + FST t < 2 EXP 64) tbl
     ==> ~(sc = word 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[]]);;

let S2N_HCT_CLOSED_SCHEMES = prove
 (`!pc (conn:int64) (s:armstate).
     s2n_pol_closed pc conn s /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64
     ==> ALL (\sc. ~(sc = word 0)) (s2n_pol_scheme_list conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pol_closed] THEN
  S2N_HCT_CONJS_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "s2n_pol_scheme_list")) (concl th)
    then MP_TAC th else failwith "x") THEN
  MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `sc:int64` THEN BETA_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s2n_static_schemes_gcc13_O2`; `pc:num`; `sc:int64`]
                S2N_HCT_NONNULL_OF_TABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1 S2N_HCT_TABLE_RANGE) THEN MATCH_MP_TAC MONO_ALL THEN
    X_GEN_TAC `t:num#num#num#num#num#num#num` THEN BETA_TAC THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The transport of the suites (the hypotheses 7 to 14 of S2N_HCC_SUITE).    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_SUITE = prove(S2N_HCT_SUITE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                `s0:armstate`; `config:int64`; `override:int64`;
                `cpolicy:int64`; `pol:int64`; `cp:int64`; `ncs:int16`;
                `suites:int64`] S2N_HCT_SUITE_FOREIGN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_HCT_CR 64;
    S2N_HCT_CR 64;
    S2N_HCT_FR 64 `(config:int64,552)`;
    S2N_HCT_FR 64 `(pol:int64,72)`;
    S2N_HCT_FR 16 `(cp:int64,24)`;
    S2N_HCT_FR 64 `(cp:int64,24)`;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
                    can (find_term (fun t -> t = `cs:num->int64`)) (concl th)
                    && can (find_term (fun t -> t = `csv:num->num`)) (concl th)
                  then MP_TAC(SPEC `i:num` th) else failwith "x") THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
                    can (find_term (fun t -> t = `suites:int64`)) (concl th)
                  then MP_TAC(SPEC `i:num` th) else failwith "y") THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [S2N_HCT_FR 64 `(suites:int64,8 * val(ncs:int16))`;
      S2N_HCT_FRB `(cs (i:num):int64,104)`]]);;

(* ------------------------------------------------------------------------- *)
(* The transport of the curves (the hypotheses 5 to 12 of S2N_HCC_GROUP).    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_GROUP = prove(S2N_HCT_GROUP_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `conn:int64`; `cfg:tls_cfg`; `s0:armstate`; `config:int64`;
                `override:int64`; `cpolicy:int64`; `pol:int64`;
                `read (memory :> bytes64
                   (word_add (pol:int64) (word 8))) (s0:armstate)`;
                `eccp:int64`;
                `read (memory :> bytes64
                   (word_add (pol:int64) (word 24))) (s0:armstate)`]
               S2N_HCT_CFG_NONNULL) THEN
  ANTS_TAC THENL [S2N_HCT_ANTS_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                `s0:armstate`; `config:int64`; `override:int64`;
                `cpolicy:int64`; `pol:int64`; `eccp:int64`; `ecnt:byte`;
                `ecurves:int64`] S2N_HCT_GROUP_FOREIGN) THEN
  ANTS_TAC THENL [S2N_HCT_ANTS_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_HCT_CR 64;
    S2N_HCT_CR 64;
    S2N_HCT_FR 64 `(config:int64,552)`;
    S2N_HCT_FR 64 `(pol:int64,72)`;
    S2N_HCT_FR 8 `(eccp:int64,16)`;
    S2N_HCT_FR 64 `(eccp:int64,16)`;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    s2n_hct_use (fun t -> free_in `ecv:num->int64` t) `i:num` THEN
    CONJ_TAC THENL
     [S2N_HCT_FR 64 `(ecurves:int64,8 * val(ecnt:byte))`;
      ASM_CASES_TAC `(ecv:num->int64) (i:num) = word 0` THENL
       [FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC th) THEN S2N_HCT_SR 16;
        SUBGOAL_THEN `MEM ((ecv:num->int64) (i:num),8)
                          (s2n_fp_foreign cfg conn ms (s0:armstate))`
          ASSUME_TAC THENL
         [s2n_hct_inst (s2n_hct_has_const "MEM") `i:num` THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
          S2N_HCT_FR 16 `((ecv:num->int64) (i:num),8)`]]]]);;

(* ------------------------------------------------------------------------- *)
(* The transport of the signature schemes and the default certificates (the  *)
(* hypotheses 13 to 26 of S2N_HCC_CERT): one tactic for each quantified      *)
(* conjunct.                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_hct_pred21 t =
  free_in `a_sarr:int64` t && free_in `a_sch:num->int64` t &&
  not(free_in `a_iana:num->int16` t) && not(s2n_hct_has_const "MEM" t);;
let s2n_hct_pred22 t = free_in `a_iana:num->int16` t;;
let s2n_hct_predsp t =
  s2n_hct_has_const "MEM" t && free_in `a_sarr:int64` t &&
  free_in `a_count:num` t && not(s2n_hct_has_const "ALL" t) &&
  not(free_in `a_prefs:int64` t) && free_in `ms:(byte list)list` t;;
let s2n_hct_pred23 t =
  free_in `dc:num->int64` t && not(free_in `a_ch:num->int64` t) &&
  not(free_in `a_pk:num->int64` t) && not(s2n_hct_has_const "MEM" t);;
let s2n_hct_pred24 t = free_in `a_pk:num->int64` t;;
let s2n_hct_pred25 t =
  free_in `a_hd:num->int64` t && not(free_in `a_hpt:num->int32` t);;
let s2n_hct_pred26 t = free_in `a_hpt:num->int32` t;;
let s2n_hct_preddc t =
  s2n_hct_has_const "MEM" t && free_in `dc:num->int64` t &&
  not(free_in `a_sarr:int64` t);;

let S2N_HCT_CERT_SARR_TAC =
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  s2n_hct_use s2n_hct_pred21 `i:num` THEN
  S2N_HCT_FR 64 `(a_sarr:int64,8 * a_count)`;;

let S2N_HCT_CERT_SCHEME_TAC =
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  s2n_hct_use s2n_hct_pred21 `i:num` THEN
  s2n_hct_use s2n_hct_pred22 `i:num` THEN
  SUBGOAL_THEN `MEM ((a_sch:num->int64) (i:num),56)
                    (s2n_fp_foreign cfg conn ms (s0:armstate))`
                    ASSUME_TAC THENL
   [S2N_HCT_FROM_INST s2n_hct_predsp `i:num`; ALL_TAC] THEN
  CONJ_TAC THENL
   [S2N_HCT_FR 16 `((a_sch:num->int64) (i:num),56)`; ALL_TAC] THEN
  CONJ_TAC THENL
   [S2N_HCT_FR 32 `((a_sch:num->int64) (i:num),56)`; ALL_TAC] THEN
  CONJ_TAC THENL
   [S2N_HCT_FR 32 `((a_sch:num->int64) (i:num),56)`; ALL_TAC] THEN
  CONJ_TAC THENL [S2N_HCT_FR 8 `((a_sch:num->int64) (i:num),56)`; ALL_TAC] THEN
  CONJ_TAC THENL [S2N_HCT_FR 8 `((a_sch:num->int64) (i:num),56)`; ALL_TAC] THEN
  CONJ_TAC THENL
   [S2N_HCT_FR 16 `((a_sch:num->int64) (i:num),56)`; ALL_TAC] THEN
  CONJ_TAC THENL
   [S2N_HCT_FR 64 `((a_sch:num->int64) (i:num),56)`; ALL_TAC] THEN
  ASM_CASES_TAC `(a_curve:num->int64) (i:num) = word 0` THENL
   [FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC th) THEN S2N_HCT_SR 32;
    SUBGOAL_THEN `MEM (word_add ((a_curve:num->int64) (i:num)) (word 4),4)
                      (s2n_fp_foreign cfg conn ms (s0:armstate))`
      ASSUME_TAC THENL
     [S2N_HCT_FROM_INST s2n_hct_predsp `i:num`; ALL_TAC] THEN
    S2N_HCT_FR 32 `(word_add ((a_curve:num->int64) (i:num)) (word 4),4)`];;

let S2N_HCT_CERT_SLOT_TAC =
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  s2n_hct_use s2n_hct_pred23 `t:num` THEN
  S2N_HCT_FR 64 `(config:int64,552)`;;

let S2N_HCT_CERT_CHAIN_TAC =
  X_GEN_TAC `t:num` THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  s2n_hct_use s2n_hct_pred24 `t:num` THEN
  SUBGOAL_THEN `MEM ((dc:num->int64) (t:num),88)
                    (s2n_fp_foreign cfg conn ms (s0:armstate))`
                    ASSUME_TAC THENL
   [S2N_HCT_FROM_INST s2n_hct_preddc `t:num`; ALL_TAC] THEN
  CONJ_TAC THENL
   [S2N_HCT_FR 64 `((dc:num->int64) (t:num),88)`;
    S2N_HCT_FR 64 `((dc:num->int64) (t:num),88)`];;

let S2N_HCT_CERT_HEAD_TAC =
  X_GEN_TAC `t:num` THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  s2n_hct_use s2n_hct_pred24 `t:num` THEN
  s2n_hct_use s2n_hct_pred25 `t:num` THEN
  SUBGOAL_THEN `MEM (word_add ((a_ch:num->int64) (t:num)) (word 8),8)
                    (s2n_fp_foreign cfg conn ms (s0:armstate))`
                    ASSUME_TAC THENL
   [S2N_HCT_FROM_INST s2n_hct_preddc `t:num`; ALL_TAC] THEN
  S2N_HCT_FR 64 `(word_add ((a_ch:num->int64) (t:num)) (word 8),8)`;;

let S2N_HCT_CERT_LEAF_TAC =
  X_GEN_TAC `t:num` THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  s2n_hct_use s2n_hct_pred24 `t:num` THEN
  s2n_hct_use s2n_hct_pred25 `t:num` THEN
  s2n_hct_use s2n_hct_pred26 `t:num` THEN
  SUBGOAL_THEN `MEM ((a_hd:num->int64) (t:num),4)
                    (s2n_fp_foreign cfg conn ms (s0:armstate))`
                    ASSUME_TAC THENL
   [S2N_HCT_FROM_INST s2n_hct_preddc `t:num`; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (word_add ((a_hd:num->int64) (t:num)) (word 64),4)
                    (s2n_fp_foreign cfg conn ms (s0:armstate))`
                    ASSUME_TAC THENL
   [S2N_HCT_FROM_INST s2n_hct_preddc `t:num`; ALL_TAC] THEN
  CONJ_TAC THENL
   [S2N_HCT_FR 32 `((a_hd:num->int64) (t:num),4)`;
    S2N_HCT_FR 32 `(word_add ((a_hd:num->int64) (t:num)) (word 64),4)`];;

let S2N_HCT_CERT = prove(S2N_HCT_CERT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `conn:int64`; `cfg:tls_cfg`; `s0:armstate`; `config:int64`;
                `override:int64`; `cpolicy:int64`; `pol:int64`;
                `read (memory :> bytes64
                   (word_add (pol:int64) (word 8))) (s0:armstate)`;
                `read (memory :> bytes64
                   (word_add (pol:int64) (word 40))) (s0:armstate)`;
                `a_prefs:int64`]
               S2N_HCT_CFG_NONNULL) THEN
  ANTS_TAC THENL [S2N_HCT_ANTS_TAC; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `s0:armstate`]
               S2N_HCT_CLOSED_SCHEMES) THEN
  ANTS_TAC THENL [S2N_HCT_ANTS_TAC; ALL_TAC] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `conn:int64`; `cfg:tls_cfg`; `s0:armstate`; `config:int64`]
               S2N_HCT_CFG_CERTS_LENGTH) THEN
  ANTS_TAC THENL [S2N_HCT_ANTS_TAC; ALL_TAC] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                `s0:armstate`; `config:int64`; `override:int64`;
                `cpolicy:int64`; `pol:int64`; `a_prefs:int64`;
                `a_count:num`; `a_sarr:int64`] S2N_HCT_SCHEME_FOREIGN) THEN
  ANTS_TAC THENL [S2N_HCT_ANTS_TAC; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                `s0:armstate`; `config:int64`; `dc:num->int64`]
               S2N_HCT_DC_FOREIGN) THEN
  ANTS_TAC THENL [S2N_HCT_ANTS_TAC; ALL_TAC] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_HCT_CR 64;
    S2N_HCT_CR 64;
    S2N_HCT_FR 64 `(config:int64,552)`;
    S2N_HCT_FR 64 `(pol:int64,72)`;
    S2N_HCT_FR 8 `(a_prefs:int64,16)`;
    S2N_HCT_FR 64 `(a_prefs:int64,16)`;
    S2N_HCT_CERT_SARR_TAC;
    S2N_HCT_CERT_SCHEME_TAC;
    S2N_HCT_CERT_SLOT_TAC;
    S2N_HCT_CERT_CHAIN_TAC;
    S2N_HCT_CERT_HEAD_TAC;
    S2N_HCT_CERT_LEAF_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The slots of the default certificates at the two states.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_DCSLOTS = prove(S2N_HCT_DCSLOTS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add conn (word 8)))
                     (s1:armstate) =
                read (memory :> bytes64 (word_add conn (word 8)))
                     (s0:armstate)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC(MATCH_MP (el 3 s2n_hct_ck)
                          (ASSUME `S2N_HCP_AGREE conn s0 s1`)) THEN
    REWRITE_TAC[S2N_HCP_GAPEX; S2N_HCP_GAPS; EX] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV THENC NUM_REDUCE_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (read (memory :> bytes64 (word_add conn (word 8)))
                          (s0:armstate),552)
                    (s2n_fp_foreign cfg conn ms s0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`cfg:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
                   `s0:armstate`] S2N_HCT_CFG_IN_FOREIGN) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  s2n_hct_use (fun t -> free_in `dc:num->int64` t &&
                        not(s2n_hct_has_const "MEM" t)) `t:num` THEN
  S2N_HCT_FR 64 `(read (memory :> bytes64 (word_add conn (word 8)))
                       (s0:armstate),552)`);;

let S2N_HCT_CFG_OK_CLOSED = prove
 (`!pc (conn:int64) (s:armstate).
     s2n_cfg_ok pc conn s ==> s2n_pol_closed pc conn s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  S2N_HCT_CONJS_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_pol_closed pc (conn:int64) (s:armstate)`
    then ACCEPT_TAC th else failwith "x"));;

(* ------------------------------------------------------------------------- *)
(* The blocks with the ghosts as functions of the state: the guarded facts   *)
(* of the first form follow from the equations (\i. f i) = g by instance.    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCT_ETA_TAC : tactic =
  fun (asl,w) ->
    let (g,arg) = dest_comb (rhs w) in
    let th = snd(find (fun (_,th) -> let c = concl th in
                         is_eq c && is_abs(lhs c) && rhs c = g) asl) in
    ACCEPT_TAC (BETA_RULE (AP_THM th arg)) (asl,w);;

let S2N_HCT_SUITE_G = prove(S2N_HCT_SUITE_G_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_HCT_SUITE) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
           S2N_HCT_ETA_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCT_GROUP_G = prove(S2N_HCT_GROUP_G_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_HCT_GROUP) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
           S2N_HCT_ETA_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCT_CERT_G = prove(S2N_HCT_CERT_G_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a_count < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `read (memory :> bytes8 (a_prefs:int64)) (s0:armstate)`
                 VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes8 (a_prefs:int64)) (s0:armstate) =
                word a_count` ASSUME_TAC THENL
   [ACCEPT_TAC(SYM(REWRITE_RULE
      [ASSUME `val(read (memory :> bytes8 (a_prefs:int64)) (s0:armstate)) =
               a_count`]
      (ISPEC `read (memory :> bytes8 (a_prefs:int64)) (s0:armstate)`
             WORD_VAL)));
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_closed pc (conn:int64) (s0:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCT_CFG_OK_CLOSED THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL S2N_HCT_CERT) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
           S2N_HCT_ETA_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCT_DCSLOTS_G = prove(S2N_HCT_DCSLOTS_G_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_HCT_DCSLOTS) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           GEN_TAC THEN DISCH_TAC THEN
           FIRST_ASSUM(fun th -> if concl th =
               `read (memory :> bytes64 (word_add conn (word 8)))
                     (s0:armstate) = config`
             then REWRITE_TAC[th] else failwith "x") THEN
           S2N_HCT_ETA_TAC];
    DISCH_THEN ACCEPT_TAC]);;
