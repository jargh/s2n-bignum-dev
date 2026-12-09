(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the lemmas of s2n_chv2_kt_inst_spec.ml: the hypotheses and the  *)
(* closure facts of the K/T lemmas of s2n_chv2_kt_spec.ml at the instance of *)
(* the ClientHello chain, from the invariant of the handler at its entry.    *)
(*                                                                           *)
(* THE PROOF. Each lemma is proved from its antecedent (the invariant        *)
(* S2N_HSL_CH_INV and the ghost equations) in the way of the group lemmas of *)
(* s2n_hsl_ch_ghosts_proof.ml: the invariant is unfolded to its facts about  *)
(* the connection, the ghost equations substitute the reads, and the facts   *)
(* that the K/T lemmas need are extracted:                                   *)
(*  - the table of the 20 extension types of the library and its relocated   *)
(*    pointers (S2N_HSL_CH_KT_FACTS of s2n_hsl_ch_kt_spec.ml, assumed);      *)
(*  - the message of handshake.io is the bytes l that the chain decodes, and *)
(*    the block of the allocator that holds it does not wrap around;         *)
(*  - the hello of the scope (it offers supported_versions and has no early  *)
(*    data) from the antecedent that the message is not in an exit class of  *)
(*    the machine, through the bridge of s2n_ch_bridge_decode.ml;            *)
(*  - the entry state of the connection: the bitmap of the extensions        *)
(*    received and the curve of the client with its key are clear (the first *)
(*    hello or the second after the HelloRetryRequest, by the order of the   *)
(*    events), the slots of the hybrid groups are NULL, the application      *)
(*    protocol has a 0 byte, the early data state is 0 or 2; and the three   *)
(*    facts that the invariant does not give yet                             *)
(*    (S2N_KT_INST_GAPS of s2n_chv2_kt_inst_gaps_spec.ml, assumed);          *)
(*  - the pure lemma S2N_KT_HYP_PURE2: the facts about the parse and the two *)
(*    stores of the chain (the table of the extensions of the parse, the     *)
(*    bytes that the parse and the stores leave as they are) give S2N_KT_HYP *)
(*    for the connection ccx at the entry of the loop.                       *)
(* The closure facts are then the lemma S2N_KT_CLOSURE at the explicit       *)
(* relations of the instance.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_gaps_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_trace.ml";;

(* ------------------------------------------------------------------------- *)
(* Splices of the connection: the bytes outside the written range are the    *)
(* same; the lists of ranges of the loop (S2N_KT_KEEPS_SAME).                *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_MOD_ARITH = prove
 (`!X M R Q. ~(M = 0) /\ ~(R = 0) /\ X < M
             ==> (X + M * Q) MOD (M * R) = X + M * (Q MOD R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Q:num`; `R:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`Q DIV R`,`u:num`) THEN SPEC_TAC(`Q MOD R`,`r:num`) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_VAR_TAC THEN
  SUBGOAL_THEN `X + M * (u * R + r) = u * (M * R) + (X + M * r)` SUBST1_TAC
  THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
  SUBGOAL_THEN `M * (r + 1) <= M * R` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES; LEFT_ADD_DISTRIB] THEN ASM_ARITH_TAC);;

let S2N_KT_SPLICE1_MOD = prove
 (`!c k l v.
     k + l <= 4280
     ==> s2n_prch_splice_gcc13_O2 c 0 4280 [k,l,v] =
         s2n_elp_put_gcc13_O2 c k l v MOD 2 EXP (8 * 4280)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_prch_splice_gcc13_O2; s2n_elp_put_gcc13_O2; FST; SND] THEN
  REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1; SUB_0; MOD_1; ADD_CLAUSES] THEN
  SUBGOAL_THEN `2 EXP (8 * (k + l)) = 2 EXP (8 * k) * 2 EXP (8 * l)`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM EXP_ADD; LEFT_ADD_DISTRIB]; ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP (8 * 4280) =
                (2 EXP (8 * k) * 2 EXP (8 * l)) *
                 2 EXP (8 * (4280 - (k + l)))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  ABBREV_TAC `R = 2 EXP (8 * (4280 - (k + l)))` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0) /\ ~(R = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"; "R"] THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `c MOD A + A * v MOD B < A * B` ASSUME_TAC THENL
   [SUBGOAL_THEN `c MOD A < A /\ v MOD B < B` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `A * (v MOD B + 1) <= A * B` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES; LEFT_ADD_DISTRIB] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c MOD A + A * v MOD B`; `A * B`; `R:num`;
                `c DIV (A * B)`] S2N_KT_MOD_ARITH) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(SUBST1_TAC o REWRITE_RULE[GSYM ADD_ASSOC]) THEN
  CONV_TAC NUM_RING);;

let S2N_KT_SPLICE1_SAME = prove
 (`!c k l v. k + l <= 4280
             ==> S2N_KT_SAME [(k,l)] c
                  (s2n_prch_splice_gcc13_O2 c 0 4280 [k,l,v])`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_KT_SPLICE1_MOD] THEN
  REWRITE_TAC[S2N_KT_SAME] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s2n_elp_put_gcc13_O2 c k l v`; `q:num`; `1`; `4280`]
    S2N_KT_BYTES_MOD) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `l:num`; `v:num`] S2N_KT_SAME_PUT) THEN
  REWRITE_TAC[S2N_KT_SAME] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[]);;

let S2N_KT_KEEPS_IN = prove
 (`!k c c' q. s2n_erg_keeps_gcc13_O2 k c c' /\ S2N_KT_IN q k
              ==> s2n_elp_bytes_gcc13_O2 c' q 1 = s2n_elp_bytes_gcc13_O2 c q
                1`,
  S2N_KT_LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; ALL; S2N_KT_IN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`c':num`; `x:num`; `y:num`; `q - x`; `1`]
      S2N_KT_BYTES_SUB) THEN
    MP_TAC(SPECL [`c:num`; `x:num`; `y:num`; `q - x`; `1`]
      S2N_KT_BYTES_SUB) THEN
    SUBGOAL_THEN `x + (q - x) = q` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `c':num`; `q:num`]) THEN
    ASM_REWRITE_TAC[s2n_erg_keeps_gcc13_O2; ALL]]);;

let S2N_KT_KEEPS_SAME = prove
 (`!k w c c'. s2n_erg_keeps_gcc13_O2 k c c' /\
              (!q. q < 4280 /\ ~S2N_KT_IN q w ==> S2N_KT_IN q k)
              ==> S2N_KT_SAME w c c'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_SAME] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_KT_KEEPS_IN THEN EXISTS_TAC `k:(num#num)list` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tactics that join the equations about one read.                           *)
(* ------------------------------------------------------------------------- *)

(* tactics for joining equations about the same read (tests) *)

let s2n_kt_is_read_eq th =
  let c = concl th in
  is_eq c &&
  (try (match lhand c with
          Comb(Comb(Const("read",_),_),_) -> true | _ -> false)
   with Failure _ -> false);;

(* for assumptions L = R1 and L = R2 (L a read of the state) add R1 = R2     *)

let S2N_KT_JOIN_TAC : tactic = fun (asl,w) ->
  let eqs = filter s2n_kt_is_read_eq (map snd asl) in
  let rec groups l acc =
    match l with
      [] -> acc
    | th::rest ->
        let lhs0 = lhand(concl th) in
        let same,others = partition (fun t -> lhand(concl t) = lhs0) rest in
        groups others ((th::same)::acc) in
  let gs = filter (fun g -> length g >= 2) (groups eqs []) in
  let news = flat(map (fun g ->
      let th0 = hd g in
      map (fun th ->
        let r1 = rand(concl th0) and r2 = rand(concl th) in
        if r1 = r2 then TRUTH else TRANS (SYM th0) th) (tl g)) gs) in
  let news = filter (fun th -> concl th <> `T`) news in
  MAP_EVERY ASSUME_TAC news (asl,w);;

(* replace each conjunctive assumption by its conjuncts (keep the original) *)

let S2N_KT_SPLIT_ASMS_TAC : tactic = fun (asl,w) ->
  let cs = flat(map (fun (_,th) -> if is_conj(concl th) then CONJUNCTS th else
    [])
                    asl) in
  MAP_EVERY ASSUME_TAC cs (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The types of the loop from the static facts of the library.               *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_STATIC_DERIVE = prove
 (`!pc s n arr (tys:num->int64) (iana:num->int16) (resp:num->byte)
    (minv:num->int16).
     S2N_KT_STATIC_CH pc s /\ S2N_KT_LIST_RELOC pc s /\
     read (memory :> bytes64(word(pc + data_extension_lists))) s = arr /\
     read (memory :> bytes8(word(pc + 1048896))) s = word n /\ n < 256 /\
     (!j. j < n
          ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
              tys j /\
              read (memory :> bytes16(tys j)) s = iana j /\
              read (memory :> bytes8(word_add (tys j) (word 2))) s =
              resp j /\
              read (memory :> bytes16(word_add (tys j) (word 4))) s =
              minv j)
     ==> S2N_KT_STATIC n iana resp minv`,
  REPEAT GEN_TAC THEN
    REWRITE_TAC[S2N_KT_STATIC_CH; S2N_KT_LIST_RELOC] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `n = 20` ASSUME_TAC THENL
     [SUBGOAL_THEN `(word n:byte) = word 20` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(arr:int64) = word(pc + 1028416)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 20`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `(arr:int64) = word(pc + 1028416)`)) THEN
    REWRITE_TAC[S2N_KT_STATIC] THEN
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV EXPAND_CASES_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_KT_EXTT; ALL; GSYM WORD_ADD; GSYM
      ADD_ASSOC]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(GEN_BETA_CONV))) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV EL_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    S2N_KT_SPLIT_ASMS_TAC THEN S2N_KT_JOIN_TAC THEN S2N_KT_JOIN_TAC THEN
    ASSUM_LIST(fun ths ->
      let tyseqs = filter (fun th -> is_eq(concl th) &&
        (try rator(rhs(concl th)) = `tys:num->int64` &&
             fst(dest_const(rator(lhs(concl th)))) = "word"
         with Failure _ -> false)) ths in
      RULE_ASSUM_TAC(REWRITE_RULE(map SYM tyseqs))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    S2N_KT_JOIN_TAC THEN
    ASSUM_LIST(fun ths ->
      let isv t = (try mem (fst(dest_var(rator t))) ["iana";"resp";"minv"]
                   with Failure _ -> false) in
      let isw t = (try fst(dest_const(rator t)) = "word" with Failure _ ->
        false) in
      let keep = mapfilter (fun th ->
        if not(is_eq(concl th)) then failwith "no"
        else if isv(lhs(concl th)) && isw(rhs(concl th)) then th
        else if isv(rhs(concl th)) && isw(lhs(concl th)) then SYM th
        else failwith "no") ths in
      POP_ASSUM_LIST(K ALL_TAC) THEN MAP_EVERY ASSUME_TAC keep) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    REWRITE_TAC[S2N_KT_IANA; S2N_KT_RESP; S2N_KT_MINV] THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_RED_CONV)) THEN
    REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The table of the parse of the extensions (PEL), the table pt of the       *)
(* chain and the presence of the extensions in it.                           *)
(* ------------------------------------------------------------------------- *)

(* the table of the parse (PEL) *)

let S2N_KT_LEN_SUPP = prove
 (`LENGTH s2n_supported_extensions_gcc13_O2 = 21`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_KT_ID_LT_MEM = prove
 (`!t. s2n_extension_id_gcc13_O2 t < 21
       ==> MEM t s2n_supported_extensions_gcc13_O2`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `MEM (t:int16) s2n_supported_extensions_gcc13_O2` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`s2n_supported_extensions_gcc13_O2`; `t:int16`]
         S2N_CHB_INDEX_NOT_MEM) THEN
  ASM_REWRITE_TAC[S2N_KT_LEN_SUPP] THEN
  UNDISCH_TAC `s2n_extension_id_gcc13_O2 t < 21` THEN
  REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN ARITH_TAC);;

let S2N_KT_ZERO_SUB = prove
 (`!c p a. s2n_elp_bytes_gcc13_O2 c p 32 = 0 /\ a + 1 <= 32
           ==> s2n_elp_bytes_gcc13_O2 c (p + a) 1 = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `p:num`; `32`; `a:num`; `1`] S2N_KT_BYTES_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[DIV_0; MOD_0]);;

let S2N_KT_PEL1 = prove
 (`!c toff base es j t d.
     S2N_CHV2_PEL c toff base es /\ j < LENGTH es /\ EL j es = (t,d) /\
     MEM t s2n_supported_extensions_gcc13_O2
     ==> word(s2n_elp_bytes_gcc13_O2 c (toff + 32 * s2n_extension_id_gcc13_O2
       t)
                8):int64 =
         word_add base
          (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4)) /\
         s2n_elp_bytes_gcc13_O2 c
          (toff + 32 * s2n_extension_id_gcc13_O2 t + 28) 1 = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_PEL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[FST] THEN
  REWRITE_TAC[S2N_CHV2_PEXT; GSYM ADD_ASSOC] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_PEL2 = prove
 (`!c toff base es t.
     S2N_CHV2_PEL c toff base es /\ MEM t s2n_supported_extensions_gcc13_O2 /\
     tls_find_ext t es = NONE
     ==> s2n_elp_bytes_gcc13_O2 c (toff + 32 * s2n_extension_id_gcc13_O2 t) 32
       =
         0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_PEL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `s2n_extension_id_gcc13_O2 t` o
    CONJUNCT1 o CONJUNCT2) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`] S2N_CHB_FIND_EXT_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:int16`; `FST(EL j (es:tls_exts))`] S2N_CHB_ID_INJ) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]);;

let S2N_KT_PEL3 = prove
 (`!c toff base es e.
     S2N_CHV2_PEL c toff base es /\ e < 21
     ==> s2n_elp_bytes_gcc13_O2 c (toff + 32 * e + 28) 1 = 0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?j. j < LENGTH (es:tls_exts) /\
                     s2n_extension_id_gcc13_O2 (FST(EL j es)) = e` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `MEM (FST(EL j (es:tls_exts)))
      s2n_supported_extensions_gcc13_O2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KT_ID_LT_MEM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:num`; `toff:num`; `base:int64`; `es:tls_exts`; `j:num`;
                  `FST(EL j (es:tls_exts))`; `SND(EL j (es:tls_exts))`]
      S2N_KT_PEL1) THEN
    ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `S2N_CHV2_PEL c toff base (es:tls_exts)` THEN
    REWRITE_TAC[S2N_CHV2_PEL] THEN
    DISCH_THEN(MP_TAC o SPEC `e:num` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      UNDISCH_TAC `~(?j. j < LENGTH (es:tls_exts) /\
                         s2n_extension_id_gcc13_O2 (FST(EL j es)) = e)` THEN
      REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_KT_ZERO_SUB
        (CONJ th (ARITH_RULE `28 + 1 <= 32`)))) THEN
      REWRITE_TAC[ADD_ASSOC]]]);;

(* the table pt and the presence of the extensions *)

let S2N_KT_PT_BYTES = prove
 (`!c0 ccx a l. S2N_KT_SAME [(162,2);(600,8)] c0 ccx /\ a + l <= 704
                ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808
                  704)
                      a l =
                    s2n_elp_bytes_gcc13_O2 c0 (2808 + a) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ccx:num`; `2808`; `704`; `a:num`; `l:num`] S2N_KT_BYTES_SUB)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s2n_elp_bytes_gcc13_O2 ccx 2808 704`; `a:num`; `l:num`]
    s2n_elp_bytes_gcc13_O2) THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`l:num`; `[(162,2);(600,8)]`; `c0:num`; `ccx:num`;
                `2808 + a`] S2N_KT_BYTES_FROM_SAME) THEN
  ASM_REWRITE_TAC[S2N_KT_DISJ] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

let S2N_KT_NONZERO_PTR = prove
 (`!(md:int64) b k. 0 < k /\ val md + b + k < 2 EXP 64
                    ==> ~(word_add (word_add md (word b)) (word k) = word 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b MOD 2 EXP 64 = b /\ k MOD 2 EXP 64 = k /\
                (val(md:int64) + b) MOD 2 EXP 64 = val md + b /\
                ((val md + b) + k) MOD 2 EXP 64 = (val md + b) + k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num` o
    check (fun th -> is_eq(concl th) &&
                     type_of(lhand(concl th)) = `:int64`)) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_KT_PRES_OF_FIND = prove
 (`!c0 ccx es md B0 t dd.
     S2N_CHV2_PEL c0 2808 (word_add md (word B0)) es /\
     S2N_KT_SAME [(162,2);(600,8)] c0 ccx /\
     val md + B0 + LENGTH(tls_list tls_extension es) < 2 EXP 64 /\
     MEM t s2n_supported_extensions_gcc13_O2 /\ tls_find_ext t es = SOME dd
     ==> ~(s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
            (s2n_extension_id_gcc13_O2 t) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`; `dd:byte list`]
    S2N_CHB_FIND_EXT_SOME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c0:num`; `2808`; `word_add md (word B0):int64`;
                `es:tls_exts`; `j:num`; `t:int16`; `dd:byte list`]
                  S2N_KT_PEL1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  MP_TAC(SPECL [`c0:num`; `ccx:num`; `32 * s2n_extension_id_gcc13_O2 t`; `8`]
    S2N_KT_PT_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`es:tls_exts`; `j:num`; `t:int16`; `dd:byte list`]
    S2N_CHB_EXT_LENGTHS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_KT_NONZERO_PTR THEN CONJ_TAC THENL
   [ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_KT_IANA_0 = prove
 (`S2N_KT_IANA 0 = word 43`,
  REWRITE_TAC[S2N_KT_IANA] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

let S2N_KT_IANA_17 = prove
 (`S2N_KT_IANA 17 = word 42`,
  REWRITE_TAC[S2N_KT_IANA] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

let S2N_KT_ZERO_SUB8 = prove
 (`!c p. s2n_elp_bytes_gcc13_O2 c p 32 = 0
         ==> s2n_elp_bytes_gcc13_O2 c p 8 = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `p:num`; `32`; `0`; `8`] S2N_KT_BYTES_SUB) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[DIV_0; MOD_0]);;

let S2N_KT_TABLE_DERIVE = prove
 (`!c0 ccx es md B0 (d:num->byte list).
     S2N_CHV2_PEL c0 2808 (word_add md (word B0)) es /\
     S2N_KT_SAME [(162,2);(600,8)] c0 ccx /\
     val md + B0 + LENGTH(tls_list tls_extension es) < 2 EXP 64 /\
     ~(tls_find_ext (word 43) es = NONE) /\ tls_find_ext (word 42) es = NONE /\
     (!j. j < 20 ==> d j = S2N_CHV2_EXTD (SOME es) (S2N_KT_IANA j))
     ==> S2N_KT_TABLE d (s2n_elp_bytes_gcc13_O2 ccx 2808 704)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KT_TABLE; S2N_KT_PRES] THEN REPEAT CONJ_TAC THENL
   [(* the extension supported_versions is in the table *)
    REWRITE_TAC[S2N_KT_IANA_0] THEN
    MP_TAC(ISPEC `tls_find_ext (word 43:int16) es` (cases "option")) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dd:byte list` ASSUME_TAC) THEN
    MP_TAC(SPECL [`c0:num`; `ccx:num`; `es:tls_exts`; `md:int64`; `B0:num`;
                  `word 43:int16`; `dd:byte list`] S2N_KT_PRES_OF_FIND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPEC `0` S2N_KT_SUPP) THEN REWRITE_TAC[S2N_KT_IANA_0] THEN
    CONV_TAC NUM_REDUCE_CONV;
    (* no processed flag *)
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REWRITE_TAC[s2n_elp_pproc_gcc13_O2] THEN
    MP_TAC(SPECL [`c0:num`; `ccx:num`; `32 * e + 28`; `1`] S2N_KT_PT_BYTES)
      THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c0:num`; `2808`; `word_add md (word B0):int64`;
                  `es:tls_exts`; `e:num`] S2N_KT_PEL3) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[BIT_WORD_0];
    (* no early data *)
    MP_TAC(SPEC `17` S2N_KT_SUPP) THEN REWRITE_TAC[S2N_KT_IANA_17] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c0:num`; `2808`; `word_add md (word B0):int64`;
                  `es:tls_exts`; `word 42:int16`] S2N_KT_PEL2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `word 42:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c0:num`; `ccx:num`; `32 * s2n_extension_id_gcc13_O2 (word
      42)`;
                  `8`] S2N_KT_PT_BYTES) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
    REWRITE_TAC[s2n_elp_pdata_gcc13_O2] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_KT_ZERO_SUB8 th)) THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    (* the data of the types that are missing *)
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "S2N_CHV2_EXTD")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `tls_find_ext (S2N_KT_IANA j) es = NONE` ASSUME_TAC THENL
     [MP_TAC(ISPEC `tls_find_ext (S2N_KT_IANA j) es` (cases "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
        (X_CHOOSE_THEN `dd:byte list` ASSUME_TAC)) THEN
      MP_TAC(SPECL [`c0:num`; `ccx:num`; `es:tls_exts`; `md:int64`; `B0:num`;
                    `S2N_KT_IANA j`; `dd:byte list`] S2N_KT_PRES_OF_FIND) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[S2N_KT_SUPP];
      ASM_REWRITE_TAC[S2N_CHV2_EXTD]]]);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection that the parse and the two stores of the      *)
(* chain leave as they are.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_SAME_BYTES = prove
 (`!w c c' p l. S2N_KT_SAME w c c' /\ S2N_KT_DISJ (p,l) w /\ p + l <= 4280
                ==> s2n_elp_bytes_gcc13_O2 c' p l =
                    s2n_elp_bytes_gcc13_O2 c p l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN
  EXISTS_TAC `w:(num#num)list` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_KT_ENTRY_SAME = prove
 (`!c c' nc cp cid gs.
     S2N_KT_SAME [(128,34);(1896,4);(2752,840);(162,2);(600,8)] c c' /\
     S2N_KT_ENTRY c nc cp cid gs
     ==> S2N_KT_ENTRY c' nc cp cid gs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "same") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p l. p + l <= 4280 /\
          S2N_KT_DISJ (p,l) [(128,34);(1896,4);(2752,840);(162,2);(600,8)]
          ==> s2n_elp_bytes_gcc13_O2 c' p l = s2n_elp_bytes_gcc13_O2 c p l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_SAME_BYTES THEN
    EXISTS_TAC `[(128,34);(1896,4);(2752,840);(162,2);(600,8)]` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < 4 ==> s2n_elp_bytes_gcc13_O2 c' (616 + 8 * k) 8 =
                  s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[S2N_KT_DISJ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_elp_bytes_gcc13_O2 c' 83 3 = s2n_elp_bytes_gcc13_O2 c 83 3 /\
    s2n_elp_bytes_gcc13_O2 c' 1412 1 = s2n_elp_bytes_gcc13_O2 c 1412 1 /\
    s2n_elp_bytes_gcc13_O2 c' 2383 1 = s2n_elp_bytes_gcc13_O2 c 2383 1 /\
    s2n_elp_bytes_gcc13_O2 c' 2384 256 = s2n_elp_bytes_gcc13_O2 c 2384 256 /\
    s2n_elp_bytes_gcc13_O2 c' 648 8 = s2n_elp_bytes_gcc13_O2 c 648 8 /\
    s2n_elp_bytes_gcc13_O2 c' 656 8 = s2n_elp_bytes_gcc13_O2 c 656 8 /\
    s2n_elp_bytes_gcc13_O2 c' 664 8 = s2n_elp_bytes_gcc13_O2 c 664 8 /\
    s2n_elp_bytes_gcc13_O2 c' 672 8 = s2n_elp_bytes_gcc13_O2 c 672 8 /\
    s2n_elp_bytes_gcc13_O2 c' 752 8 = s2n_elp_bytes_gcc13_O2 c 752 8 /\
    s2n_elp_bytes_gcc13_O2 c' 768 8 = s2n_elp_bytes_gcc13_O2 c 768 8 /\
    s2n_elp_bytes_gcc13_O2 c' 776 8 = s2n_elp_bytes_gcc13_O2 c 776 8 /\
    s2n_elp_bytes_gcc13_O2 c' 856 8 = s2n_elp_bytes_gcc13_O2 c 856 8 /\
    s2n_elp_bytes_gcc13_O2 c' 4120 4 = s2n_elp_bytes_gcc13_O2 c 4120 4`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[S2N_KT_DISJ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  UNDISCH_TAC `S2N_KT_ENTRY c nc cp cid gs` THEN
  REWRITE_TAC[S2N_KT_ENTRY; S2N_KT_CURS; S2N_KT_KEMZ] THEN
  ASM_SIMP_TAC[]);;

let S2N_KT_SAME_APPEND = prove
 (`!a b c c1 c2. S2N_KT_SAME a c c1 /\ S2N_KT_SAME b c1 c2
                 ==> S2N_KT_SAME (APPEND a b) c c2`,
  ACCEPT_TAC S2N_KT_SAME_TRANS);;

let S2N_KT_PARSE_SAME = prove
 (`!c0e c0. ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                         s2n_elp_bytes_gcc13_O2 c0e k l) S2N_CHV2_PARSE_KEEP
            ==> S2N_KT_SAME [(128,34);(1896,4);(2752,840)] c0e c0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_KEEPS_SAME THEN
  EXISTS_TAC `S2N_CHV2_PARSE_KEEP` THEN CONJ_TAC THENL
   [REWRITE_TAC[s2n_erg_keeps_gcc13_O2] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_CHV2_PARSE_KEEP; S2N_KT_IN] THEN ARITH_TAC]);;

let S2N_KT_CCX_SAME = prove
 (`!c0 cci ccx b v1 v2.
     cci = (if b then c0
            else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v1]) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v2]
     ==> S2N_KT_SAME [(162,2);(600,8)] c0 ccx`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `S2N_KT_SAME [(162,2)] c0 cci` ASSUME_TAC THENL
   [ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[S2N_KT_SAME_REFL] THEN
    MATCH_MP_TAC S2N_KT_SPLICE1_SAME THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_KT_SAME [(600,8)] cci ccx` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_KT_SPLICE1_SAME THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`[(162,2)]`; `[(600,8)]`; `c0:num`; `cci:num`; `ccx:num`]
    S2N_KT_SAME_APPEND) THEN
  ASM_REWRITE_TAC[APPEND]);;

(* ------------------------------------------------------------------------- *)
(* The length of the hello and the data of the extensions of the types.      *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_HELLO_LEN = prove
 (`!l hv hr hsid hcs hcm es hrest.
     s2n_get_client_hello_gcc13_O2 l =
     SOME(ClientHello hv hr hsid hcs hcm (SOME es),hrest)
     ==> LENGTH l = (40 + LENGTH hsid + 2 * LENGTH hcs + LENGTH hcm) +
                    LENGTH(tls_list tls_extension es) + LENGTH hrest`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`; `hsid:byte list`;
                `hcs:int16 list`; `hcm:byte list`; `es:tls_exts`;
                `hrest:byte list`] S2N_CHB_HELLO_BYTES_SOME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `l:byte list`
                        then SUBST1_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
                  S2N_CHB_LENGTH_LIST_U16; tls_extensions] THEN
  ARITH_TAC);;

let S2N_KT_EXTD_IANA = prove
 (`!(d:num->byte list) (iana:num->int16) n es.
     n = 20 /\ (!j. j < 20 ==> iana j = S2N_KT_IANA j) /\
     (!j. j < n ==> d j = S2N_CHV2_EXTD (SOME es) (iana j))
     ==> !j. j < 20 ==> d j = S2N_CHV2_EXTD (SOME es) (S2N_KT_IANA j)`,
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the K/T lemmas at the entry of the loop, from the       *)
(* parse and the two stores (S2N_KT_HYP_PURE2).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_HYP_PURE2 = prove
 (`!pc s n arr (tys:num->int64) (iana:num->int16) (resp:num->byte)
   (minv:num->int16) (d:num->byte list) (c0e:num) (c0:num) (cci:num) (ccx:num)
   (md:int64) (l:byte list) (wc:int32) (fl8:byte)
   hv hr hsid hcs hcm hes hrest (ecnt:byte) (ecv:num->int64) (eids:num->int16)
   (b:bool) v1 v2 (nn:num).
   S2N_KT_STATIC_CH pc s /\ S2N_KT_LIST_RELOC pc s /\
   read (memory :> bytes64(word(pc + data_extension_lists))) s = arr /\
   read (memory :> bytes8(word(pc + 1048896))) s = word n /\ n < 256 /\
   (!j. j < n
        ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s = tys j /\
            read (memory :> bytes16(tys j)) s = iana j /\
            read (memory :> bytes8(word_add (tys j) (word 2))) s = resp j /\
            read (memory :> bytes16(word_add (tys j) (word 4))) s = minv j) /\
   LENGTH l = nn /\
   val md + nn < 2 EXP 64 /\
   s2n_get_client_hello_gcc13_O2 l =
   SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
   (!j. j < n ==> d j = S2N_CHV2_EXTD hes (iana j)) /\
   (?es. hes = SOME es /\ ~(tls_find_ext (word 43) es = NONE) /\
         tls_find_ext (word 42) es = NONE) /\
   S2N_KT_ENTRY c0e (val ecnt) ecv eids (S2N_KT_GROUPS (d 1)) /\
   S2N_CHV2_PARSED c0e c0 md nn wc fl8
    (ClientHello hv hr hsid hcs hcm hes) /\
   cci = (if b then c0
          else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v1]) /\
   ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v2]
   ==> S2N_KT_HYP n iana resp minv d (s2n_elp_bytes_gcc13_O2 ccx 2808 704) ccx
        (val ecnt) ecv eids`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `nn:num`)) THEN
    SUBGOAL_THEN `S2N_KT_STATIC n iana resp minv` ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL S2N_KT_STATIC_DERIVE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `hes:tls_exts option`)) THEN
    SUBGOAL_THEN
     `LENGTH(l:byte list) =
      (40 + LENGTH(hsid:byte list) + 2 * LENGTH(hcs:int16 list) +
       LENGTH(hcm:byte list)) +
      LENGTH(tls_list tls_extension (es:tls_exts)) + LENGTH(hrest:byte list)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`;
                          `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                          `es:tls_exts`; `hrest:byte list`] S2N_KT_HELLO_LEN)
                            THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `S2N_CHV2_PEL (c0:num) 2808
        (word_add (md:int64) (word(40 + LENGTH(hsid:byte list) +
           2 * LENGTH(hcs:int16 list) + LENGTH(hcm:byte list)))) (es:tls_exts)
             /\
      ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                   s2n_elp_bytes_gcc13_O2 (c0e:num) k l) S2N_CHV2_PARSE_KEEP`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
         is_const t && fst(dest_const t) = "S2N_CHV2_PARSED")) (concl th)))
           THEN
      REWRITE_TAC[S2N_CHV2_PARSED; S2N_CHV2_FIELDS] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      REWRITE_TAC[injectivity "option"; distinctness "option"] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `es:tls_exts`) THEN REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `S2N_KT_SAME [(128,34);(1896,4);(2752,840)] c0e c0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KT_PARSE_SAME THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `S2N_KT_SAME [(162,2);(600,8)] c0 ccx` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`c0:num`; `cci:num`; `ccx:num`; `b:bool`; `v1:num`;
                          `v2:num`] S2N_KT_CCX_SAME) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `S2N_KT_SAME [(128,34);(1896,4);(2752,840);(162,2);(600,8)] c0e ccx`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`[(128,34);(1896,4);(2752,840)]`; `[(162,2);(600,8)]`;
                    `c0e:num`; `c0:num`; `ccx:num`] S2N_KT_SAME_APPEND) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[APPEND]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `n = 20 /\ (!j. j < 20 ==> (iana:num->int16) j = S2N_KT_IANA j)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `S2N_KT_STATIC n iana resp minv` THEN
      REWRITE_TAC[S2N_KT_STATIC] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < 20 ==> (d:num->byte list) j =
                     S2N_CHV2_EXTD (SOME(es:tls_exts)) (S2N_KT_IANA j)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`d:num->byte list`; `iana:num->int16`; `n:num`;
                          `es:tls_exts`] S2N_KT_EXTD_IANA) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `S2N_KT_TABLE d (s2n_elp_bytes_gcc13_O2 ccx 2808 704)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`c0:num`; `ccx:num`; `es:tls_exts`; `md:int64`;
        `40 + LENGTH(hsid:byte list) + 2 * LENGTH(hcs:int16 list) +
         LENGTH(hcm:byte list)`; `d:num->byte list`] S2N_KT_TABLE_DERIVE) THEN
      REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      UNDISCH_TAC `val(md:int64) + LENGTH(l:byte list) < 2 EXP 64` THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) &&
          lhs(concl th) = `LENGTH(l:byte list)` then SUBST1_TAC th
          else NO_TAC) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `S2N_KT_ENTRY ccx (val(ecnt:byte)) ecv eids (S2N_KT_GROUPS (d 1))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`c0e:num`; `ccx:num`; `val(ecnt:byte)`;
                    `ecv:num->int64`; `eids:num->int16`;
                    `S2N_KT_GROUPS ((d:num->byte list) 1)`] S2N_KT_ENTRY_SAME)
                      THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[S2N_KT_HYP] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Library lemmas for the facts of the invariant: windows of the             *)
(* connection, a block of the allocator that does not wrap.                  *)
(* ------------------------------------------------------------------------- *)

(* s2n_hsl_ch_ghosts_proof.ml under the prefix S2N_KT_)                      *)

let S2N_KT_BYTES_SUB2 = prove
 (`!(a:int64) (nn:num) (d:num) (k:num) (n:num) (s:armstate).
     read (memory :> bytes(a,nn)) s = d /\ k + n <= nn
     ==> read (memory :> bytes(word_add a (word k),n)) s =
         s2n_elp_bytes_gcc13_O2 d k n`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (nn - k) n = n` SUBST1_TAC THENL
   [UNDISCH_TAC `k + n <= nn` THEN ARITH_TAC; REFL_TAC]);;

let S2N_KT_READ64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_KT_CONT_NOWRAP = prove
 (`!(p:int64) n (a:int64) m.
     contained (p,n) (a,m) /\ val a + m < 2 EXP 64 ==> val p + n < 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES; VAL_BOUND_64] THEN
    MP_TAC(ISPEC `p:int64` VAL_BOUND_64) THEN SIMP_TAC[DIMINDEX_64];
    ALL_TAC] THEN
  UNDISCH_TAC `contained (p:int64,n) (a:int64,m)` THEN
  REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  COND_CASES_TAC THEN MP_TAC(ISPEC `p:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

let S2N_KT_EX_ALL_NOWRAP = prove
 (`!(p:int64) n (R:(int64#num)list).
     ALL (\(a:int64,m:num). val a + m < 2 EXP 64) R /\
     EX (contained (p,n)) R
     ==> val p + n < 2 EXP 64`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; EX] THEN STRIP_TAC THENL
   [MP_TAC(ISPEC `h:int64#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int64`
      (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV)) THEN
    MATCH_MP_TAC S2N_KT_CONT_NOWRAP THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_KT_ALLOC_NOWRAP = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate) n.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\(a:int64,m:num). val a + m < 2 EXP 64) regions /\
     heap_repr h s /\ ~(FST(alloc h n) = word 0)
     ==> val(FST(alloc h n)) + n < 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `(alloc:H->num->int64#H) h n` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int64` (X_CHOOSE_THEN `h':H` ASSUME_TAC)) THEN
  UNDISCH_TAC `~(FST((alloc:H->num->int64#H) h n) = word 0)` THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "allocator_model"
        with Failure _ -> false)
    then MP_TAC(SPECL [`h:H`; `s:armstate`; `n:num`; `p:int64`; `h':H`]
                  (el 2 (CONJUNCTS(REWRITE_RULE[allocator_model] th))))
    else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_KT_EX_ALL_NOWRAP THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

(* invariant, in the forms that the invariant has them                       *)

let S2N_KT_NUMBL_EL = prove
 (`!(L:byte list) q. q < LENGTH L
        ==> (num_of_bytelist L DIV 2 EXP (8 * q)) MOD 256 = val(EL q L)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `q:num` num_CASES) THENL
   [REWRITE_TAC[num_of_bytelist; MULT_CLAUSES; EXP; DIV_1; EL; HD] THEN
    DISCH_TAC THEN REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH; LT_SUC; EL; TL; num_of_bytelist;
              ARITH_RULE `8 * SUC n = 8 + 8 * n`; EXP_ADD] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM DIV_DIV] THEN
  SUBGOAL_THEN `(val(h:byte) + 256 * num_of_bytelist t) DIV 2 EXP 8 =
                num_of_bytelist t` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT; ADD_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[]);;

let S2N_KT_MEM_NUL = prove
 (`!(a:int64) (nn:num) (d:num) (k:num) (s:armstate).
     read (memory :> bytes(a,nn)) s = d /\ k + 256 <= nn /\
     MEM (word 0:byte) (read (memory :> bytelist(word_add a (word k),256)) s)
     ==> ?q. q < 256 /\
             (s2n_elp_bytes_gcc13_O2 d k 256 DIV 2 EXP (8 * q)) MOD 256 = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `nn:num`; `d:num`; `k:num`; `256`; `s:armstate`]
    S2N_KT_BYTES_SUB2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `L = read (memory :> bytelist(word_add a (word k),256)) s:byte
    list`
  THEN
  MP_TAC(SPECL [`word_add a (word k):int64`; `L:byte list`; `256`;
                `s:armstate`] READ_BYTELIST_EQ_BYTES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "MEM" with _ -> false))
      THEN
  REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `s2n_elp_bytes_gcc13_O2 d k 256`
      then SUBST1_TAC th else NO_TAC) THEN
  MP_TAC(SPECL [`L:byte list`; `q:num`] S2N_KT_NUMBL_EL) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `word 0:byte` then SUBST1_TAC(SYM th) else NO_TAC) THEN
  REWRITE_TAC[VAL_WORD_0]);;

(* val of a 32-bit read *)

let S2N_KT_VAL32 = prove
 (`!(a:int64) (nn:num) (d:num) (k:num) (s:armstate).
     read (memory :> bytes(a,nn)) s = d /\ k + 4 <= nn
     ==> val(read (memory :> bytes32(word_add a (word k))) s) =
         s2n_elp_bytes_gcc13_O2 d k 4`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `nn:num`; `d:num`; `k:num`; `4`; `s:armstate`]
    S2N_KT_BYTES_SUB2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

let S2N_KT_READ64E = prove
 (`!(a:int64) (nn:num) (d:num) (k:num) (s:armstate).
     read (memory :> bytes(a,nn)) s = d /\ k + 8 <= nn
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 d k 8)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `nn:num`; `d:num`; `k:num`; `8`; `s:armstate`]
    S2N_KT_BYTES_SUB2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The entry state of the connection from the facts of the invariant.        *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_WORD0 = prove
 (`!x. x < 2 EXP 64 /\ word x:int64 = word 0 ==> x = 0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let s2n_kt_ef_k8 k =
  USE_THEN "z64" (MP_TAC o SPEC k) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
                                  FIRST_ASSUM ACCEPT_TAC];
                  ALL_TAC] THEN REWRITE_TAC[];;

let s2n_kt_ef_w8 k =
  USE_THEN "r64" (MP_TAC o SPEC k) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];;

let S2N_KT_ENTRY_FROM = prove
 (`!(conn:int64) (s:armstate) (c0e:num) (nc:num) (cp:num->int64)
    (cid:num->int16) (gs:int16 list) (c:bool).
   read (memory :> bytes(conn,4280)) s = c0e /\
   nc <= 4 /\
   read (memory :> bytes(word_add conn (word 83),3)) s = 0 /\
   s2n_elp_bytes_gcc13_O2 c0e 1412 1 <= 128 /\
   s2n_elp_bytes_gcc13_O2 c0e 2383 1 = 0 /\
   MEM (word 0:byte)
       (read (memory :> bytelist(word_add conn (word 2384),256)) s) /\
   S2N_KT_CURS nc cp cid gs c0e /\
   read (memory :> bytes64(word_add conn (word 648))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 656))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 664))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 672))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 752))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 768))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 776))) s = word 0 /\
   read (memory :> bytes64(word_add conn (word 856))) s = word 0 /\
   val(read (memory :> bytes32(word_add conn (word 4120))) s) =
   (if c then 0 else 2)
   ==> S2N_KT_ENTRY c0e nc cp cid gs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KT_ENTRY; S2N_KT_KEMZ] THEN
  SUBGOAL_THEN
   `!k. k + 8 <= 4280
        ==> read (memory :> bytes64(word_add conn (word k))) s =
            word(s2n_elp_bytes_gcc13_O2 c0e k 8)`
  (LABEL_TAC "r64") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `k:num`; `s:armstate`]
      S2N_KT_READ64E) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k + 8 <= 4280 /\
        read (memory :> bytes64(word_add conn (word k))) s = word 0
        ==> s2n_elp_bytes_gcc13_O2 c0e k 8 = 0`
  (LABEL_TAC "z64") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_WORD0 THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`c0e:num`; `k:num`; `8`] S2N_KT_BYTES_BOUND) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      USE_THEN "r64" (MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `83`; `3`; `s:armstate`]
      S2N_KT_BYTES_SUB2) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `2384`; `s:armstate`]
      S2N_KT_MEM_NUL) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]];
    FIRST_ASSUM ACCEPT_TAC;
    s2n_kt_ef_w8 `648`; s2n_kt_ef_w8 `656`;
    s2n_kt_ef_k8 `664`; s2n_kt_ef_k8 `672`; s2n_kt_ef_k8 `752`;
    s2n_kt_ef_k8 `768`; s2n_kt_ef_k8 `776`; s2n_kt_ef_k8 `856`;
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `4120`; `s:armstate`]
      S2N_KT_VAL32) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_CASES_TAC `c:bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tactics that unfold the invariant, and the scope of the hello.        *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_scalar_gh th =
  let c = concl th in
  is_eq c &&
  (let l,r = dest_eq c in
   is_var r && not(free_in r l) &&
   (match l with
      Comb(Comb(Const("read",_),_),sv) -> sv = `s:armstate`
    | _ -> false));;

let S2N_KT_GHNORM_TAC : tactic =
  fun (asl,w) ->
    let done_ = ref [] in
    let rec step (asl,w) =
      let eqs = filter (fun (_,th) -> s2n_kt_scalar_gh th) asl in
      let pend = filter (fun v -> not(mem v !done_))
                   (map (fun (_,th) -> rand(concl th)) eqs) in
      let ready (_,th) =
        let v = rand(concl th) in
        not(mem v !done_) &&
        forall (fun u -> u = v || not(mem u pend)) (frees(lhand(concl th))) in
      match filter ready eqs with
        [] -> ALL_TAC (asl,w)
      | (_,th)::_ ->
          let v = rand(concl th) in
          done_ := v :: !done_;
          (FIRST_X_ASSUM(fun t -> if concl t = concl th
                                  then SUBST_ALL_TAC t THEN ASSUME_TAC t
                                  else NO_TAC) THEN
           (fun g -> step g)) (asl,w) in
    step (asl,w);;

let S2N_KT_RESOLVE_CONN : tactic =
  FIRST_ASSUM(fun cth ->
    if concl cth = `~((conn:int64) = word 0)` then
      RULE_ASSUM_TAC(fun th ->
        match concl th with
          Comb(Comb(Const("==>",_),p),_) when p = concl cth -> MP th cth
        | _ -> th)
    else NO_TAC);;

(* the bytes of the message of handshake.io: the ghost l and body *)

let S2N_KT_BODY_EQ = prove
 (`!(bdata:int64) (rc:int32) (wc:int32) (bsize:int32) (body:byte list)
    (l:byte list) (s:armstate).
     read (memory :> bytelist(word_add bdata (word(val rc)),LENGTH body)) s =
     body /\
     wc = word(val rc + LENGTH body) /\
     val rc + LENGTH body <= val bsize /\
     LENGTH body < 2 EXP 24 /\
     read (memory :> bytelist(word_add bdata (word(val rc)),
                              val(word_sub wc rc))) s = l
     ==> l = body /\ LENGTH l = val(word_sub wc rc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub wc rc:int32) = LENGTH(body:byte list)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `word_sub wc rc:int32 = word(LENGTH(body:byte list))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `wc:int32`
                    then SUBST1_TAC th else NO_TAC) THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM WORD_VAL] THEN
      CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                          rand(concl th) = `l:byte list`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_KT_SCOPE2 = prove
 (`!P cfg ms (body:byte list) hv hr hsid hcs hcm hes hrest.
     s2n_get_client_hello_gcc13_O2 body =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     LENGTH body < 2 EXP 24 /\
     ~tls_exit_msg P cfg ms (tls_handshake (word 1:byte,body))
     ==> ?es. hes = SOME es /\ ~(tls_find_ext (word 43) es = NONE) /\
              tls_find_ext (word 42) es = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] hes)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`body:byte list`;
                  `ClientHello hv hr hsid hcs hcm hes`;
                  `hrest:byte list`] S2N_CHB_MSG_CH_HS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
        ASM_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[tls_ch_repair] THEN DISCH_TAC THEN
    UNDISCH_TAC `~tls_exit_msg P cfg ms (tls_handshake (word 1:byte,body))`
      THEN
    REWRITE_TAC[tls_exit_msg; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
      `ClientHello hv hr hsid hcs [word 0] hes`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tls_exit_ch; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `es:tls_exts` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] NONE)`
    THEN REWRITE_TAC[tls_ch_in_scope; tls_ch_ext; tls_ch_versions;
                     tls_ext_supported_versions; tls_opt_decode; tls_opt_mem];
    EXISTS_TAC `es:tls_exts` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
      `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] (SOME es))` THEN
    REWRITE_TAC[tls_ch_in_scope; tls_ch_ext; tls_ch_versions;
                tls_ext_early_data; tls_ext_supported_versions] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `tls_opt_mem (word 0x0304:int16)
       (tls_opt_decode tls_get_supported_versions_client
          (tls_find_ext (word 43) es))` THEN
    ASM_REWRITE_TAC[tls_opt_decode; tls_opt_mem]]);;

let S2N_KT_MD_BOUND = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate) nn.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\(a:int64,m:num). val a + m < 2 EXP 64) regions /\
     heap_repr h s /\ nn < 2 EXP 32
     ==> val(FST(alloc h nn)) + nn < 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `FST((alloc:H->num->int64#H) h nn) = word 0` THENL
   [ASM_REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2 EXP 32` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_KT_ALLOC_NOWRAP THEN
    MAP_EVERY EXISTS_TAC
     [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `free:H->int64->H`; `s:armstate`] THEN
    ASM_REWRITE_TAC[]]);;

let s2n_kt_imp_from a = fun th ->
  match concl th with
    Comb(Comb(Const("==>",_),p),q) when p = a -> free_in `fle:byte` q
  | _ -> false;;

let s2n_kt_chs_nil =
  `FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello)
          (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = []`;;

(* the ClientHellos of the trace: none, or the trace has a HelloRetry-      *)
(* Request and one hello (the machine can only be at its start in these     *)
(* two cases)                                                                *)

let S2N_KT_CHS_FACT : tactic =
  FIRST_ASSUM(fun fl ->
    if concl fl = `tls_g_fl g = []`
    then RULE_ASSUM_TAC(REWRITE_RULE[fl; APPEND_NIL]) else NO_TAC) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `tls_g_ri g`; `tls_g_ro g`; `tls_g_R g`; `tls_g_rest g`;
                `tls_g_S g`; `tls_handshake (word 1:byte,body)`; `F`]
               S2N_HSL_CH_NEXT_CHS2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC;;

(* the three fields of the connection that the entry of the first or the    *)
(* second hello leaves clean: the bitmap of the extensions received and the *)
(* curve of the client with its key                                         *)

let S2N_KT_FRESH_TAC : tactic =
  FIRST_ASSUM(fun d ->
    if is_disj(concl d) && lhand(concl d) = s2n_kt_chs_nil then
      DISJ_CASES_THEN2
        (fun e ->
          FIRST_X_ASSUM(fun th ->
            if s2n_kt_imp_from (concl e) th then MP_TAC(MP th e)
            else NO_TAC) THEN
          REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
          CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[])
        (fun hr ->
          FIRST_X_ASSUM(fun th ->
            if s2n_kt_imp_from (concl hr) th then MP_TAC(MP th hr)
            else NO_TAC) THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[]) d
    else NO_TAC);;

(* expand the assumptions ALL (\off. read .. (word_add conn (word off)) .. =
  *)
(* word 0) [..] into one fact for each offset                                *)

let S2N_KT_EXPAND_ALL_TAC : tactic = fun (asl,w) ->
  let is_off_all th =
    match concl th with
      Comb(Comb(Const("ALL",_),Abs(v,_)),_) -> fst(dest_var v) = "off"
    | _ -> false in
  let ths = filter is_off_all (map snd asl) in
  let news = flat(map (fun th ->
    CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV) (REWRITE_RULE[ALL] th))) ths) in
  MAP_EVERY ASSUME_TAC news (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The stages of the instance lemmas.                                        *)
(* ------------------------------------------------------------------------- *)

(* the stages of the instance proofs, as values *)

let s2n_kt_find_asm asl p = snd(find (fun (_,th) -> p (concl th)) asl);;
let s2n_kt_head_is n c = try fst(dest_const(fst(strip_comb c))) = n with _ ->
  false;;

let s2n_kt_pure_tac : tactic = fun (asl,w) ->
  let parsed = s2n_kt_find_asm asl (s2n_kt_head_is "S2N_CHV2_PARSED") in
  let pargs = snd(strip_comb(concl parsed)) in
  let c0e = el 0 pargs and c0 = el 1 pargs and md = el 2 pargs
  and nn = el 3 pargs and wc = el 4 pargs and fl8 = el 5 pargs
  and hello = el 6 pargs in
  let hargs = snd(strip_comb hello) in
  let hv = el 0 hargs and hr = el 1 hargs and hsid = el 2 hargs
  and hcs = el 3 hargs and hcm = el 4 hargs and hes = el 5 hargs in
  let cci_eq = s2n_kt_find_asm asl (fun c -> is_eq c && lhs c = `cci:num`) in
  let ccx_eq = s2n_kt_find_asm asl (fun c -> is_eq c && lhs c = `ccx:num`) in
  let (b,(_,x1)) = dest_cond (rhs(concl cci_eq)) in
  let v1 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
    x1))))))))
  in
  let v2 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
             (rhs(concl ccx_eq))))))))))
  in
  let dl = `\j. S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO (l:byte
    list)))
                 ((iana:num->int16) j)` in
  let th = SPECL [`pc:num`; `s:armstate`; `n:num`; `arr:int64`;
                  `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
                  `minv:num->int16`; dl; c0e; c0; `cci:num`; `ccx:num`; md;
                  `l:byte list`; wc; fl8; hv; hr; hsid; hcs; hcm; hes;
                  `hrest:byte list`; `ecnt:byte`; `ecv:num->int64`;
                  `eids:num->int16`; b; v1; v2; nn] S2N_KT_HYP_PURE2 in
  MP_TAC th (asl,w);;

let s2n_kt_hyp_dl =
  `\j. S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO (l:byte list)))
       ((iana:num->int16) j)`;;

(* from the invariant to the unfolded assumptions, with the facts of the     *)
(* entry state that the closure uses                                         *)

let s2n_kt_st_prefix =
 ["intro", REPEAT GEN_TAC THEN
    DISCH_THEN(fun ante ->
      STRIP_ASSUME_TAC(MATCH_MP (SPEC_ALL(S2N_HSL_CH_KT_FACTS())) ante) THEN
      STRIP_ASSUME_TAC(MATCH_MP (SPEC_ALL(S2N_KT_INST_GAPS())) ante) THEN
      MP_TAC ante);
  "unfold", REWRITE_TAC[S2N_HSL_CH_INV; s2n_srv_env_hyp; s2n_srv_env_lib;
              s2n_srv_env_stack; s2n_srv_inv_pend_in; s2n_srv_mem_in;
              s2n_srv_int_core; s2n_int_fresh; s2n_int_misc; s2n_cfg_ok;
              s2n_srv_io_body; LET_DEF; LET_END_DEF];
  "split", DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);
  "norm", RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN S2N_KT_RESOLVE_CONN
    THEN
          RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
          S2N_KT_GHNORM_TAC;
  "body", MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`; `bsize:int32`;
                        `body:byte list`; `l:byte list`; `s:armstate`]
                       S2N_KT_BODY_EQ) THEN
          ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                          ALL_TAC] THEN
          STRIP_TAC;
  "md", SUBGOAL_THEN
     `val(FST((alloc:H->num->int64#H) h (val(word_sub (wc:int32) rc)))) +
      val(word_sub wc rc) < 2 EXP 64` ASSUME_TAC THENL
     [MP_TAC(SPECL [`regions0:(int64#num)list`; `align:num`;
                    `heap_repr0:H->armstate->bool`;
                    `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
                    `free:H->int64->H`; `h:H`; `s:armstate`;
                    `val(word_sub (wc:int32) rc)`] S2N_KT_MD_BOUND) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          MP_TAC(ISPEC `word_sub (wc:int32) rc` VAL_BOUND) THEN
          REWRITE_TAC[DIMINDEX_32]];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC];
  "chs", S2N_KT_CHS_FACT;
  "fresh", SUBGOAL_THEN
     `read (memory :> bytes(word_add conn (word 83),3)) s = 0 /\
      read (memory :> bytes64(word_add conn (word 648))) s = word 0 /\
      read (memory :> bytes64(word_add conn (word 656))) s = word 0`
     (LABEL_TAC "fresh") THENL [S2N_KT_FRESH_TAC; ALL_TAC]];;

let s2n_kt_st_core =
 ["kemx", S2N_KT_EXPAND_ALL_TAC;
  "scope", SUBGOAL_THEN
     `?es. hes = SOME es /\ ~(tls_find_ext (word 43) es = NONE) /\
           tls_find_ext (word 42) es = NONE` (LABEL_TAC "scope") THENL
     [MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`;
                    `tls_ev_msgs (tls_g_tr g)`; `body:byte list`;
                    `hv:int16`; `hr:byte list`; `hsid:byte list`;
                    `hcs:int16 list`; `hcm:byte list`;
                    `hes:tls_exts option`; `hrest:byte list`] S2N_KT_SCOPE2)
                      THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM(fun lb -> if concl lb = `(l:byte list) = body` then
            FIRST_ASSUM(fun dec ->
              if concl dec = `s2n_get_client_hello_gcc13_O2 (l:byte list) =
                SOME(ClientHello hv hr hsid hcs hcm hes,hrest)`
              then ACCEPT_TAC(REWRITE_RULE[lb] dec) else NO_TAC)
          else NO_TAC);
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC];
  "entry", SUBGOAL_THEN
     `S2N_KT_ENTRY c0e (val(ecnt:byte)) ecv eids
        (S2N_KT_GROUPS (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS
           (S2N_HSL_CH_HELLO (l:byte list))) ((iana:num->int16) 1)))`
     (LABEL_TAC "entry") THENL
     [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `c0e:num`; `val(ecnt:byte)`;
                    `ecv:num->int64`; `eids:num->int16`;
                    `S2N_KT_GROUPS (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS
                       (S2N_HSL_CH_HELLO (l:byte list)))
                       ((iana:num->int16) 1))`;
                    `tls_ev_msgs (tls_g_tr g) = []`] S2N_KT_ENTRY_FROM) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM(fun imp ->
            if concl imp = `~((eccp:int64) = word 0) ==> val(ecnt:byte) <= 4`
            then
              FIRST_ASSUM(fun ne -> if concl ne = `~((eccp:int64) = word 0)`
                then
                                      ACCEPT_TAC(MP imp ne) else NO_TAC)
            else NO_TAC);
          USE_THEN "fresh" (fun th -> ACCEPT_TAC(el 0 (CONJUNCTS th)));
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "fresh" (fun th -> ACCEPT_TAC(el 1 (CONJUNCTS th)));
          USE_THEN "fresh" (fun th -> ACCEPT_TAC(el 2 (CONJUNCTS th)));
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC];
  "ptsubst", FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      rhs(concl th) = `s2n_elp_bytes_gcc13_O2 ccx 2808 704`))];;

let s2n_kt_ants_tac =
  ANTS_TAC THENL
    [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     REPEAT CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       MP_TAC(ISPEC `read (memory :> bytes8 (word (pc + 1048896))) s`
         VAL_BOUND) THEN
       FIRST_ASSUM(fun th ->
         if concl th = `val (read (memory :> bytes8 (word (pc + 1048896))) s)
           = n`
         then REWRITE_TAC[th] else NO_TAC) THEN
       REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
         REWRITE_TAC[];
       X_GEN_TAC `j:num` THEN DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
         is_forall(concl th) && free_in `recvx:num->int64` (concl th))) THEN
       ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       X_GEN_TAC `j:num` THEN DISCH_TAC THEN
       FIRST_ASSUM(fun dec ->
         if concl dec = `s2n_get_client_hello_gcc13_O2 (l:byte list) =
              SOME(ClientHello hv hr hsid hcs hcm hes,hrest)`
         then MP_TAC(MATCH_MP S2N_HSL_CH_HELLO_SOME dec) else NO_TAC) THEN
       DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[S2N_HSL_CH_EXTS];
       USE_THEN "scope" ACCEPT_TAC;
       USE_THEN "entry" ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC];
     DISCH_THEN ACCEPT_TAC];;

(* the tactic of the lemma of the hypotheses HYP *)

let s2n_kt_hyp_intro2 =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `c0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC THEN DISCH_TAC;;

let s2n_kt_hyp_stages =
  s2n_kt_st_prefix @
  ["intro2", s2n_kt_hyp_intro2] @
  s2n_kt_st_core @
  ["pure", s2n_kt_pure_tac; "ants", s2n_kt_ants_tac];;

(* the tactic of the lemma of the closure facts *)

let s2n_kt_cl_intro2 =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `c0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC;;

let s2n_kt_cl_stages =
  s2n_kt_st_prefix @
  ["intro2", s2n_kt_cl_intro2] @
  s2n_kt_st_core @
  ["hyp", SUBGOAL_THEN
     `S2N_KT_HYP n iana resp minv
        (\j. S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO (l:byte list)))
               ((iana:num->int16) j))
        (s2n_elp_bytes_gcc13_O2 ccx 2808 704) ccx (val(ecnt:byte)) ecv eids`
      (LABEL_TAC "hyp") THENL
      [s2n_kt_pure_tac THEN s2n_kt_ants_tac; ALL_TAC];
   "closure",
     MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
       (SPECL [`mdr:num->int64->num->byte list->bool`;
               s2n_kt_hyp_dl; `ccx:num`; `m:num`; `n:num`;
               `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
               `s2n_elp_bytes_gcc13_O2 ccx 2808 704`; `ecnt:byte`;
               `ecv:num->int64`; `eids:num->int16`; `cvsz:num->byte`;
               `cvnid:num->int32`; `kv:num->int64->kex_obj option`;
               `pt:tls_ptf`] S2N_KT_CLOSURE)) THEN
     ANTS_TAC THENL [USE_THEN "hyp" ACCEPT_TAC; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o SPECL [`m':num`; `ccp:num`]) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     DISCH_THEN ACCEPT_TAC];;


(* ------------------------------------------------------------------------- *)
(* The instance lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INST_HYP =
  let th = prove(S2N_KT_INST_HYP_STMT,
                 EVERY (map snd s2n_kt_hyp_stages)) in
  fun () -> th;;

let S2N_KT_INST_CLOSURE =
  let th = prove(S2N_KT_INST_CLOSURE_STMT,
                 EVERY (map snd s2n_kt_cl_stages)) in
  fun () -> th;;
