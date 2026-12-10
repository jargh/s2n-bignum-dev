(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the lemmas of s2n_hsl_ch_parts_a_spec.ml (layer A of the post   *)
(* conversion of the handler of the ClientHello, package D3a). Each lemma is *)
(* proved by a forward derivation: the hypotheses of the statement are the   *)
(* facts of the chain, the derivation function turns them into the           *)
(* hypotheses of the layer B lemma of s2n_hsl_ch_parts_spec.ml of the same   *)
(* part (reads of the exit state through the pieces of the post of           *)
(* s2n_establish_session, then the numbers c0e, c0, cci, ccx, ccp and cn of  *)
(* the chain down to the entry state), and the layer B lemma is applied. The *)
(* theorems have the layer B lemmas that they use as hypotheses.             *)
(*                                                                           *)
(* The first sections are the toolbox: the equalities of reads of the        *)
(* connection that agree on the pieces S2N_HCP_GAPS, the reads of a number   *)
(* through the pieces S2N_CHV2_ES_KEEP, the bytes of the numbers of the      *)
(* chain through the splices of the three statements (the library of         *)
(* s2n_hsl_ch_kept_proof.ml), the fields of the decoded hello and its table  *)
(* of extensions, and the logic of the server name (the cases of the hello   *)
(* that has a host name in its server_name extension and of the hello that   *)
(* has not). The last section has the lemmas.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_a_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;


(* ------------------------------------------------------------------------- *)
(* The equalities of reads of the connection that agree on pieces, and the   *)
(* reads of numbers.                                                         *)
(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)
(* A sub-range of equal bytes, and the equalities of reads of a connection   *)
(* that agree on the pieces S2N_HCP_GAPS.                                    *)
(* ------------------------------------------------------------------------- *)

(* a sub-range of equal bytes *)
let S2N_HCPA_BYTES_SUB = prove
 (`!(c:int64) a b k l (s0:armstate) (s1:armstate).
     read (memory :> bytes(word_add c (word a),b)) s1 =
     read (memory :> bytes(word_add c (word a),b)) s0 /\
     a <= k /\ k + l <= a + b
     ==> read (memory :> bytes(word_add c (word k),l)) s1 =
         read (memory :> bytes(word_add c (word k),l)) s0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s:armstate.
      read (memory :> bytes(word_add c (word k),l)) s =
      (read (memory :> bytes(word_add c (word a),b)) s DIV
       2 EXP (8 * (k - a))) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `word_add (word_add c (word a)) (word (k - a)):int64 =
                word_add c (word k)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `a + (k - a) = k` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MIN (b - (k - a)) l = l` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_HCPA_AGREE_BYTES = prove
 (`!conn s0 s1 k l.
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k l
     ==> read (memory :> bytes(word_add conn (word k),l)) s1 =
         read (memory :> bytes(word_add conn (word k),l)) s0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HCP_AGREE; S2N_HCP_GAPEX; GSYM EX_MEM; GSYM ALL_MEM;
              EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCPA_BYTES_SUB THEN
  EXISTS_TAC `p1:num` THEN EXISTS_TAC `p2:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p1:num`; `p2:num`]) THEN ASM_REWRITE_TAC[]);;

(* dev2: widths and the AGREE rewriting *)

let S2N_HCPA_RB8 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 1 = MIN 1 1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HCPA_RB16 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 2 <= n
     ==> read (memory :> bytes16(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_16; ARITH_RULE `16 = 8 * 2`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 2 = MIN 2 2` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HCPA_RB32 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 4 <= n
     ==> read (memory :> bytes32(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 4 = MIN 4 4` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HCPA_RB64 = prove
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

(* bytesN a is the word of bytes(a,N/8) *)
let S2N_HCPA_BYTES_AS_WORD = prove
 (`(!(a:int64) s. read (memory :> bytes8 a) s =
                  word(read (memory :> bytes(a,1)) s)) /\
   (!(a:int64) s. read (memory :> bytes16 a) s =
                  word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s. read (memory :> bytes32 a) s =
                  word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MP_TAC(SPECL [`a:int64`; `1`; `read (memory :> bytes(a:int64,1)) s`;
                  `0`; `s:armstate`] S2N_HCPA_RB8);
    MP_TAC(SPECL [`a:int64`; `2`; `read (memory :> bytes(a:int64,2)) s`;
                  `0`; `s:armstate`] S2N_HCPA_RB16);
    MP_TAC(SPECL [`a:int64`; `4`; `read (memory :> bytes(a:int64,4)) s`;
                  `0`; `s:armstate`] S2N_HCPA_RB32);
    MP_TAC(SPECL [`a:int64`; `8`; `read (memory :> bytes(a:int64,8)) s`;
                  `0`; `s:armstate`] S2N_HCPA_RB64)] THEN
  REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; EXP; DIV_1; ARITH]);;

let S2N_HCPA_AGREE_WIDTH = prove
 (`(!conn s0 s1 k.
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k 1
     ==> read (memory :> bytes8 (word_add conn (word k))) s1 =
         read (memory :> bytes8 (word_add conn (word k))) s0) /\
   (!conn s0 s1 k.
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k 2
     ==> read (memory :> bytes16 (word_add conn (word k))) s1 =
         read (memory :> bytes16 (word_add conn (word k))) s0) /\
   (!conn s0 s1 k.
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k 4
     ==> read (memory :> bytes32 (word_add conn (word k))) s1 =
         read (memory :> bytes32 (word_add conn (word k))) s0) /\
   (!conn s0 s1 k.
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k 8
     ==> read (memory :> bytes64 (word_add conn (word k))) s1 =
         read (memory :> bytes64 (word_add conn (word k))) s0)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HCPA_AGREE_BYTES) THEN
  REWRITE_TAC[S2N_HCPA_BYTES_AS_WORD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* dev3: bytelist, the keep tactic *)

let S2N_HCPA_AGREE_BYTELIST = prove
 (`!conn s0 s1 k l.
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k l
     ==> read (memory :> bytelist(word_add conn (word k),l)) s1 =
         read (memory :> bytelist(word_add conn (word k),l)) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_HCPA_AGREE_BYTES) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the conversion that decides S2N_HCP_GAPEX k l for numerals *)
let s2n_hcpa_gapconv =
  REWRITE_CONV[S2N_HCP_GAPEX; S2N_HCP_GAPS; EX] THENC NUM_REDUCE_CONV THENC
  REWRITE_CONV[];;

let s2n_hcpa_width_lemmas = CONJUNCTS S2N_HCPA_AGREE_WIDTH;;

(* the equation read s1 = read s0 for a read of the connection that the
   agreement covers; fails if the field is touched *)
let s2n_hcpa_agree_eq (agr:thm) (t:term) : thm =
  let (conn,s0,s1) = match snd(strip_comb(concl agr)) with
      [a;b;c] -> (a,b,c) | _ -> failwith "agr" in
  match t with
    Comb(Comb(Const("read",_),
              Comb(Comb(Const(":>",_),Const("memory",_)),comp)),st)
      when st = s1 ->
      (match comp with
         Comb(Const(b,_),Comb(Comb(Const("word_add",_),c),
                              Comb(Const("word",_),kk)))
           when c = conn && is_numeral kk &&
                mem b ["bytes8";"bytes16";"bytes32";"bytes64"] ->
           let (i,w) = (match b with "bytes8" -> (0,1) | "bytes16" -> (1,2)
                                   | "bytes32" -> (2,4) | _ -> (3,8)) in
           let side = s2n_hcpa_gapconv
             (mk_comb(mk_comb(`S2N_HCP_GAPEX`,kk),mk_small_numeral w)) in
           MP (SPECL [conn;s0;s1;kk] (el i s2n_hcpa_width_lemmas))
              (CONJ agr (EQ_MP (SYM side) TRUTH))
       | Comb(Const(b,_),Comb(Comb(Const(",",_),
              Comb(Comb(Const("word_add",_),c),Comb(Const("word",_),kk))),ll))
           when c = conn && is_numeral kk && is_numeral ll &&
                mem b ["bytes";"bytelist"] ->
           let side = s2n_hcpa_gapconv
             (mk_comb(mk_comb(`S2N_HCP_GAPEX`,kk),ll)) in
           MP (SPECL [conn;s0;s1;kk;ll]
                (if b = "bytes" then S2N_HCPA_AGREE_BYTES
                 else S2N_HCPA_AGREE_BYTELIST))
              (CONJ agr (EQ_MP (SYM side) TRUTH))
       | _ -> failwith "no match")
  | _ -> failwith "no match";;

(* rewrite the goal with the equations of all the reads that agree *)
let S2N_HCPA_KEEP_TAC : tactic =
  fun (asl,w) ->
    let agr = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(rator(concl th))))) = "S2N_HCP_AGREE"
      with Failure _ -> false) asl) in
    let reads = setify(find_terms (fun t ->
      try ignore(s2n_hcpa_agree_eq agr t); true with Failure _ -> false) w) in
    let eqs = map (s2n_hcpa_agree_eq agr) reads in
    REWRITE_TAC eqs (asl,w);;

(* the toolbox: reading the writes of the three splices of cn *)

let S2N_HCPA_ELP_EQ = prove
 (`!x k l. S2N_HCK_ELP x k l = s2n_elp_bytes_gcc13_O2 x k l`,
  REWRITE_TAC[S2N_HCK_ELP; s2n_elp_bytes_gcc13_O2]);;

let S2N_HCPA_SPLICE_EQ = prove
 (`!(ws:(num#num#num)list) c k0 n.
     S2N_HCK_SPLICE c k0 n ws = s2n_prch_splice_gcc13_O2 c k0 n ws`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[S2N_HCK_SPLICE; s2n_prch_splice_gcc13_O2]);;

(* a number read at an offset through a window of it *)

let S2N_HCPA_NEST0 = prove
 (`!cn X q n k l.
     S2N_HCK_ELP cn q n = X /\ q <= k /\ k + l <= q + n
     ==> S2N_HCK_ELP cn k l = S2N_HCK_ELP X (k - q) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`cn:num`; `q:num`; `n:num`; `k:num`; `l:num`]
               S2N_HCK_ELP_SUB) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCPA_NEST = prove
 (`!cn X q n ofs k l.
     S2N_HCK_ELP cn q n = S2N_HCK_ELP X ofs n /\ q <= k /\ k + l <= q + n
     ==> S2N_HCK_ELP cn k l = S2N_HCK_ELP X (ofs + (k - q)) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`cn:num`; `q:num`; `n:num`; `k:num`; `l:num`]
               S2N_HCK_ELP_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`X:num`; `ofs:num`; `n:num`; `k - q:num`; `l:num`]
               S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

(* the three pieces of a splice of three writes *)

let S2N_HCPA_SPLICE3 = prove
 (`!c k0 n k1 l1 v1 k2 l2 v2 k3 l3 v3.
     k0 <= k1 /\ k1 + l1 <= k2 /\ k2 + l2 <= k3
     ==> S2N_HCK_ELP (S2N_HCK_SPLICE c k0 n [k1,l1,v1; k2,l2,v2; k3,l3,v3])
           (k1 - k0) l1 = v1 MOD 2 EXP (8 * l1) /\
         S2N_HCK_ELP (S2N_HCK_SPLICE c k0 n [k1,l1,v1; k2,l2,v2; k3,l3,v3])
           (k2 - k0) l2 = v2 MOD 2 EXP (8 * l2) /\
         S2N_HCK_ELP (S2N_HCK_SPLICE c k0 n [k1,l1,v1; k2,l2,v2; k3,l3,v3])
           (k3 - k0) l3 = v3 MOD 2 EXP (8 * l3)`,
  REPEAT STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[S2N_HCK_SPLICE_HIT];
    MP_TAC(SPECL [`c:num`; `k0:num`; `n:num`; `k1:num`; `l1:num`; `v1:num`;
                  `[k2,l2,v2; k3,l3,v3]:(num#num#num)list`; `k2 - k0:num`;
                  `l2:num`] S2N_HCK_SPLICE_HIGH) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(k2 - k0) - (k1 - k0) - l1 = k2 - (k1 + l1)`
      SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[S2N_HCK_SPLICE_HIT];
    MP_TAC(SPECL [`c:num`; `k0:num`; `n:num`; `k1:num`; `l1:num`; `v1:num`;
                  `[k2,l2,v2; k3,l3,v3]:(num#num#num)list`; `k3 - k0:num`;
                  `l3:num`] S2N_HCK_SPLICE_HIGH) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(k3 - k0) - (k1 - k0) - l1 = k3 - (k1 + l1)`
      SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`c:num`; `k1 + l1`; `n:num`; `k2:num`; `l2:num`; `v2:num`;
                  `[k3,l3,v3]:(num#num#num)list`; `k3 - (k1 + l1)`;
                  `l3:num`] S2N_HCK_SPLICE_HIGH) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `k3 - (k1 + l1) - (k2 - (k1 + l1)) - l2 = k3 - (k2 + l2)`
      SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[S2N_HCK_SPLICE_HIT]]);;

(* the writes of the first splice, in the bytes of cn *)

let S2N_HCPA_W1 = prove
 (`!(ccp:num) (cn:num) a1 b1 d1.
     S2N_HCK_ELP cn 4 900 =
     S2N_HCK_SPLICE (S2N_HCK_ELP ccp 4 900) 0 900
       [596,8,a1; 660,16,b1; 748,8,d1]
     ==> S2N_HCK_ELP cn 600 8 = a1 MOD 2 EXP 64 /\
         S2N_HCK_ELP cn 664 16 = b1 MOD 2 EXP 128 /\
         S2N_HCK_ELP cn 752 8 = d1 MOD 2 EXP 64`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`S2N_HCK_ELP ccp 4 900`; `0`; `900`; `596`; `8`; `a1:num`;
                `660`; `16`; `b1:num`; `748`; `8`; `d1:num`]
               S2N_HCPA_SPLICE3) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_0] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`cn:num`; `S2N_HCK_SPLICE (S2N_HCK_ELP ccp 4 900) 0 900
                    [596,8,a1; 660,16,b1; 748,8,d1]`; `4`; `900`; `600`; `8`]
           S2N_HCPA_NEST0);
    MP_TAC(SPECL [`cn:num`; `S2N_HCK_SPLICE (S2N_HCK_ELP ccp 4 900) 0 900
                    [596,8,a1; 660,16,b1; 748,8,d1]`; `4`; `900`; `664`; `16`]
           S2N_HCPA_NEST0);
    MP_TAC(SPECL [`cn:num`; `S2N_HCK_SPLICE (S2N_HCK_ELP ccp 4 900) 0 900
                    [596,8,a1; 660,16,b1; 748,8,d1]`; `4`; `900`; `752`; `8`]
           S2N_HCPA_NEST0)] THEN
  ANTS_TAC THEN
  TRY(ASM_REWRITE_TAC[] THEN ARITH_TAC THEN NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCPA_W2 = prove
 (`!(ccp:num) (cn:num) e1 f1 g1.
     S2N_HCK_ELP cn 1858 2422 =
     S2N_HCK_ELP (S2N_HCK_SPLICE (S2N_HCK_ELP ccp 912 3368) 0 3368
                   [1116,4,e1; 1148,4,f1; 3208,4,g1]) 946 2422
     ==> S2N_HCK_ELP cn 2028 4 = e1 MOD 2 EXP 32 /\
         S2N_HCK_ELP cn 2060 4 = f1 MOD 2 EXP 32 /\
         S2N_HCK_ELP cn 4120 4 = g1 MOD 2 EXP 32`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`S2N_HCK_ELP ccp 912 3368`; `0`; `3368`; `1116`; `4`;
                `e1:num`; `1148`; `4`; `f1:num`; `3208`; `4`; `g1:num`]
               S2N_HCPA_SPLICE3) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_0] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`cn:num`; `S2N_HCK_SPLICE (S2N_HCK_ELP ccp 912 3368) 0 3368
                    [1116,4,e1; 1148,4,f1; 3208,4,g1]`; `1858`; `2422`;
                  `946`; `2028`; `4`] S2N_HCPA_NEST);
    MP_TAC(SPECL [`cn:num`; `S2N_HCK_SPLICE (S2N_HCK_ELP ccp 912 3368) 0 3368
                    [1116,4,e1; 1148,4,f1; 3208,4,g1]`; `1858`; `2422`;
                  `946`; `2060`; `4`] S2N_HCPA_NEST);
    MP_TAC(SPECL [`cn:num`; `S2N_HCK_SPLICE (S2N_HCK_ELP ccp 912 3368) 0 3368
                    [1116,4,e1; 1148,4,f1; 3208,4,g1]`; `1858`; `2422`;
                  `946`; `4120`; `4`] S2N_HCPA_NEST)] THEN
  ANTS_TAC THEN
  TRY(ASM_REWRITE_TAC[] THEN ARITH_TAC THEN NO_TAC) THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV)) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* the reads of a number at the exit through the pieces of the post of ES *)

let S2N_HCPA_PIECES_ALL = prove
 (`!conn (cn:num) (s:armstate).
     S2N_CHV2_ES_PIECES conn cn s <=>
     ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s =
                  S2N_HCK_ELP cn k l) S2N_CHV2_ES_KEEP`,
  REWRITE_TAC[S2N_CHV2_ES_PIECES; S2N_HCPA_ELP_EQ]);;

let S2N_HCPA_PIECE_BYTES = prove
 (`!conn (cn:num) (s:armstate) k l.
     S2N_CHV2_ES_PIECES conn cn s /\
     EX (\(k0,l0). k0 <= k /\ k + l <= k0 + l0) S2N_CHV2_ES_KEEP
     ==> read (memory :> bytes(word_add conn (word k),l)) s =
         S2N_HCK_ELP cn k l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCPA_PIECES_ALL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S2N_CHV2_ES_KEEP`; `conn:int64`; `s:armstate`; `cn:num`;
                 `k:num`; `l:num`] S2N_HCK_READ_COV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCPA_PIECE_RD = prove
 (`(!conn (cn:num) (s:armstate) k.
     S2N_CHV2_ES_PIECES conn cn s /\
     EX (\(k0,l0). k0 <= k /\ k + 1 <= k0 + l0) S2N_CHV2_ES_KEEP
     ==> read (memory :> bytes8 (word_add conn (word k))) s =
         word(S2N_HCK_ELP cn k 1)) /\
   (!conn (cn:num) (s:armstate) k.
     S2N_CHV2_ES_PIECES conn cn s /\
     EX (\(k0,l0). k0 <= k /\ k + 2 <= k0 + l0) S2N_CHV2_ES_KEEP
     ==> read (memory :> bytes16 (word_add conn (word k))) s =
         word(S2N_HCK_ELP cn k 2)) /\
   (!conn (cn:num) (s:armstate) k.
     S2N_CHV2_ES_PIECES conn cn s /\
     EX (\(k0,l0). k0 <= k /\ k + 4 <= k0 + l0) S2N_CHV2_ES_KEEP
     ==> read (memory :> bytes32 (word_add conn (word k))) s =
         word(S2N_HCK_ELP cn k 4)) /\
   (!conn (cn:num) (s:armstate) k.
     S2N_CHV2_ES_PIECES conn cn s /\
     EX (\(k0,l0). k0 <= k /\ k + 8 <= k0 + l0) S2N_CHV2_ES_KEEP
     ==> read (memory :> bytes64 (word_add conn (word k))) s =
         word(S2N_HCK_ELP cn k 8))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP S2N_HCPA_PIECE_BYTES th)) THEN
  REWRITE_TAC[S2N_HCPA_BYTES_AS_WORD] THEN DISCH_THEN SUBST1_TAC THEN
  REFL_TAC);;

(* the reads of a number held in memory *)

let S2N_HCPA_NUM_RD = prove
 (`(!(a:int64) n (X:num) k s. read (memory :> bytes(a,n)) s = X /\ k + 1 <= n
     ==> read (memory :> bytes8 (word_add a (word k))) s =
         word(S2N_HCK_ELP X k 1)) /\
   (!(a:int64) n (X:num) k s. read (memory :> bytes(a,n)) s = X /\ k + 2 <= n
     ==> read (memory :> bytes16 (word_add a (word k))) s =
         word(S2N_HCK_ELP X k 2)) /\
   (!(a:int64) n (X:num) k s. read (memory :> bytes(a,n)) s = X /\ k + 4 <= n
     ==> read (memory :> bytes32 (word_add a (word k))) s =
         word(S2N_HCK_ELP X k 4)) /\
   (!(a:int64) n (X:num) k s. read (memory :> bytes(a,n)) s = X /\ k + 8 <= n
     ==> read (memory :> bytes64 (word_add a (word k))) s =
         word(S2N_HCK_ELP X k 8))`,
  let case w =
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:int64`; `n:num`; `X:num`; `k:num`; mk_small_numeral w;
                  `s:armstate`] S2N_HCK_READ_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    REWRITE_TAC[S2N_HCPA_BYTES_AS_WORD] THEN ASM_REWRITE_TAC[] in
  REPEAT CONJ_TAC THENL [case 1; case 2; case 4; case 8]);;



(* ------------------------------------------------------------------------- *)
(* Fields of the first word, the type and the quic bit.                      *)
(* ------------------------------------------------------------------------- *)
(* the handshake type that the code computes for the scope *)

let S2N_HCPA_TYPE35 = prove
 (`!(htype:int32) (eds:int32).
     ~(eds = word 3)
     ==> s2n_conn_tls13_handshake_type_gcc13_O2 htype (word 0) eds (word 0)
           (word 0) F =
         word_or (word_and htype (word 176)) (word 35)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_conn_tls13_handshake_type_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_HCPA_AUTH0 = prove
 (`!(cov:byte) (ctype:int32) (fov:byte) (ftype:int32).
     (cov = word 0 \/ ctype = word 0) /\ ftype = word 0
     ==> s2n_client_auth_type_gcc13_O2 cov ctype fov ftype (word 0) =
         word 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[s2n_client_auth_type_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[COND_CLAUSES] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[]; COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* the bits of a word on which two words agree through the mask of the      *)
(* callbacks                                                                *)

let S2N_HCPA_MASK_BIT = prove
 (`!(x:int32) (y:int32) i.
     i < 32 /\ bit i (word 4294897639:int32) /\
     word_and x (word 4294897639) = word_and y (word 4294897639)
     ==> (bit i x <=> bit i y)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `bit i:int32->bool`) THEN
  REWRITE_TAC[BIT_WORD_AND; DIMINDEX_32] THEN ASM_REWRITE_TAC[]);;

(* the writes of the name matching and of the key exchange to the flags *)

let S2N_HCPA_BIT_W32 = prove
 (`!i. i < 32 ==> ~(i = 5) ==> ~(bit i (word 32:int32))`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCPA_BIT_W8 = prove
 (`!i. i < 32 ==> ~(i = 3) ==> ~(bit i (word 8:int32))`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCPA_FNMC_W0_BIT = prove
 (`!sn mfound (w0:int32) win0 i.
     ~(i = 5) /\ i < 32
     ==> (bit i (S2N_CHV2_FNMC_W0 sn mfound w0 win0) <=> bit i w0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(bit i (word 32:int32))` ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_HCPA_BIT_W32]; ALL_TAC] THEN
  REWRITE_TAC[S2N_CHV2_FNMC_W0; LET_DEF; LET_END_DEF] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BIT_WORD_OR; DIMINDEX_32]);;

(* agreement of two numbers on a piece of a list of pieces *)

let S2N_HCPA_EQ_PIECE = prove
 (`!x y R k l.
     S2N_HCK_EQ x y R /\
     EX (\(k0,l0). k0 <= k /\ k + l <= k0 + l0) R
     ==> S2N_HCK_ELP x k l = S2N_HCK_ELP y k l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\(k:num,l:num). S2N_HCK_ELP x k l = S2N_HCK_ELP y k l`;
                 `\(k0:num,l0:num). k0 <= k /\ k + l <= k0 + l0`;
                 `R:(num#num)list`] S2N_HCK_ALL_EX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num#num` MP_TAC) THEN
  SPEC_TAC(`r:num#num`,`r:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k0:num`; `l0:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `y:num`; `k0:num`; `l0:num`; `k:num`; `l:num`]
               S2N_HCK_EQ_SUB) THEN
  ASM_REWRITE_TAC[]);;

(* the keeps of the callbacks *)

let S2N_HCPA_KEEPS_EQ = prove
 (`!ccx ccp. s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp
     ==> S2N_HCK_EQ ccp ccx S2N_CHV2_KEEPS_LIST`,
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; S2N_HCK_EQ; GSYM S2N_HCPA_ELP_EQ]);;

let S2N_HCPA_PARSE_EQ = prove
 (`!c0 c0e.
     ALL (\(k,l). S2N_HCK_ELP c0 k l = S2N_HCK_ELP c0e k l)
         S2N_CHV2_PARSE_KEEP
     ==> S2N_HCK_EQ c0 c0e S2N_CHV2_PARSE_KEEP`,
  REWRITE_TAC[S2N_HCK_EQ]);;

(* a field of the contents after the two stores of the parse that the parse *)
(* and the stores leave as they were                                         *)

let S2N_HCPA_CCX_C0E = prove
 (`!c0e c0 cci ccx v u k l.
     S2N_HCK_EQ c0 c0e S2N_CHV2_PARSE_KEEP /\
     (cci = c0 \/ cci = S2N_HCK_SPLICE c0 0 4280 [162,2,v]) /\
     ccx = S2N_HCK_SPLICE cci 0 4280 [600,8,u] /\
     EX (\(k0,l0). k0 <= k /\ k + l <= k0 + l0) S2N_CHV2_PARSE_KEEP /\
     (k + l <= 162 \/ 164 <= k) /\ (k + l <= 600 \/ 608 <= k) /\
     k + l <= 4280
     ==> S2N_HCK_ELP ccx k l = S2N_HCK_ELP c0e k l`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> try lhs(concl th) = `ccx:num` with _ -> false)) THEN
  MP_TAC(SPECL [`[600,8,u]:(num#num#num)list`; `cci:num`; `4280`; `k:num`;
                `l:num`] S2N_HCK_SPLICE_OUT0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `S2N_HCK_ELP cci k l = S2N_HCK_ELP c0 k l` SUBST1_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
      check (fun th -> is_disj(concl th) &&
                       can (find_term (fun t -> t = `cci:num`)) (concl th)))
                         THENL
     [REFL_TAC;
      MP_TAC(SPECL [`[162,2,v]:(num#num#num)list`; `c0:num`; `4280`;
                    `k:num`; `l:num`] S2N_HCK_SPLICE_OUT0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_HCPA_EQ_PIECE THEN EXISTS_TAC `S2N_CHV2_PARSE_KEEP` THEN
  ASM_REWRITE_TAC[]);;

(* the early data state after the callbacks and the processing *)

let S2N_HCPA_EDS2 = prove
 (`!(eds2:int32) (eds:int32) kd g1 (cn:num).
     eds2 = word 2 /\
     g1 = val (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
               then (if eds2 = word 1 then word 4 else eds2) else eds2) /\
     S2N_HCK_ELP cn 4120 4 = g1 MOD 2 EXP 32 /\
     word(S2N_HCK_ELP cn 4120 4) = eds
     ==> eds = word 2`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `eds2:int32`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `g1:num`)) THEN
  FIRST_X_ASSUM(fun th ->
    if rand(concl th) = `eds:int32` then SUBST_ALL_TAC(SYM th)
    else failwith "no") THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[COND_CLAUSES; COND_ID] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* a word read back through its value *)

let S2N_HCPA_WORD_VAL_MOD32 = prove
 (`!(x:int32). word(val x MOD 2 EXP 32) = x`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MOD_LT; WORD_VAL]);;

(* a bit of the low bytes of a number is the bit of the number *)

let S2N_HCPA_BIT_LOW = prove
 (`!x i j. i < j
     ==> (ODD((x MOD 2 EXP j) DIV 2 EXP i) <=> ODD(x DIV 2 EXP i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m. j = i + SUC m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - i - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; EXP] THEN
  REWRITE_TAC[GSYM DIV_MOD] THEN
  REWRITE_TAC[ODD_MOD] THEN
  REWRITE_TAC[MOD_MOD]);;



(* ------------------------------------------------------------------------- *)
(* The reads through the chain: the pieces, the splices of the processing.   *)
(* ------------------------------------------------------------------------- *)
(* the entry of the list of the pieces that cover the field (k,n) *)
let s2n_hcpa_es_cover k n =
  let t = vsubst [mk_small_numeral k,`k:num`; mk_small_numeral n,`l:num`]
    `EX (\(k0,l0). k0 <= k /\ k + l <= k0 + l0) S2N_CHV2_ES_KEEP` in
  EQT_ELIM((REWRITE_CONV[S2N_CHV2_ES_KEEP; EX] THENC
            DEPTH_CONV GEN_BETA_CONV THENC NUM_REDUCE_CONV) t);;

(* the same for a list of pieces and a field, any list *)
let s2n_hcpa_cover_in lst k n =
  let t = vsubst [mk_small_numeral k,`k:num`; mk_small_numeral n,`l:num`;
                  lst,`R:(num#num)list`]
    `EX (\(k0,l0). k0 <= k /\ k + l <= k0 + l0) R` in
  EQT_ELIM((REWRITE_CONV[EX] THENC
            DEPTH_CONV GEN_BETA_CONV THENC NUM_REDUCE_CONV) t);;

(* the read of width w (in bytes) at the offset k of the connection at s1, *)
(* as the word of the bytes of cn                                           *)
let s2n_hcpa_pc_rd pcs w k =
  let (conn,cn,s1) = (match snd(strip_comb(concl pcs)) with
      [a;b;c] -> (a,b,c) | _ -> failwith "pcs") in
  let idx = (match w with 1 -> 0 | 2 -> 1 | 4 -> 2 | 8 -> 3
                        | _ -> failwith "width") in
  MP (SPECL [conn;cn;s1;mk_small_numeral k]
        (el idx (CONJUNCTS S2N_HCPA_PIECE_RD)))
     (CONJ pcs (s2n_hcpa_es_cover k w));;

(* the read of a number held in memory *)
let s2n_hcpa_num_rd (hd:thm) w k =
  let (a,n,x,s) = (match concl hd with
      Comb(Comb(Const("=",_),
        Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),
            Comb(Const("bytes",_),p))),s)),x)
      -> let (a,n) = dest_pair p in (a,n,x,s)
    | _ -> failwith "num_rd: shape") in
  let idx = (match w with 1 -> 0 | 2 -> 1 | 4 -> 2 | 8 -> 3
                        | _ -> failwith "width") in
  let side = EQT_ELIM(NUM_REDUCE_CONV
    (mk_comb(mk_comb(`(<=):num->num->bool`,
       mk_binop `+` (mk_small_numeral k) (mk_small_numeral w)),n))) in
  MP (SPECL [a;n;x;mk_small_numeral k;s]
        (el idx (CONJUNCTS S2N_HCPA_NUM_RD))) (CONJ hd side);;

(* word(ELP cn k w) = the entry read, through the pieces and the agreement *)
let s2n_hcpa_via pcs agr w k (ent:thm) =
  let rd = s2n_hcpa_pc_rd pcs w k in
  let ag = s2n_hcpa_agree_eq agr (lhs(concl rd)) in
  TRANS (SYM rd) (TRANS ag ent);;

(* a bit of the low byte read as a byte or as a 32-bit word *)

let S2N_HCPA_BIT_LOWBYTE = prove
 (`!(x:num) i. i < 8
     ==> (bit i (word(S2N_HCK_ELP x 0 1):byte) <=>
          bit i (word(S2N_HCK_ELP x 0 4):int32))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `i < 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_HCK_ELP; MULT_CLAUSES; EXP; DIV_1] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
  MP_TAC(SPECL [`x:num`; `i:num`; `8`] S2N_HCPA_BIT_LOW) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(SPECL [`x:num`; `i:num`; `32`] S2N_HCPA_BIT_LOW) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* the early data state that the code leaves when it is not 1 *)

let S2N_HCPA_AOR = prove
 (`!(eds:int32) async ok mode fl cfg cb e2.
     ~(eds = word 1)
     ==> s2n_early_data_aor_state_gcc13_O2 eds async ok mode fl cfg cb e2 =
         eds`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_early_data_aor_state_gcc13_O2] THEN
  ASM_REWRITE_TAC[]);;

(* the bit of a word x is that of the word of a number c when x = word c *)

(* the quic bit of the first word after the name matching and the flags      *)

let S2N_HCPA_QUIC_BIT = prove
 (`!(fl:int32) (flg1:int32) (flg6:int32) (flg:int32) (lst:bool) sn mfound
    win0 (x:num).
     fl = flg1 /\
     flg1 = (if lst then word_or flg6 (word 8) else flg6) /\
     flg6 = S2N_CHV2_FNMC_W0 sn mfound flg win0 /\
     word_and flg (word 4294897639) = word_and (word x:int32) (word 4294897639)
     ==> (bit 2 (word_zx fl:byte) <=> bit 2 (word x:int32))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `fl:int32`)) THEN
  SUBGOAL_THEN `bit 2 (flg6:int32) <=> bit 2 (flg:int32)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> try lhs(concl th) = `flg6:int32` with _ -> false)) THEN
    MATCH_MP_TAC S2N_HCPA_FNMC_W0_BIT THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `bit 2 (flg:int32) <=> bit 2 (word x:int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCPA_MASK_BIT THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[BIT_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(bit 2 (word 8:int32))` ASSUME_TAC THENL
   [MP_TAC(SPEC `2` S2N_HCPA_BIT_W8) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_8] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> try lhs(concl th) = `flg1:int32` with _ -> false)) THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BIT_WORD_OR; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCPA_COND_DISJ = prove
 (`!(h:int32) t0 c. h = (if c then word_or t0 (word 16) else t0)
     ==> h = t0 \/ h = word_or t0 (word 16)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[]);;

(* the bytes of cn that the three writes of the splices leave as they are *)

let S2N_HCPA_CN1 = prove
 (`!ccp cn a1 b1 d1 k l.
     S2N_HCK_ELP cn 4 900 =
     S2N_HCK_SPLICE (S2N_HCK_ELP ccp 4 900) 0 900
       [596,8,a1; 660,16,b1; 748,8,d1] /\
     4 <= k /\ k + l <= 904 /\ (k + l <= 600 \/ 608 <= k) /\
     (k + l <= 664 \/ 680 <= k) /\ (k + l <= 752 \/ 760 <= k)
     ==> S2N_HCK_ELP cn k l = S2N_HCK_ELP ccp k l`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`cn:num`; `ccp:num`; `4`; `900`;
                `[596,8,a1; 660,16,b1; 748,8,d1]:(num#num#num)list`;
                `k:num`; `l:num`] S2N_HCK_PIECE1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
    REPEAT CONJ_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCPA_CN2 = prove
 (`!ccp cn c2 e1 f1 g1 q ofs n k l.
     c2 = S2N_HCK_ELP ccp 912 3368 /\
     S2N_HCK_ELP cn q n =
     S2N_HCK_ELP (S2N_HCK_SPLICE c2 0 3368
                    [1116,4,e1; 1148,4,f1; 3208,4,g1]) ofs n /\
     912 + ofs = q /\ ofs + n <= 3368 /\ q <= k /\ k + l <= q + n /\
     (k + l <= 2028 \/ 2032 <= k) /\ (k + l <= 2060 \/ 2064 <= k) /\
     (k + l <= 4120 \/ 4124 <= k)
     ==> S2N_HCK_ELP cn k l = S2N_HCK_ELP ccp k l`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> try lhs(concl th) = `c2:num` with _ -> false)) THEN
  MP_TAC(SPECL [`cn:num`; `ccp:num`; `912`; `3368`; `q:num`; `n:num`;
                `ofs:num`;
                `[1116,4,e1; 1148,4,f1; 3208,4,g1]:(num#num#num)list`;
                `k:num`; `l:num`] S2N_HCK_PIECE2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
    REPEAT CONJ_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN ACCEPT_TAC]);;

(* the bytes of ccx that the parse and the stores of the processing leave *)

let S2N_HCPA_CCX_C0 = prove
 (`!c0 cci ccx v u k l.
     (cci = c0 \/ cci = S2N_HCK_SPLICE c0 0 4280 [162,2,v]) /\
     ccx = S2N_HCK_SPLICE cci 0 4280 [600,8,u] /\
     (k + l <= 162 \/ 164 <= k) /\ (k + l <= 600 \/ 608 <= k) /\
     k + l <= 4280
     ==> S2N_HCK_ELP ccx k l = S2N_HCK_ELP c0 k l`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> try lhs(concl th) = `ccx:num` with _ -> false)) THEN
  MP_TAC(SPECL [`[600,8,u]:(num#num#num)list`; `cci:num`; `4280`; `k:num`;
                `l:num`] S2N_HCK_SPLICE_OUT0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    check (fun th -> is_disj(concl th) &&
                     can (find_term (fun t -> t = `cci:num`)) (concl th)))
                       THENL
   [REFL_TAC;
    MP_TAC(SPECL [`[162,2,v]:(num#num#num)list`; `c0:num`; `4280`;
                  `k:num`; `l:num`] S2N_HCK_SPLICE_OUT0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC]]);;

(* the list of bytes of a region is the list of the number of its bytes *)

let S2N_HCPA_BYTELIST_NUM = prove
 (`!(a:int64) n (s:armstate).
     read (memory :> bytelist(a,n)) s =
     bytelist_of_num n (read (memory :> bytes(a,n)) s)`,
  SUBGOAL_THEN
   `!(l:byte list) (a:int64) n (s:armstate).
      read (memory :> bytelist(a,n)) s = l
      ==> l = bytelist_of_num n (read (memory :> bytes(a,n)) s)`
   (fun th -> REPEAT GEN_TAC THEN MATCH_MP_TAC th THEN REFL_TAC) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> try rand(concl th) = `n:num` with _ -> false)) THEN
  ASM_REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]);;

(* a NUL byte in the number gives a NUL in the list *)

let S2N_HCPA_NUL_MEM = prove
 (`!n x i. i < n /\ (x DIV 2 EXP (8 * i)) MOD 256 = 0
           ==> MEM (word 0:byte) (bytelist_of_num n x)`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[bytelist_of_num; MEM] THEN
  ASM_CASES_TAC `i = 0` THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `(x DIV 2 EXP (8 * 0)) MOD 256 = 0` THEN
    REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISJ2_TAC THEN
    SUBGOAL_THEN `?j. i = SUC j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `i - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x DIV 256`; `j:num`]) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `x DIV 2 EXP (8 * SUC j) = (x DIV 256) DIV 2 EXP (8 * j)`
      ASSUME_TAC THENL
     [REWRITE_TAC[DIV_DIV] THEN AP_TERM_TAC THEN
      REWRITE_TAC[ARITH_RULE `8 * SUC j = 8 + 8 * j`; EXP_ADD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_MESON_TAC[]]]);;

(* the zero number has zero bytes *)

let S2N_HCPA_ELP_ZERO = prove
 (`!k l. S2N_HCK_ELP 0 k l = 0`,
  REWRITE_TAC[S2N_HCK_ELP; DIV_0; MOD_0]);;

(* the masks of the first word *)

let S2N_HCPA_MASKM = prove
 (`!(x:int32) (y:int32).
     word_and x (word 4294897639) = word_and y (word 4294897639)
     ==> word_and x (word 3590021) = word_and y (word 3590021)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:int32. word_and z (word 3590021) =
              word_and (word_and z (word 4294897639)) (word 3590021)`
   (fun th -> ONCE_REWRITE_TAC[th] THEN ASM_REWRITE_TAC[]) THEN
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_HCPA_ORM = prove
 (`(!w:int32. word_and (word_or w (word 32)) (word 3590021) = word_and w (word
   3590021)) /\
   (!w:int32. word_and (word_or w (word 8)) (word 3590021) = word_and w (word
     3590021))`,
  CONJ_TAC THEN GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* the flags written by the name matching and the key exchange selection    *)
(* are outside the mask of the bits that the invariant reads                 *)

let S2N_HCPA_FLG1_M = prove
 (`!(flg1:int32) (flg6:int32) (flg:int32) (lst:bool) sn mfound win0.
     flg6 = S2N_CHV2_FNMC_W0 sn mfound flg win0 /\
     flg1 = (if lst then word_or flg6 (word 8) else flg6)
     ==> word_and flg1 (word 3590021) = word_and flg (word 3590021)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `word_and (flg6:int32) (word 3590021) = word_and (flg:int32)
    (word 3590021)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> try lhs(concl th) = `flg6:int32` with _ -> false)) THEN
    REWRITE_TAC[S2N_CHV2_FNMC_W0; LET_DEF; LET_END_DEF] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1 S2N_HCPA_ORM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> try lhs(concl th) = `flg1:int32` with _ -> false)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[CONJUNCT2 S2N_HCPA_ORM]);;

(* forward helpers over the chain theorems (the variables of the statements: *)
(* cn ccp ccx cci c0 c0e c1 c2 and the values of the writes)                *)

let s2n_hcpa_arith t = EQT_ELIM(NUM_REDUCE_CONV(parse_term t));;

(* ELP cn k l = ELP ccp k l for a field of the three ranges of the c2 splice *)
let s2n_hcpa_cn2_ccp (c2eq:thm) (cn2eq:thm) k l =
  let ar = s2n_hcpa_arith (Printf.sprintf
    "912 + 946 = 1858 /\\ 946 + 2422 <= 3368 /\\ 1858 <= %d /\\ %d + %d <= \
      1858 + 2422 /\\ (%d + %d <= 2028 \\/ 2032 <= %d) /\\ (%d + %d <= \
      2060 \\/ 2064 <= %d) /\\ (%d + %d <= 4120 \\/ 4124 <= %d)"
    k k l k l k k l k k l k) in
  let sp = SPECL [`ccp:num`;`cn:num`;`c2:num`;`e1:num`;`f1:num`;`g1:num`;
                  `1858`;`946`;`2422`;mk_small_numeral k;mk_small_numeral l]
                 S2N_HCPA_CN2 in
  MP sp (CONJ c2eq (CONJ cn2eq ar));;

(* ELP cn k l = ELP ccp k l for a field of the first splice *)
let s2n_hcpa_cn1_ccp (cn1eq:thm) k l =
  let ar = s2n_hcpa_arith (Printf.sprintf
    "4 <= %d /\\ %d + %d <= 904 /\\ (%d + %d <= 600 \\/ 608 <= %d) /\\ (%d + \
      %d <= 664 \\/ 680 <= %d) /\\ (%d + %d <= 752 \\/ 760 <= %d)"
    k k l k l k k l k k l k) in
  let sp = SPECL [`ccp:num`;`cn:num`;`a1:num`;`b1:num`;`d1:num`;
                  mk_small_numeral k;mk_small_numeral l] S2N_HCPA_CN1 in
  MP sp (CONJ cn1eq ar);;

(* the cover of a field by a list of pieces given by its definition *)
let s2n_hcpa_cover_def (def:thm) k n =
  let t = vsubst [mk_small_numeral k,`k:num`; mk_small_numeral n,`l:num`;
                  lhs(concl def),`R:(num#num)list`]
    `EX (\(k0,l0). k0 <= k /\ k + l <= k0 + l0) R` in
  EQT_ELIM((REWRITE_CONV[def; EX] THENC DEPTH_CONV GEN_BETA_CONV THENC
            NUM_REDUCE_CONV) t);;

(* ELP ccp k l = ELP ccx k l for a field of the pieces that the callbacks
   keep *)
let s2n_hcpa_ccp_ccx (kps:thm) k l =
  let eq = MATCH_MP S2N_HCPA_KEEPS_EQ kps in
  MP (SPECL [`ccp:num`;`ccx:num`;`S2N_CHV2_KEEPS_LIST`;
             mk_small_numeral k;mk_small_numeral l] S2N_HCPA_EQ_PIECE)
     (CONJ eq (s2n_hcpa_cover_def S2N_CHV2_KEEPS_LIST k l));;

(* ELP ccx k l = ELP c0e k l for a field kept by the parse and the stores *)
let s2n_hcpa_ccx_c0e (pk:thm) (cci:thm) (ccx:thm) k l =
  let pk_eq = MP (SPECL [`c0:num`;`c0e:num`] S2N_HCPA_PARSE_EQ) pk in
  let sp = SPECL [`c0e:num`;`c0:num`;`cci:num`;`ccx:num`;`v:num`;`u:num`;
                  mk_small_numeral k;mk_small_numeral l] S2N_HCPA_CCX_C0E in
  let ar = s2n_hcpa_arith (Printf.sprintf
    "(%d + %d <= 162 \\/ 164 <= %d) /\\ (%d + %d <= 600 \\/ 608 <= %d) /\\ %d \
      + %d <= 4280"
    k l k k l k k l) in
  MP sp (CONJ pk_eq (CONJ cci (CONJ ccx (CONJ
    (s2n_hcpa_cover_def S2N_CHV2_PARSE_KEEP k l) ar))));;

(* ELP ccx k l = ELP c0 k l for a field untouched by the stores *)
let s2n_hcpa_ccx_c0 (cci:thm) (ccx:thm) k l =
  let sp = SPECL [`c0:num`;`cci:num`;`ccx:num`;`v:num`;`u:num`;
                  mk_small_numeral k;mk_small_numeral l] S2N_HCPA_CCX_C0 in
  let ar = s2n_hcpa_arith (Printf.sprintf
    "(%d + %d <= 162 \\/ 164 <= %d) /\\ (%d + %d <= 600 \\/ 608 <= %d) /\\ %d \
      + %d <= 4280"
    k l k k l k k l) in
  MP sp (CONJ cci (CONJ ccx ar));;

(* the same helpers for a field whose length is a term (given a fact that   *)
(* bounds it): the arithmetic side conditions are proved by the caller      *)

let s2n_hcpa_cn1_ar k l =
  parse_term(Printf.sprintf
    "4 <= %s /\\ %s + %s <= 904 /\\ (%s + %s <= 600 \\/ 608 <= %s) /\\ (%s + \
      %s <= 664 \\/ 680 <= %s) /\\ (%s + %s <= 752 \\/ 760 <= %s)"
    k k l k l k k l k k l k);;

let s2n_hcpa_cn1_ccp_g (cn1eq:thm) k l (ar:thm) =
  let sp = SPECL [`ccp:num`;`cn:num`;`a1:num`;`b1:num`;`d1:num`;
                  parse_term k;parse_term l] S2N_HCPA_CN1 in
  MP sp (CONJ cn1eq ar);;

let s2n_hcpa_ccx_ar k l =
  parse_term(Printf.sprintf
    "(%s + %s <= 162 \\/ 164 <= %s) /\\ (%s + %s <= 600 \\/ 608 <= %s) /\\ %s \
      + %s <= 4280"
    k l k k l k k l);;

let s2n_hcpa_ccx_c0_g (cci:thm) (ccx:thm) k l (ar:thm) =
  let sp = SPECL [`c0:num`;`cci:num`;`ccx:num`;`v:num`;`u:num`;
                  parse_term k;parse_term l] S2N_HCPA_CCX_C0 in
  MP sp (CONJ cci (CONJ ccx ar));;

(* the length of the session id of a decoded hello *)
let S2N_HCPA_SID_LEN = prove
 (`!l v r sid cs m (e:tls_exts option) rest.
     s2n_get_client_hello_gcc13_O2 l = SOME(ClientHello v r sid cs m e,rest)
     ==> LENGTH sid <= 32`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `e:tls_exts option` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(MP_TAC o MATCH_MP S2N_CHB_HELLO_BYTES_NONE) THEN
    SIMP_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP S2N_CHB_HELLO_BYTES_SOME) THEN
    SIMP_TAC[]]);;

(* the conjuncts, in the forms of the proofs *)
let s2n_hcpa_chain_cs (chain:thm) =
  CONJUNCTS(REWRITE_RULE[S2N_HCPA_CHAIN; GSYM S2N_HCPA_ELP_EQ;
                         GSYM S2N_HCPA_SPLICE_EQ] chain);;

(* the chain bundle, destructured in the forms the helpers take *)
let s2n_hcpa_chain8 (chain:thm) =
  let [pk;cci;ccx;kps;c1eq;c2eq;cn1;cn2] = s2n_hcpa_chain_cs chain in
  (pk,cci,ccx,kps,c2eq,REWRITE_RULE[c1eq] cn1,cn2);;

let S2N_HCPA_NE21 = prove(`~(word 2:int32 = word 1)`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HCPA_NE23 = prove(`~(word 2:int32 = word 3)`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* the type after the two closure facts: the entry's or with the bit 16 *)
let S2N_HCPA_U_DISJ = prove
 (`!(htype:int32) (htype2:int32) (t0:int32) (c:bool).
     (htype2 = t0 \/ htype2 = word_or t0 (word 16)) /\
     htype = (if c then word_or htype2 (word 16) else htype2)
     ==> htype = t0 \/ htype = word_or t0 (word 16)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> try lhs(concl th) = `htype:int32` with _ -> false)) THEN
  COND_CASES_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_or (word_or t0 (word 16)) (word 16):int32 =
                word_or t0 (word 16)` (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC WORD_BLAST);;

(* a word read back from its value in the number of the closure fact *)
let S2N_HCPA_WORD_VAL = prove
 (`!(x:int32). word(val x) = x`, REWRITE_TAC[WORD_VAL]);;



(* ------------------------------------------------------------------------- *)
(* The server name: the pointers of the matches, the window of the lookup,   *)
(* the logic of the name.                                                    *)
(* ------------------------------------------------------------------------- *)
(* the decoder of the server name fails on the empty data *)

let S2N_HCPA_GETNAME_NIL = prove
 (`s2n_get_server_name_gcc13_O2 [] = NONE`,
  REWRITE_TAC[s2n_get_server_name_gcc13_O2; tls_get_uint; tls_get_bytes;
              LENGTH; tls_bind] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COND_CLAUSES; tls_bind]);;

let S2N_HCPA_GETNAME_NE = prove
 (`!d h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) ==> ~(d = [])`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `d:byte list = []` THEN
  ASM_REWRITE_TAC[S2N_HCPA_GETNAME_NIL; option_DISTINCT]);;

(* the eight pointers of the matches *)

let S2N_HCPA_FORALL8 = prove
 (`!(P:num->bool). (!k. k < 8 ==> P k) <=>
     (P 0 /\ P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7)`,
  GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[]);;

(* a low part below the modulus *)

let S2N_HCPA_MOD_LOW = prove
 (`!a b M. a < 256 ==> (a + 256 * b) MOD (256 * M) = a + 256 * (b MOD M)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `M = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; MOD_ZERO];
    MP_TAC(SPECL [`b:num`; `M:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `q = b DIV M` THEN ABBREV_TAC `r = b MOD M` THEN
    STRIP_TAC THEN
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> if lhand(concl th) = `b:num` then
        SUBST1_TAC th else failwith "no") THEN
      CONV_TAC NUM_RING;
      ASM_ARITH_TAC]]);;

(* the bytes of the number of a list are the number of the sublist *)

let S2N_HCPA_ELP_BYTELIST = prove
 (`!(v:byte list) k m. k + m <= LENGTH v
     ==> (num_of_bytelist v DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m) =
         num_of_bytelist (SUB_LIST(k,m) v)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; LE; ADD_EQ_0] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; MULT_CLAUSES; EXP;
                    DIV_0; MOD_0];
    REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH] THEN
    SUBGOAL_THEN `val(h:byte) < 256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THENL
     [STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THENL
       [REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; MULT_CLAUSES; EXP;
                    MOD_1];
        DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`]) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; MULT_CLAUSES; EXP;
                    DIV_1; ARITH_RULE `8 * SUC n = 8 + 8 * n`; EXP_ADD;
                    ADD_CLAUSES] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        MATCH_MP_TAC S2N_HCPA_MOD_LOW THEN ASM_REWRITE_TAC[]];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `m:num`]) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(val(h:byte) + 256 * num_of_bytelist t) DIV
                    2 EXP (8 * SUC n) = num_of_bytelist t DIV 2 EXP (8 * n)`
        SUBST1_TAC THENL
       [REWRITE_TAC[ARITH_RULE `8 * SUC n = 8 + 8 * n`; EXP_ADD;
                    GSYM DIV_DIV] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        ASM_SIMP_TAC[DIV_MULT_ADD; ARITH; DIV_LT; ADD_CLAUSES];
        REFL_TAC]]]);;

(* the 8-byte pointer of a value that is a list of 32 bytes *)

let S2N_HCPA_MAPPTR_ELP = prove
 (`!(v:byte list) t. LENGTH v = 32 /\ t < 4
     ==> word(S2N_HCK_ELP (num_of_bytelist v) (8 * t) 8):int64 =
         S2N_CHV2_MAPPTR v t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_MAPPTR; S2N_HCK_ELP] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_HCPA_ELP_BYTELIST THEN ASM_ARITH_TAC);;

(* the pointers read through the two splices of the window *)

let S2N_HCPA_ELP_MODK = prove
 (`!(K:num) k m n. k + m <= n
     ==> S2N_HCK_ELP (K MOD 2 EXP (8 * n)) k m = S2N_HCK_ELP K k m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCK_ELP] THEN
  ASM_SIMP_TAC[S2N_HCK_MOD_DIV]);;

let S2N_HCPA_W1_IN = prove
 (`!(c:num) (K:num) t. t < 4
     ==> S2N_HCK_ELP (S2N_HCK_SPLICE c 0 66 [0,32,K; 64,1,1]) (8 * t) 8 =
         S2N_HCK_ELP K (8 * t) 8`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`S2N_HCK_SPLICE c 0 66 [0,32,K; 64,1,1]`; `0`; `32`;
                `8 * t`; `8`] S2N_HCK_ELP_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c:num`; `0`; `66`; `0`; `32`; `K:num`;
                `[64,1,1]:(num#num#num)list`] S2N_HCK_SPLICE_HIT) THEN
  REWRITE_TAC[SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUB_0] THEN
  MP_TAC(SPECL [`K:num`; `8 * t`; `8`; `32`] S2N_HCPA_ELP_MODK) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC);;

let S2N_HCPA_W1_OUT = prove
 (`!(c:num) (K:num) t. 4 <= t /\ t < 8
     ==> S2N_HCK_ELP (S2N_HCK_SPLICE c 0 66 [0,32,K; 64,1,1]) (8 * t) 8 =
         S2N_HCK_ELP c (8 * t) 8`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCK_SPLICE_OUT0 THEN
  REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_HCPA_W2_OUT = prove
 (`!(c:num) (W:num) t. t < 4
     ==> S2N_HCK_ELP (S2N_HCK_SPLICE c 0 66 [32,32,W; 65,1,1]) (8 * t) 8 =
         S2N_HCK_ELP c (8 * t) 8`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCK_SPLICE_OUT0 THEN
  REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_HCPA_W2_IN = prove
 (`!(c:num) (W:num) t. 4 <= t /\ t < 8
     ==> S2N_HCK_ELP (S2N_HCK_SPLICE c 0 66 [32,32,W; 65,1,1]) (8 * t) 8 =
         S2N_HCK_ELP W (8 * (t - 4)) 8`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`S2N_HCK_SPLICE c 0 66 [32,32,W; 65,1,1]`; `32`; `32`;
                `8 * t`; `8`] S2N_HCK_ELP_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c:num`; `0`; `66`; `32`; `32`; `W:num`;
                `[65,1,1]:(num#num#num)list`] S2N_HCK_SPLICE_HIT) THEN
  REWRITE_TAC[SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `8 * t - 32 = 8 * (t - 4)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`W:num`; `8 * (t - 4)`; `8`; `32`] S2N_HCPA_ELP_MODK) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC);;

(* the pointers of the window after the lookup of the server name *)

let S2N_HCPA_WIN_B = prove
 (`!(mfound:byte list->bool) (mval:byte list->byte list) (win0:num)
    (dc:num->int64) (key:byte list) (t:num).
    t < 8 /\ mfound key /\
    (!k. mfound k ==> LENGTH(mval k) = 32) /\
    (!k t. mfound k /\ t < 4
           ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
               S2N_CHV2_MAPPTR (mval k) t = dc t) /\
    (word(S2N_HCK_ELP win0 (8 * t) 8):int64 = word 0 \/
     word(S2N_HCK_ELP win0 (8 * t) 8) = dc (t MOD 4))
    ==> (word(S2N_HCK_ELP (S2N_HCK_SPLICE win0 0 66
                  [0,32,num_of_bytelist (mval key); 64,1,1]) (8 * t) 8)
            :int64 = word 0 \/
         word(S2N_HCK_ELP (S2N_HCK_SPLICE win0 0 66
                  [0,32,num_of_bytelist (mval key); 64,1,1]) (8 * t) 8)
            :int64 = dc (t MOD 4))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `t < 4` THENL
   [SUBGOAL_THEN `LENGTH(mval(key:byte list):byte list) = 32` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_HCPA_W1_IN; S2N_HCPA_MAPPTR_ELP; MOD_LT] THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `4 <= t` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_HCPA_W1_OUT]]);;

let S2N_HCPA_WIN_C = prove
 (`!(mfound:byte list->bool) (mval:byte list->byte list) (w1:num)
    (dc:num->int64) (wk:byte list) (t:num).
    t < 8 /\ mfound wk /\
    (!k. mfound k ==> LENGTH(mval k) = 32) /\
    (!k t. mfound k /\ t < 4
           ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
               S2N_CHV2_MAPPTR (mval k) t = dc t) /\
    (word(S2N_HCK_ELP w1 (8 * t) 8):int64 = word 0 \/
     word(S2N_HCK_ELP w1 (8 * t) 8) = dc (t MOD 4))
    ==> (word(S2N_HCK_ELP (S2N_HCK_SPLICE w1 0 66
                  [32,32,num_of_bytelist (mval wk); 65,1,1]) (8 * t) 8)
            :int64 = word 0 \/
         word(S2N_HCK_ELP (S2N_HCK_SPLICE w1 0 66
                  [32,32,num_of_bytelist (mval wk); 65,1,1]) (8 * t) 8)
            :int64 = dc (t MOD 4))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `t < 4` THENL
   [ASM_SIMP_TAC[S2N_HCPA_W2_OUT];
    SUBGOAL_THEN `4 <= t` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(mval(wk:byte list):byte list) = 32` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `t MOD 4 = t - 4` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `t - 4 < 4` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_HCPA_W2_IN; S2N_HCPA_MAPPTR_ELP] THEN
    ASM_MESON_TAC[]]);;

let s2n_hcpa_ptr_str x =
  Printf.sprintf "(word(S2N_HCK_ELP %s (8 * (t:num)) 8):int64 = word 0 \\/ \
    word(S2N_HCK_ELP %s (8 * t) 8) = (dc:num->int64) (t MOD 4))" x x;;

let S2N_HCPA_WIN_PTR = prove
 (`!(sn:byte list) (mfound:byte list->bool) (mval:byte list->byte list)
    (win0:num) (dc:num->int64) (t:num).
    t < 8 /\
    (!k. mfound k ==> LENGTH(mval k) = 32) /\
    (!k t. mfound k /\ t < 4
           ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
               S2N_CHV2_MAPPTR (mval k) t = dc t) /\
    (word(S2N_HCK_ELP win0 (8 * t) 8):int64 = word 0 \/
     word(S2N_HCK_ELP win0 (8 * t) 8) = dc (t MOD 4))
    ==> (word(S2N_HCK_ELP (S2N_CHV2_FNMC_WIN sn mfound mval win0) (8 * t) 8)
           :int64 = word 0 \/
         word(S2N_HCK_ELP (S2N_CHV2_FNMC_WIN sn mfound mval win0) (8 * t) 8)
           :int64 = dc (t MOD 4))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_CHV2_FNMC_WIN; LET_DEF; LET_END_DEF;
              GSYM S2N_HCPA_SPLICE_EQ] THEN
  ABBREV_TAC `key = s2n_fnmc_key_gcc13_O2 (sn:byte list)` THEN
  ABBREV_TAC `wk = s2n_cwh_wildcard_gcc13_O2 (key:byte list)` THEN
  let w1 = "(S2N_HCK_SPLICE (win0:num) 0 66 [0,32,num_of_bytelist ((mval:byte \
    list->byte list) (key:byte list)); 64,1,1])" in
  let w2 x = Printf.sprintf "(S2N_HCK_SPLICE %s 0 66 [32,32,num_of_bytelist \
    ((mval:byte list->byte list) (wk:byte list)); 65,1,1])" x in
  SUBGOAL_THEN
    (parse_term("(mfound:byte list->bool) key ==> " ^ s2n_hcpa_ptr_str w1))
    ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`mfound:byte list->bool`; `mval:byte list->byte list`;
                  `win0:num`; `dc:num->int64`; `key:byte list`; `t:num`]
             S2N_HCPA_WIN_B) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (parse_term("(mfound:byte list->bool) wk ==> " ^ s2n_hcpa_ptr_str (w2
      "(win0:num)")))
    ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`mfound:byte list->bool`; `mval:byte list->byte list`;
                  `win0:num`; `dc:num->int64`; `wk:byte list`; `t:num`]
             S2N_HCPA_WIN_C) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (parse_term("(mfound:byte list->bool) key /\\ mfound wk ==> " ^
      s2n_hcpa_ptr_str (w2 w1)))
    ASSUME_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`mfound:byte list->bool`; `mval:byte list->byte list`;
                  parse_term w1; `dc:num->int64`; `wk:byte list`;
                  `t:num`] S2N_HCPA_WIN_C) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`mfound:byte list->bool`; `mval:byte list->byte list`;
                    `win0:num`; `dc:num->int64`; `key:byte list`; `t:num`]
               S2N_HCPA_WIN_B) THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]));;

(* the logic of the name, part 1: the byte of the entry is the first byte of *)
(* the first host name of the data of the extension of the new hello *)

let S2N_HCPA_SNI_NM0 = prove
 (`!(b0:byte) (chs0:bool) (ch:tls_client_hello)
    (mch:tls_client_hello option).
    (chs0 ==> b0 = word 0) /\
    (~chs0 ==> ~(b0 = word 0)
       ==> tls_opt_all
            (\chx. ?dx h r. tls_ch_ext chx (word 0) = SOME dx /\
                            s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                            ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h) mch) /\
    (!ch1 d2. mch = SOME ch1 /\ tls_ch_ext ch1 (word 0) = SOME d2 /\
              ~(d2 = [])
              ==> tls_ch_ext ch (word 0) = SOME d2)
    ==> ~(b0 = word 0)
        ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                     s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                     ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `mch:tls_client_hello option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:tls_client_hello` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(BETA_RULE o
    REWRITE_RULE[tls_opt_all; option_DISTINCT; option_INJ]) THENL
   [ASM_MESON_TAC[];
    SUBGOAL_THEN
     `?dx h r. tls_ch_ext c (word 0) = SOME dx /\
               s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
               ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h`
     MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `dx:byte list` (X_CHOOSE_THEN `h:byte list`
      (X_CHOOSE_THEN `r:byte list` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`dx:byte list`; `h:byte list`; `r:byte list`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(dx:byte list = [])` ASSUME_TAC THENL
     [MP_TAC(SPECL [`dx:byte list`; `h:byte list`; `r:byte list`]
        S2N_HCPA_GETNAME_NE) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

(* part 2: the byte at the exit, when the extension of the hello has a host *)
(* name (case A) and when it has not (case B)                              *)

let S2N_HCPA_SNI_CA = prove
 (`!(b0:byte) (b1:byte) (fx0:byte) (fw0:byte) (fx1:byte) (fw1:byte)
    (dd:byte list) (h:byte list) (r:byte list) (ch:tls_client_hello).
    (~(b0 = word 0)
     ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                  s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h) /\
    (b0 = word 0 ==> fx0 = word 0 /\ fw0 = word 0) /\
    s2n_get_server_name_gcc13_O2 dd = SOME(h,r) /\ ~(h = []) /\
    LENGTH h < 256 /\ tls_ch_ext ch (word 0) = SOME dd /\ b1 = HD h /\
    (b1 = word 0 ==> fx1 = fx0 /\ fw1 = fw0)
    ==> (b1 = word 0 ==> fx1 = word 0 /\ fw1 = word 0) /\
        (~(b1 = word 0)
         ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                      s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                      ~(h = []) /\ LENGTH h < 256 /\ b1 = HD h)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(b0:byte) = word 0` ASSUME_TAC THENL
     [ASM_CASES_TAC `(b0:byte) = word 0` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[option_INJ; PAIR_EQ];
      ASM_MESON_TAC[]];
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`dd:byte list`; `h:byte list`; `r:byte list`] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCPA_SNI_CB = prove
 (`!(b0:byte) (b1:byte) (fx0:byte) (fw0:byte) (fx1:byte) (fw1:byte)
    (ch:tls_client_hello).
    (~(b0 = word 0)
     ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                  s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h) /\
    (b0 = word 0 ==> fx0 = word 0 /\ fw0 = word 0) /\
    b1 = b0 /\ (b1 = word 0 ==> fx1 = fx0 /\ fw1 = fw0)
    ==> (b1 = word 0 ==> fx1 = word 0 /\ fw1 = word 0) /\
        (~(b1 = word 0)
         ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                      s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                      ~(h = []) /\ LENGTH h < 256 /\ b1 = HD h)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let [nm0; h2; e; h8] = CONJUNCTS th in
    let h8' = REWRITE_RULE[e] h8 in
    REWRITE_TAC[e] THEN CONJ_TAC THENL
     [DISCH_THEN(fun hb ->
        let a = MP h8' hb and b = MP h2 hb in
        ACCEPT_TAC (CONJ (TRANS (CONJUNCT1 a) (CONJUNCT1 b))
                         (TRANS (CONJUNCT2 a) (CONJUNCT2 b))));
      ACCEPT_TAC nm0]));;

let s2n_hcpa_sni_aterm =
  `pres /\ ?h r. s2n_get_server_name_gcc13_O2 dd = SOME(h,r) /\
                 ~(h = []) /\ LENGTH h < 256`;;

let S2N_HCPA_SNI_CORE = prove
 (`!(b0:byte) (b1:byte) (fx0:byte) (fw0:byte) (fx1:byte) (fw1:byte)
    (dd:byte list) (pres:bool) (ch:tls_client_hello).
    (~(b0 = word 0)
     ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                  s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256 /\ b0 = HD h) /\
    (b0 = word 0 ==> fx0 = word 0 /\ fw0 = word 0) /\
    ((pres /\ ?h r. s2n_get_server_name_gcc13_O2 dd = SOME(h,r) /\
                    ~(h = []) /\ LENGTH h < 256)
     ==> tls_ch_ext ch (word 0) = SOME dd) /\
    (!h r. pres /\ s2n_get_server_name_gcc13_O2 dd = SOME(h,r) /\
           ~(h = []) /\ LENGTH h < 256
           ==> b1 = HD h) /\
    (~(pres /\ ?h r. s2n_get_server_name_gcc13_O2 dd = SOME(h,r) /\
                     ~(h = []) /\ LENGTH h < 256)
     ==> b1 = b0) /\
    (b1 = word 0 ==> fx1 = fx0 /\ fw1 = fw0)
    ==> (b1 = word 0 ==> fx1 = word 0 /\ fw1 = word 0) /\
        (~(b1 = word 0)
         ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                      s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                      ~(h = []) /\ LENGTH h < 256 /\ b1 = HD h)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    (let [nm0; h2; h5; h6; h7; h8] = CONJUNCTS th in
     ASM_CASES_TAC s2n_hcpa_sni_aterm THENL
      [(let ath = ASSUME s2n_hcpa_sni_aterm in
        let pres_th = CONJUNCT1 ath in
        X_CHOOSE_THEN `h:byte list` (X_CHOOSE_THEN `r:byte list` (fun hh ->
          let [e1; e2; e3] = CONJUNCTS hh in
          let b1h = MP (SPECL [`h:byte list`; `r:byte list`] h6)
                       (CONJ pres_th hh) in
          let extdd = MP h5 ath in
          ACCEPT_TAC (MP (SPECL [`b0:byte`; `b1:byte`; `fx0:byte`;
            `fw0:byte`; `fx1:byte`; `fw1:byte`; `dd:byte list`;
            `h:byte list`; `r:byte list`; `ch:tls_client_hello`]
              S2N_HCPA_SNI_CA)
            (end_itlist CONJ [nm0; h2; e1; e2; e3; extdd; b1h; h8]))))
          (CONJUNCT2 ath));
       (let nota = ASSUME(mk_neg s2n_hcpa_sni_aterm) in
        ACCEPT_TAC (MP (SPECL [`b0:byte`; `b1:byte`; `fx0:byte`; `fw0:byte`;
            `fx1:byte`; `fw1:byte`; `ch:tls_client_hello`] S2N_HCPA_SNI_CB)
          (end_itlist CONJ [nm0; h2; MP h7 nota; h8])))])));;

(* the pointers of the matches at the exit and at the entry, as bytes of    *)
(* numbers                                                                   *)

let S2N_HCPA_PTR_S1 = prove
 (`!(conn:int64) (cn:num) (s1:armstate) (win2:num) (k:num).
     S2N_CHV2_ES_PIECES conn cn s1 /\ S2N_HCK_ELP cn 1440 66 = win2 /\ k < 8
     ==> s2n_sni_ptr conn k s1 = word(S2N_HCK_ELP win2 (8 * k) 8)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[s2n_sni_ptr] THEN
  MP_TAC(SPECL [`conn:int64`; `cn:num`; `s1:armstate`; `1440 + 8 * k`]
           (el 3 (CONJUNCTS S2N_HCPA_PIECE_RD))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_CHV2_ES_KEEP; EX] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`cn:num`; `1440`; `66`; `1440 + 8 * k`; `8`] S2N_HCK_ELP_SUB)
    THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(1440 + 8 * k) - 1440 = 8 * k` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCPA_PTR_S0 = prove
 (`!(conn:int64) (c0e:num) (s0:armstate) (k:num).
     read (memory :> bytes(conn,4280)) s0 = c0e /\ k < 8
     ==> s2n_sni_ptr conn k s0 =
         word(S2N_HCK_ELP (S2N_HCK_ELP c0e 1440 66) (8 * k) 8)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[s2n_sni_ptr] THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `1440 + 8 * k`;
                `s0:armstate`] (el 3 (CONJUNCTS S2N_HCPA_NUM_RD))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`c0e:num`; `1440`; `66`; `8 * k`; `8`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `1440 + 8 * k = 1440 + 8 * k` MP_TAC THENL
   [REFL_TAC; ALL_TAC] THEN
  DISCH_THEN(K ALL_TAC) THEN REFL_TAC);;

(* the bytes of the number of a list, in the form of ELP *)

let S2N_HCPA_ELP_BYTELIST2 = prove
 (`!(v:byte list) k m. k + m <= LENGTH v
     ==> S2N_HCK_ELP (num_of_bytelist v) k m =
         num_of_bytelist (SUB_LIST(k,m) v)`,
  REWRITE_TAC[S2N_HCK_ELP; S2N_HCPA_ELP_BYTELIST]);;

(* the first byte of the name: from a list of 256 bytes *)

let S2N_HCPA_SN_HD = prove
 (`!(sn:byte list) (x:num) (k:num).
     LENGTH sn = 256 /\ num_of_bytelist sn = S2N_HCK_ELP x k 256
     ==> HD sn = word(S2N_HCK_ELP x k 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `sn:byte list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
     (X_CHOOSE_THEN `h:byte` (X_CHOOSE_THEN `t:byte list` SUBST_ALL_TAC)))
       THENL
   [UNDISCH_TAC `LENGTH([]:byte list) = 256` THEN REWRITE_TAC[LENGTH] THEN
    ARITH_TAC;
    MP_TAC(SPECL [`CONS (h:byte) t`; `0`; `1`] S2N_HCPA_ELP_BYTELIST2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(fun hb ->
      if (try lhs(concl hb) = `num_of_bytelist (CONS (h:byte) t)` with _ ->
        false)
      then
        DISCH_THEN(fun a ->
          let a1 = REWRITE_RULE[hb] a in
          let sub1 = prove(`SUB_LIST(0,1) (CONS (h:byte) t) = [h]`,
            REWRITE_TAC[num_CONV `1`; SUB_LIST_CLAUSES]) in
          let a2 = REWRITE_RULE[sub1; num_of_bytelist;
                                MULT_CLAUSES; ADD_CLAUSES] a1 in
          let e = MP (SPECL [`x:num`; `k:num`; `256`; `0`; `1`]
            S2N_HCK_ELP_ELP)
                     (EQT_ELIM(NUM_REDUCE_CONV `0 + 1 <= 256`)) in
          let e' = REWRITE_RULE[ADD_CLAUSES] e in
          let a3 = REWRITE_RULE[e'] a2 in
          REWRITE_TAC[HD; a3; WORD_VAL])
      else failwith "no")]);;

(* the window of the lookup when the first byte of the name is NUL *)

let S2N_HCPA_WIN_ZERO = prove
 (`!(sn:byte list) (mfound:byte list->bool) (mval:byte list->byte list)
    (win0:num). HD sn = word 0
     ==> S2N_CHV2_FNMC_WIN sn mfound mval win0 = win0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_CHV2_FNMC_WIN; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

(* the data of an extension that the table has, as the decoded hello has it *)

let S2N_HCPA_EXTD_FIND = prove
 (`!(es:tls_exts) (t:int16). ~(tls_find_ext t es = NONE)
     ==> tls_find_ext t es = SOME(S2N_CHV2_EXTD (SOME es) t)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `tls_find_ext t (es:tls_exts)` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_CHV2_EXTD] THEN ASM_REWRITE_TAC[option_DISTINCT; option_INJ]
    THEN
  SUBGOAL_THEN `!(y:byte list). (@d. y = d) = y`
    (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN BETA_TAC THEN
  MATCH_ACCEPT_TAC EQ_SYM_EQ);;

(* the pointers of the matches at the exit *)

let S2N_HCPA_PTRS = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate) (c0e:num) (ccp:num) (cn:num)
    (win2:num) (sn:byte list) (mfound:byte list->bool)
    (mval:byte list->byte list) (dc:num->int64).
    S2N_CHV2_ES_PIECES conn cn s1 /\
    S2N_HCK_ELP cn 1440 66 = win2 /\
    win2 = S2N_CHV2_FNMC_WIN sn mfound mval (S2N_HCK_ELP ccp 1440 66) /\
    read (memory :> bytes(conn,4280)) s0 = c0e /\
    S2N_HCK_ELP ccp 1440 66 = S2N_HCK_ELP c0e 1440 66 /\
    (!k. mfound k ==> LENGTH (mval k) = 32) /\
    (!k t. mfound k /\ t < 4
           ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
               S2N_CHV2_MAPPTR (mval k) t = dc t) /\
    (!k. k < 8
         ==> s2n_sni_ptr conn k s0 = word 0 \/
             s2n_sni_ptr conn k s0 =
             read (memory :> bytes64
               (word_add (read (memory :> bytes64
                           (word_add conn (word 8))) s0)
                 (word(24 + 8 * (k MOD 4))))) s0) /\
    (!t. t < 4
         ==> read (memory :> bytes64
               (word_add (read (memory :> bytes64
                           (word_add conn (word 8))) s0)
                 (word(24 + 8 * t)))) s0 = dc t) /\
    (!t. t < 4
         ==> read (memory :> bytes64
               (word_add (read (memory :> bytes64
                           (word_add conn (word 8))) s0)
                 (word(24 + 8 * t)))) s1 = dc t) /\
    read (memory :> bytes64 (word_add conn (word 8))) s1 =
    read (memory :> bytes64 (word_add conn (word 8))) s0
    ==> !k. k < 8
            ==> s2n_sni_ptr conn k s1 = word 0 \/
                s2n_sni_ptr conn k s1 =
                read (memory :> bytes64
                  (word_add (read (memory :> bytes64
                              (word_add conn (word 8))) s1)
                    (word(24 + 8 * (k MOD 4))))) s1`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let [hps; hcn; hwin2; hc0e; hwin0; hlen; hptr; hent; hdc0; hdc1; hcfg] =
      CONJUNCTS th in
    X_GEN_TAC `k:num` THEN DISCH_THEN(fun hk ->
      let hmod = ARITH_RULE `k MOD 4 < 4` in
      let e0 = MP (SPECL [`conn:int64`; `c0e:num`; `s0:armstate`; `k:num`]
                     S2N_HCPA_PTR_S0) (CONJ hc0e hk) in
      let e0' = REWRITE_RULE[SYM hwin0] e0 in
      let dc0k = MP (SPEC `k MOD 4` hdc0) hmod in
      let ent = REWRITE_RULE[e0'; dc0k] (MP (SPEC `k:num` hent) hk) in
      let wp = MP (SPECL [`sn:byte list`; `mfound:byte list->bool`;
                          `mval:byte list->byte list`;
                          `S2N_HCK_ELP ccp 1440 66`; `dc:num->int64`;
                          `k:num`] S2N_HCPA_WIN_PTR)
                  (CONJ hk (CONJ hlen (CONJ hptr ent))) in
      let wp' = REWRITE_RULE[SYM hwin2] wp in
      let e1 = MP (SPECL [`conn:int64`; `cn:num`; `s1:armstate`;
                          `win2:num`; `k:num`] S2N_HCPA_PTR_S1)
                  (CONJ hps (CONJ hcn hk)) in
      let p1 = REWRITE_RULE[SYM e1] wp' in
      let dc1k = MP (SPEC `k MOD 4` hdc1) hmod in
      REWRITE_TAC[hcfg; dc1k] THEN ACCEPT_TAC p1)));;



(* ------------------------------------------------------------------------- *)
(* The derivations of the first lemmas: fields, bits of the first word,      *)
(* buffers, session id, output.                                              *)
(* ------------------------------------------------------------------------- *)
(* MISC *)
let s2n_hcpa_misc_derive (hs:thm list) : thm =
  let [mi;agr;nsh;chain;g1e;ed2a;ed2n;atom;es] = hs in
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let w2 = CONJUNCTS(MP (SPECL [`ccp:num`;`cn:num`;`e1:num`;`f1:num`;
                                `g1:num`] S2N_HCPA_W2)
                        (REWRITE_RULE[c2eq] cn2)) in
  let eds2eq = REWRITE_RULE[ed2n] (SYM ed2a) in
  let eds_eq = MP (SPECL [`eds2:int32`;`eds:int32`;`kd:num`;`g1:num`;
                          `cn:num`] S2N_HCPA_EDS2)
    (CONJ eds2eq (CONJ g1e (CONJ (el 2 w2) atom))) in
  let aor_i = GENL [`async:int64`;`ok:bool`;`mode:int32`;`fl:int32`;
                    `cfg:int64`;`cb:int64`;`e2:int32`]
    (MP (SPECL [`word 2:int32`;`async:int64`;`ok:bool`;`mode:int32`;
                `fl:int32`;`cfg:int64`;`cb:int64`;`e2:int32`] S2N_HCPA_AOR)
        S2N_HCPA_NE21) in
  let es' = REWRITE_RULE[eds_eq; aor_i] es in
  MP (SPECL [`conn:int64`;`ss:byte list`;`tr:tls_ev list`;`ri:tls_rec list`;
             `ro:tls_rec list`;`R:byte list`;`rest:byte list`;`S:byte list`;
             `inp:byte list`;`m:byte list`;`s0:armstate`;`s1:armstate`]
            S2N_HCP_INT_MISC)
     (CONJ mi (CONJ agr (CONJ nsh es')));;

(* FIELDS_IN *)
let s2n_hcpa_cfg_rd (cfb:thm) cfg w k =
  let nb = w / 8 in
  let sub = SPECL [cfg;`0`;`552`;mk_small_numeral k;mk_small_numeral nb;
                   `s0:armstate`;`s1:armstate`] S2N_HCPA_BYTES_SUB in
  let sub = REWRITE_RULE[WORD_ADD_0] sub in
  let ar = ARITH_RULE(parse_term(Printf.sprintf
     "0 <= %d /\\ %d + %d <= 0 + 552" k k nb)) in
  let bs = MP sub (CONJ cfb ar) in
  let a = if k = 0 then cfg
          else mk_comb(mk_comb(`word_add:int64->int64->int64`,cfg),
                       mk_comb(`word:num->int64`,mk_small_numeral k)) in
  let g = vsubst [a,`CFGA:int64`] (parse_term(Printf.sprintf
    "read (memory :> bytes%d CFGA) s1 = read (memory :> bytes%d CFGA) s0"
    w w)) in
  EQT_ELIM(REWRITE_CONV[S2N_HCPA_BYTES_AS_WORD; bs] g);;

let s2n_hcpa_fi_parts (hs:thm list) =
  let [ent;cok;fre;agr;shp;c0e;chain;e1e;h2a;h2d;g1e;ed2a;ed2n;
       fla;flb;fl6;fl1;wk;pcs;atm;cfb;sm;typ] = hs in
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let w2 = CONJUNCTS(MP (SPECL [`ccp:num`;`cn:num`;`e1:num`;`f1:num`;
                                `g1:num`] S2N_HCPA_W2)
                        (REWRITE_RULE[c2eq] cn2)) in
  let atoms = CONJUNCTS(REWRITE_RULE[S2N_CHV2_ES_ATOMS;
                                     GSYM S2N_HCPA_ELP_EQ] atm) in
  let by_rhs v = find (fun th -> try rand(concl th) = v with _ -> false)
                      atoms in
  let a_eds = by_rhs `eds:int32` and a_psk = by_rhs `psk:int64` in
  let a_mode = by_rhs `mode:int32` and a_cov = by_rhs `cov:byte` in
  let a_ctype = by_rhs `ctype:int32` and a_fl = by_rhs `fl:int32` in
  let a_cfg = by_rhs `cfg:int64` and a_htype = by_rhs `htype:int32` in
  let a_ftype = by_rhs `ftype:int32` and a_fflags = by_rhs `fflags:byte` in
  let a_av = find (fun th -> try lhs(concl th) =
    `word(S2N_HCK_ELP cn 163 1):byte` with _ -> false) atoms in
  let eds2eq = REWRITE_RULE[ed2n] (SYM ed2a) in
  let eds_eq = MP (SPECL [`eds2:int32`;`eds:int32`;`kd:num`;`g1:num`;
                          `cn:num`] S2N_HCPA_EDS2)
    (CONJ eds2eq (CONJ g1e (CONJ (el 2 w2) a_eds))) in
  let rd s k w = parse_term(Printf.sprintf
    "read (memory :> bytes%d (word_add conn (word %d))) %s" w k s) in
  let fre_c = CONJUNCTS(REWRITE_RULE[s2n_int_fresh; LET_DEF; LET_END_DEF]
                          fre) in
  let ent_c = CONJUNCTS(REWRITE_RULE[s2n_srv_fields_in; LET_DEF;
                                     LET_END_DEF] ent) in
  let cok_c = CONJUNCTS(REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF]
                          cok) in
  let find_lhs t cs = find (fun th -> try lhs(concl th) = t
                                      with _ -> false) cs in
  let psk0 = find_lhs (rd "s0" 1592 64) fre_c in
  let mode0 = find_lhs (rd "s0" 92 32) ent_c in
  let psk_eq = TRANS (SYM a_psk) (s2n_hcpa_via pcs agr 8 1592 psk0) in
  let mode_eq = TRANS (SYM a_mode) (s2n_hcpa_via pcs agr 4 92 mode0) in
  (* the configuration *)
  let cfg_eq = TRANS (SYM a_cfg)
    (s2n_hcpa_via pcs agr 8 8 (REFL (rd "s0" 8 64))) in
  let r232 = s2n_hcpa_cfg_rd cfb `cfg:int64` 32 232 in
  let r0 = s2n_hcpa_cfg_rd cfb `cfg:int64` 8 0 in
  let ftype0 = REWRITE_RULE[SYM cfg_eq]
    (find (fun th -> try lhs(concl th) =
       `read (memory :> bytes32 (word_add (read (memory :> bytes64 (word_add
         conn (word 8))) s0) (word 232))) s0`
       with _ -> false) cok_c) in
  let ftype_eq = TRANS (SYM a_ftype) (TRANS r232 ftype0) in
  let cov_eq = TRANS (SYM a_cov)
    (s2n_hcpa_via pcs agr 1 1616 (REFL (rd "s0" 1616 8))) in
  let ctype_eq = TRANS (SYM a_ctype)
    (s2n_hcpa_via pcs agr 4 1620 (REFL (rd "s0" 1620 32))) in
  let cov_ct0 = find (fun th -> is_disj(concl th) &&
    can (find_term (fun t -> t = rd "s0" 1616 8)) (concl th)) cok_c in
  let cov_ct = REWRITE_RULE[SYM cov_eq; SYM ctype_eq] cov_ct0 in
  let auth_eq = MP (SPECL [`cov:byte`;`ctype:int32`;`fov:byte`;
                           `ftype:int32`] S2N_HCPA_AUTH0)
                   (CONJ cov_ct ftype_eq) in
  (* the quic bit *)
  let q0 = find (fun th -> concl th =
    `~bit 2 (read (memory :> bytes8 (word_add conn (word 0))) s0)`) cok_c in
  let c0e_rd1 = s2n_hcpa_num_rd c0e 1 0 in
  let ccx_00 = s2n_hcpa_ccx_c0e pk cci ccx 0 4 in
  let kw' = REWRITE_RULE[S2N_CHV2_WORD_KEEP; ccx_00] wk in
  let quic_iff = MP (SPECL [`fl:int32`;`flg1:int32`;`flg6:int32`;
      `flg:int32`;`lst:bool`;`sn:byte list`;`mfound:byte list->bool`;
      `S2N_HCK_ELP ccp 1440 66`;`S2N_HCK_ELP c0e 0 4`] S2N_HCPA_QUIC_BIT)
    (CONJ (TRANS (SYM a_fl) flb) (CONJ fl1 (CONJ fl6 kw'))) in
  let q1 = REWRITE_RULE[MP (SPECL [`c0e:num`;`2`] S2N_HCPA_BIT_LOWBYTE)
             (EQT_ELIM(NUM_REDUCE_CONV `2 < 8`))] (REWRITE_RULE[c0e_rd1] q0) in
  let quic1 = EQ_MP (AP_TERM `(~):bool->bool` (SYM quic_iff)) q1 in
  let nq1 = find (fun th -> try concl th =
    `~bit 1 (read (memory :> bytes8 (word_add (read (memory :> bytes64
      (word_add conn (word 8))) s0) (word 0))) s0)`
    with _ -> false) cok_c in
  let nq1' = REWRITE_RULE[WORD_ADD_0; SYM cfg_eq] nq1 in
  let fflags_eq = TRANS (SYM a_fflags) r0 in
  let nfl = REWRITE_RULE[SYM fflags_eq] nq1' in
  (* the type *)
  let aor_i = GENL [`async:int64`;`ok:bool`;`mode:int32`;`fl:int32`;
                    `cfg:int64`;`cb:int64`;`e2:int32`]
    (MP (SPECL [`word 2:int32`;`async:int64`;`ok:bool`;`mode:int32`;
                `fl:int32`;`cfg:int64`;`cb:int64`;`e2:int32`] S2N_HCPA_AOR)
        S2N_HCPA_NE21) in
  let ty35 = MP (SPECL [`htype:int32`;`word 2:int32`] S2N_HCPA_TYPE35)
                S2N_HCPA_NE23 in
  let typ' = REWRITE_RULE[psk_eq; mode_eq; eds_eq; aor_i; auth_eq; quic1;
                          nfl; ty35] typ in
  (* the handshake type of the entry *)
  let htype_w = TRANS (SYM a_htype)
    (AP_TERM `word:num->int32` (el 0 w2)) in
  let htype_x = REWRITE_RULE[e1e; S2N_HCPA_WORD_VAL_MOD32] htype_w in
  let ccx_2028 = s2n_hcpa_ccx_c0e pk cci ccx 2028 4 in
  let n2028 = s2n_hcpa_num_rd c0e 4 2028 in
  let t0_of th = TRANS (AP_TERM `word:num->int32` th)
                       (SYM n2028) in
  let h2eq = SYM h2a in
  let d2 = DISJ_CASES h2d
    (DISJ1 (TRANS h2eq (t0_of (TRANS (ASSUME `S2N_HCK_ELP ccp 2028 4 =
      S2N_HCK_ELP ccx 2028 4`)
                                       ccx_2028)))
           `htype2 = word_or (read (memory :> bytes32 (word_add conn (word
             2028))) s0) (word 16)`)
    (DISJ2 `htype2 = read (memory :> bytes32 (word_add conn (word 2028))) s0`
           (TRANS h2eq
             (TRANS (AP_TERM `word:num->int32` (ASSUME `S2N_HCK_ELP ccp 2028 4
               = val(word_or (word(S2N_HCK_ELP ccx 2028 4):int32) (word 16))`))
               (TRANS (SPEC `word_or (word(S2N_HCK_ELP ccx 2028 4):int32) (word
                 16)` S2N_HCPA_WORD_VAL)
                      (AP_THM (AP_TERM `word_or:int32->int32->int32` (t0_of
                        ccx_2028)) `word 16:int32`))))) in
  let u_disj = MATCH_MP S2N_HCPA_U_DISJ (CONJ d2 htype_x) in
  let av_th = TRANS (s2n_hcpa_pc_rd pcs 1 163) a_av in
  (ent,agr,shp,sm,typ',u_disj,av_th);;

let s2n_hcpa_fi_derive (hs:thm list) : thm =
  let (ent,agr,shp,sm,typ',u_disj,av_th) = s2n_hcpa_fi_parts hs in
  let fi_b = SPECL [`conn:int64`;`tr:tls_ev list`;`htype:int32`;
                    `s0:armstate`;`s1:armstate`] S2N_HCP_FIELDS_IN in
  MP fi_b (CONJ ent (CONJ agr (CONJ shp (CONJ sm
    (CONJ typ' (CONJ u_disj av_th))))));;

(* FL_POS: the facts of FIELDS_IN (the first 23), the premise of the        *)
(* dispatch and the decode of the message                                    *)
let s2n_hcpa_flp_derive (hs:thm list) : thm =
  let n = length hs in
  let hs23 = map (fun i -> el i hs) (0 -- 22) in
  let mt = el 23 hs and msgch = el 24 hs in
  assert (n = 25);
  let (ent,agr,shp,sm,typ',u_disj,av_th) = s2n_hcpa_fi_parts hs23 in
  ignore av_th;
  let b = SPECL [`conn:int64`;`tr:tls_ev list`;`body:byte list`;
                 `ch:tls_client_hello`;`htype:int32`;`s0:armstate`;
                 `s1:armstate`] S2N_HCP_FL_POS in
  MP b (end_itlist CONJ [ent;agr;shp;mt;msgch;sm;typ';u_disj]);;

let s2n_hcpa_sub664 k =
  let sp = SPECL [`cn:num`;`664`;`16`;mk_small_numeral k;`8`] S2N_HCK_ELP_SUB
    in
  let ar = s2n_hcpa_arith (Printf.sprintf "664 <= %d /\\ %d + 8 <= 664 + 16" k
    k) in
  CONV_RULE(DEPTH_CONV NUM_SUB_CONV) (MP sp ar);;

let s2n_hcpa_off_th pcs k (zth:thm) =
  REWRITE_RULE[zth] (s2n_hcpa_pc_rd pcs 8 k);;

let s2n_hcpa_kem pcs cn1 k (atom:thm) (z:thm) =
  let c = s2n_hcpa_cn1_ccp cn1 k 8 in
  REWRITE_RULE[c; atom; z] (s2n_hcpa_pc_rd pcs 8 k);;

let s2n_hcpa_cfgt_derive (hs:thm list) : thm =
  let [cok;agr;c0e;chain;b1e;d1e;
       e_skg;e_skm;e_scv;e_ckg;e_ckm;e_ckc;
       z_skg;z_skm;z_scv;z_ckg;z_ckm;z_ckc;
       mfl;fla;flb;fl6;fl1;wk;pcs;es2056;apeq;nul] = hs in
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let rd s k w = parse_term(Printf.sprintf
    "read (memory :> bytes%d (word_add conn (word %d))) %s" w k s) in
  let cok_c = CONJUNCTS(REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF] cok) in
  (* the first word *)
  let r1 = REWRITE_RULE[WORD_ADD_0] (s2n_hcpa_pc_rd pcs 4 0) in
  let s1w = TRANS r1 flb in
  let s0w = REWRITE_RULE[WORD_ADD_0] (s2n_hcpa_num_rd c0e 4 0) in
  let ccx_00 = s2n_hcpa_ccx_c0e pk cci ccx 0 4 in
  let wk' = REWRITE_RULE[S2N_CHV2_WORD_KEEP; ccx_00] wk in
  let m1 = MATCH_MP S2N_HCPA_MASKM wk' in
  let win0 = last(snd(strip_comb(rhs(concl fl6)))) in
  let m2 = MP (SPECL [`flg1:int32`;`flg6:int32`;`flg:int32`;`lst:bool`;
                      `sn:byte list`;`mfound:byte list->bool`;win0]
                 S2N_HCPA_FLG1_M) (CONJ fl6 fl1) in
  let mask_t = `word_and (read (memory :> bytes32 conn) s1) (word 3590021) =
                word_and (read (memory :> bytes32 conn) s0) (word 3590021)` in
  let mask_th = EQT_ELIM(REWRITE_CONV[s1w; s0w; m2; m1] mask_t) in
  (* the flags byte *)
  let c2056 = s2n_hcpa_cn2_ccp c2eq cn2 2056 1 in
  let k2056 = s2n_hcpa_ccp_ccx kps 2056 1 in
  let x2056 = s2n_hcpa_ccx_c0e pk cci ccx 2056 1 in
  let n2056 = s2n_hcpa_num_rd c0e 1 2056 in
  let b2056 = REWRITE_RULE[c2056; k2056; x2056; SYM n2056] es2056 in
  (* the code of the maximum fragment length *)
  let r2088 = s2n_hcpa_pc_rd pcs 1 2088 in
  let c2088 = s2n_hcpa_cn2_ccp c2eq cn2 2088 1 in
  let x2088 = s2n_hcpa_ccx_c0e pk cci ccx 2088 1 in
  let n2088 = s2n_hcpa_num_rd c0e 1 2088 in
  let mfl0 = find (fun th -> try lhs(concl th) = rd "s0" 2088 8 with _ ->
    false) cok_c in
  let b2088 = REWRITE_RULE[c2088; mfl; x2088; SYM n2088; mfl0] r2088 in
  (* the NUL of the application protocol *)
  let bl = SPECL [`word_add conn (word 2384):int64`; `256`; `s1:armstate`]
                 S2N_HCPA_BYTELIST_NUM in
  let rb = MP (SPECL [`conn:int64`;`cn:num`;`s1:armstate`;`2384`;`256`]
                 S2N_HCPA_PIECE_BYTES)
    (CONJ pcs (s2n_hcpa_es_cover 2384 256)) in
  let mem0 = CHOOSE (`i:num`, nul)
    (MP (SPECL [`256`;`ap:num`;`i:num`] S2N_HCPA_NUL_MEM)
        (ASSUME `i < 256 /\ (ap DIV 2 EXP (8 * i)) MOD 256 = 0`)) in
  let mem_t = `MEM (word 0:byte) (read (memory :> bytelist (word_add conn (word
    2384),256)) s1)` in
  let mem_th = EQT_ELIM(REWRITE_CONV[bl; rb; apeq; EQT_INTRO mem0] mem_t) in
  (* the slots of the KEM groups *)
  let b1z = REWRITE_RULE[z_ckg; z_ckm; z_skg; z_skm; COND_ID; VAL_WORD_0;
                         MULT_CLAUSES; ADD_CLAUSES] b1e in
  let d1z = REWRITE_RULE[z_ckc; z_scv; COND_ID; VAL_WORD_0] d1e in
  let w1 = CONJUNCTS(MP (SPECL [`ccp:num`;`cn:num`;`a1:num`;`b1:num`;`d1:num`]
                          S2N_HCPA_W1) cn1) in
  let e664 = REWRITE_RULE[b1z; MOD_0] (el 1 w1) in
  let z664 = REWRITE_RULE[e664; S2N_HCPA_ELP_ZERO] (s2n_hcpa_sub664 664) in
  let z672 = REWRITE_RULE[e664; S2N_HCPA_ELP_ZERO] (s2n_hcpa_sub664 672) in
  let z752 = REWRITE_RULE[d1z; MOD_0] (el 2 w1) in
  let t664 = s2n_hcpa_off_th pcs 664 z664 in
  let t672 = s2n_hcpa_off_th pcs 672 z672 in
  let t752 = s2n_hcpa_off_th pcs 752 z752 in
  let t768 = s2n_hcpa_kem pcs cn1 768 e_ckg z_ckg in
  let t776 = s2n_hcpa_kem pcs cn1 776 e_ckm z_ckm in
  let t856 = s2n_hcpa_kem pcs cn1 856 e_ckc z_ckc in
  (* D1b-xv: the slot 760 is no longer a conjunct of s2n_cfg_ok (it is a   *)
  (* conclusion of s2n_int_fresh at the entries of the two hellos)          *)
  let all_t = `ALL (\off. read (memory :> bytes64 (word_add conn (word off)))
    s1 = word 0) [664; 672; 752; 768; 776; 856]` in
  let all_th = EQT_ELIM((REWRITE_CONV[ALL] THENC DEPTH_CONV BETA_CONV THENC
     REWRITE_CONV[t664;t672;t752;t768;t776;t856]) all_t) in
  MP (SPECL [`pc:num`;`conn:int64`;`s0:armstate`;`s1:armstate`]
    S2N_HCP_CFG_OK_T)
     (CONJ cok (CONJ agr (CONJ mask_th (CONJ b2056 (CONJ b2088
        (CONJ mem_th all_th))))));;

let s2n_hcpa_parsed_cs (parsed:thm) =
  map (CONV_RULE(DEPTH_CONV NUM_ADD_CONV))
    (CONJUNCTS(REWRITE_RULE[S2N_CHV2_PARSED; GSYM S2N_HCPA_ELP_EQ] parsed));;

let s2n_hcpa_bufs_derive (hs:thm list) : thm =
  let [bufs;agr;cd;ba;a1;c0e;wc0;parsed;chain;pcs] = hs in
  let (pk0,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let pcs_ = s2n_hcpa_parsed_cs parsed in
  let pk = hd pcs_ in
  let rc_c = find (fun th -> try lhs(concl th) = `word(S2N_HCK_ELP c0 1896
    4):int32` with _ -> false) pcs_ in
  let r_rc = s2n_hcpa_pc_rd pcs 4 1896 in
  let c1 = s2n_hcpa_cn2_ccp c2eq cn2 1896 4 in
  let c2 = s2n_hcpa_ccp_ccx kps 1896 4 in
  let c3 = s2n_hcpa_ccx_c0 cci ccx 1896 4 in
  let rc_th = REWRITE_RULE[c1; c2; c3; rc_c] r_rc in
  let r_wc = s2n_hcpa_pc_rd pcs 4 1900 in
  let d1 = s2n_hcpa_cn2_ccp c2eq cn2 1900 4 in
  let d2 = s2n_hcpa_ccp_ccx kps 1900 4 in
  let d3 = s2n_hcpa_ccx_c0e pk cci ccx 1900 4 in
  let n0 = s2n_hcpa_num_rd c0e 4 1900 in
  let wc_th = REWRITE_RULE[d1; d2; d3; SYM n0; wc0] r_wc in
  let le = EQT_ELIM(REWRITE_CONV[rc_th; wc_th; LE_REFL]
    `val (read (memory :> bytes32 (word_add conn (word 1896))) s1) <=
     val (read (memory :> bytes32 (word_add conn (word 1900))) s1)`) in
  let b = SPECL [`conn:int64`;`live:H->(int64#num)list`;`h:H`;`h1:H`;
                 `cdata:int64`;`s0:armstate`;`s1:armstate`] S2N_HCP_INT_BUFS in
  MP b (CONJ bufs (CONJ agr (CONJ cd (CONJ ba (CONJ a1 le)))));;

let s2n_hcpa_arith_conj (hyp:thm) t =
  let ht = concl hyp in
  let rec go t = if is_conj t then CONJ (go (lhand t)) (go (rand t))
                 else MP (ARITH_RULE (mk_imp(ht,t))) hyp in
  go t;;

let s2n_hcpa_sid_derive (hs:thm list) : thm =
  let [wf;leq;dec;parsed;chain;pcs] = hs in
  let (pk0,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let pcs_ = s2n_hcpa_parsed_cs parsed in
  let h = `ClientHello hv hr hsid hcs hcm hes` in
  let dec' = REWRITE_RULE[leq] dec in
  let msgch = MP (SPECL [`body:byte list`; h; `hrest:byte list`]
                    S2N_CHB_MSG_CH_HS) (CONJ wf dec') in
  let acc = CONJUNCTS(SPEC h S2N_CHB_REPAIR_ACCESSORS) in
  let sid_eq = REWRITE_RULE[tls_ch_sid] (el 1 acc) in
  let len = MATCH_MP S2N_HCPA_SID_LEN dec in
  (* the length *)
  let r160 = s2n_hcpa_pc_rd pcs 1 160 in
  let c1_ = s2n_hcpa_cn1_ccp cn1 160 1 in
  let c2_ = s2n_hcpa_ccp_ccx kps 160 1 in
  let c3_ = s2n_hcpa_ccx_c0 cci ccx 160 1 in
  let len_c = find (fun th -> try lhs(concl th) =
    `word(S2N_HCK_ELP c0 160 1):byte` with _ -> false) pcs_ in
  let r160' = REWRITE_RULE[c1_; c2_; c3_; len_c] r160 in
  let lt256 = MP (ARITH_RULE `LENGTH (hsid:byte list) <= 32 ==>
                              LENGTH hsid < 2 EXP 8`) len in
  let val160 = EQT_ELIM(REWRITE_CONV[r160'; VAL_WORD; DIMINDEX_8;
                  MATCH_MP MOD_LT lt256]
    `val (read (memory :> bytes8 (word_add conn (word 160))) s1) =
     LENGTH (hsid:byte list)`) in
  (* the bytes *)
  let l_t = `LENGTH (hsid:byte list)` in
  let cov_pc = MP (prove(`LENGTH (hsid:byte list) <= 32
      ==> EX (\(k0,l0). k0 <= 128 /\ 128 + LENGTH hsid <= k0 + l0)
             S2N_CHV2_ES_KEEP`,
      DISCH_TAC THEN REWRITE_TAC[S2N_CHV2_ES_KEEP; EX] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_ARITH_TAC)) len in
  let rb = MP (SPECL [`conn:int64`;`cn:num`;`s1:armstate`;`128`;l_t]
                 S2N_HCPA_PIECE_BYTES) (CONJ pcs cov_pc) in
  let ar1 = s2n_hcpa_arith_conj len (s2n_hcpa_cn1_ar "128" "LENGTH (hsid:byte \
    list)") in
  let d1_ = s2n_hcpa_cn1_ccp_g cn1 "128" "LENGTH (hsid:byte list)" ar1 in
  let cov_k = MP (prove(`LENGTH (hsid:byte list) <= 32
      ==> EX (\(k0,l0). k0 <= 128 /\ 128 + LENGTH hsid <= k0 + l0)
             S2N_CHV2_KEEPS_LIST`,
      DISCH_TAC THEN REWRITE_TAC[S2N_CHV2_KEEPS_LIST; EX] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_ARITH_TAC)) len in
  let d2_ = MP (SPECL [`ccp:num`;`ccx:num`;`S2N_CHV2_KEEPS_LIST`;`128`;l_t]
                  S2N_HCPA_EQ_PIECE)
               (CONJ (MATCH_MP S2N_HCPA_KEEPS_EQ kps) cov_k) in
  let ar3 = s2n_hcpa_arith_conj len (s2n_hcpa_ccx_ar "128" "LENGTH (hsid:byte \
    list)") in
  let d3_ = s2n_hcpa_ccx_c0_g cci ccx "128" "LENGTH (hsid:byte list)" ar3 in
  let sid_c = find (fun th -> try lhs(concl th) =
    `S2N_HCK_ELP c0 128 (LENGTH (hsid:byte list))` with _ -> false) pcs_ in
  let nb = REWRITE_RULE[d1_; d2_; d3_; sid_c] rb in
  let bl = SPECL [`word_add conn (word 128):int64`; l_t; `s1:armstate`]
                 S2N_HCPA_BYTELIST_NUM in
  let bytes_th = REWRITE_RULE[nb; BYTELIST_OF_NUM_OF_BYTELIST] bl in
  let b = REWRITE_RULE[sid_eq]
    (SPECL [`conn:int64`;`tr:tls_ev list`;`body:byte list`;
            `tls_ch_repair (ClientHello hv hr hsid hcs hcm hes)`;
            `s1:armstate`] S2N_HCP_INT_SID) in
  MP b (CONJ msgch (CONJ val160 bytes_th));;

let s2n_hcpa_out_derive (hs:thm list) : thm =
  let [outp;agr;cd;ini_eq;cfg_eq;ba;a1;blk;memini;nic;nic2;nic3;nis;p102;
       kept;c0e;chain;mfl;pcs] = hs in
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let kept' = REWRITE_RULE[S2N_CHV2_KEPT] kept in
  let memb = EQT_ELIM(REWRITE_CONV[blk; MEM_FILTER; memini; nic; nic2; nic3;
                                   FST]
    `MEM (ini:int64,s2n_crypto_parameters_size) (blocks:(int64#num)list)`) in
  let kall = CONJUNCT1 kept' in
  let k1 = REWRITE_RULE[nis; FST]
    (BETA_RULE(SPEC `ini:int64,s2n_crypto_parameters_size`
      (REWRITE_RULE[GSYM ALL_MEM] kall))) in
  let k2 = MP k1 memb in
  let p1 = BETA_RULE(SPEC `ini:int64,s2n_crypto_parameters_size`
    (REWRITE_RULE[GSYM ALL_MEM] p102)) in
  let p2 = MP p1 memb in
  let bytes_ini = TRANS k2 (SYM p2) in
  (* the maximum fragment length *)
  let r = s2n_hcpa_pc_rd pcs 2 2064 in
  let c1 = s2n_hcpa_cn2_ccp c2eq cn2 2064 2 in
  let c3 = s2n_hcpa_ccx_c0e pk cci ccx 2064 2 in
  let n0 = s2n_hcpa_num_rd c0e 2 2064 in
  let mfl_th = REWRITE_RULE[c1; mfl; c3; SYM n0] r in
  let b = SPECL [`pc:num`;`conn:int64`;`live:H->(int64#num)list`;`h:H`;`h1:H`;
    `TlsGhost ss tr [] ri ro R rest S inp`;
    `TlsGhost ss tr [EvMsg T m] ri ro R rest S inp`;
    `cdata:int64`;`ini:int64`;`s0:armstate`;`s1:armstate`] S2N_HCP_INT_OUT in
  let gs = EQT_ELIM(REWRITE_CONV[tls_g_S]
    `tls_g_S (TlsGhost ss tr [EvMsg T m] ri ro R rest S inp) =
     tls_g_S (TlsGhost ss tr [] ri ro R rest S inp)`) in
  MP b (CONJ outp (CONJ agr (CONJ gs (CONJ cd (CONJ ini_eq
       (CONJ bytes_ini (CONJ ba (CONJ a1 mfl_th))))))));;



(* ------------------------------------------------------------------------- *)
(* The raw message and the heap, the hashes and the key exchange.            *)
(* ------------------------------------------------------------------------- *)
(* the required hash algorithms: the byte of the algorithm of the PRF is     *)
(* set, the others are clear                                                *)

let S2N_HCPA_PRF_EL = prove
 (`!(x:int16) (prf:int32).
     prf = word(tls_suite_prf x)
     ==> val prf = tls_suite_prf x /\
         EL (val prf) s2n_hmac_hash_algs_gcc13_O2 = tls_suite_prf x`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tls_suite_prf] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32; s2n_hmac_hash_algs_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let S2N_HCPA_COND_NZ = prove
 (`!b:bool. ~((if b then (word 1:byte) else word 0) = word 0) <=> b`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HCPA_ONEHOT = prove
 (`!(x:int16) (prf:int32) (f:num->byte).
     prf = word(tls_suite_prf x) /\
     ALL (\a. f a = (if a = EL (val prf) s2n_hmac_hash_algs_gcc13_O2
                     then word 1 else word 0)) [0;1;2;3;4;5;6;7;8]
     ==> ALL (\a. ~(f a = word 0) <=> a = tls_suite_prf x)
             [1;2;3;4;5;6;7]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCPA_PRF_EL) THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[S2N_HCPA_COND_NZ]);;



(* the key of the client is NULL only if its curve is: the closure facts of  *)
(* the key share callback (a204)                                             *)

let S2N_HCPA_KEYS_OK = prove
 (`!(d:num->byte list) (pt:num) (ccp:num) (m':num) (ecnt:byte)
    (ecv:num->int64) (eids:num->int16) (csz:num->byte) (cnid:num->int32)
    (kv:num->int64->kex_obj option)
    (ptf:num->byte list->byte list).
     (S2N_KT_PRES pt 2
      ==> ?ks vc. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                  LENGTH vc = LENGTH ks /\
                  word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 =
                  s2n_key_share_curve_gcc13_O2 (val ecnt) ecv eids csz
                   (S2N_KT_SLOTS ccp) (word 0)
                   (s2n_key_share_zip_gcc13_O2 ks vc)) /\
     (~S2N_KT_PRES pt 2
      ==> word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 = word 0) /\
     (!ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
             ==> S2N_KT_KEYS (val ecnt) ecv eids cnid kv ptf ks ccp m')
     ==> (word(s2n_elp_bytes_gcc13_O2 ccp 656 8):int64 = word 0
          ==> word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 = word 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A")
    (CONJUNCTS_THEN2 (LABEL_TAC "B") (LABEL_TAC "C"))) THEN
  ASM_CASES_TAC `S2N_KT_PRES pt 2` THENL
   [USE_THEN "A" (MP_TAC o REWRITE_RULE[ASSUME `S2N_KT_PRES pt 2`]) THEN
    DISCH_THEN(X_CHOOSE_THEN `ks:(int16#byte list)list`
      (X_CHOOSE_THEN `vc:bool list` STRIP_ASSUME_TAC)) THEN
    USE_THEN "C" (fun th ->
      MP_TAC(MP (SPECL [`ks:(int16#byte list)list`; `[]:byte list`] th)
                (ASSUME `s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[])`)))
                  THEN
    REWRITE_TAC[S2N_KT_KEYS] THEN STRIP_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 = word 0` THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(fun th ->
        if is_imp(concl th) && is_neg(lhand(concl th)) &&
           (try rand(rand(lhand(concl th))) = `word 0:int64` with _ -> false)
        then MP_TAC(MP th (ASSUME `~(word(s2n_elp_bytes_gcc13_O2 ccp 648
          8):int64 = word 0)`))
        else failwith "no") THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o check (fun th ->
         is_neg(concl th))) (K ALL_TAC)) THEN
      ASM_REWRITE_TAC[]];
    USE_THEN "B" (MP_TAC o REWRITE_RULE[ASSUME `~S2N_KT_PRES pt 2`]) THEN
    DISCH_TAC THEN DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* the read of width w at the offset k of the connection at s1, as the word  *)
(* of the number c0 of the parse, for a field that the chain leaves as the *)
(* parse made it (the c2 part of cn: k >= 1858)                              *)
let s2n_hcpa_rd_c0 pcs chain k w =
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let rd = s2n_hcpa_pc_rd pcs w k in
  let a = s2n_hcpa_cn2_ccp c2eq cn2 k w in
  let b = s2n_hcpa_ccp_ccx kps k w in
  let c = s2n_hcpa_ccx_c0 cci ccx k w in
  REWRITE_RULE[a; b; c] rd;;

(* the raw message of the stored hello: pointer, size, allocated size, bit   *)
let s2n_hcpa_raw (parsed:thm) (chain:thm) (pcs:thm) : thm list =
  let pcs_ = s2n_hcpa_parsed_cs parsed in
  let r k w = s2n_hcpa_rd_c0 pcs chain k w in
  let r_g = r 2768 1 in
  let bit0 = EQ_MP (SYM (AP_TERM `bit 0:byte->bool` r_g)) (el 10 pcs_) in
  [REWRITE_RULE[el 7 pcs_] (r 2752 8);
   REWRITE_RULE[el 8 pcs_] (r 2760 4);
   REWRITE_RULE[el 9 pcs_] (r 2764 4);
   bit0];;

let s2n_hcpa_raw_derive (hs:thm list) : thm =
  let [parsed;chain;pcs] = hs in
  end_itlist CONJ (s2n_hcpa_raw parsed chain pcs);;

(* HEAP *)
let s2n_hcpa_heap_derive (hs:thm list) : thm =
  let [nz;heap;agr;cd;ba;oo;stat0;a1;parsed;chain;pcs;neq;nlt;memn;nov;
       fsame;clen;stat2] = hs in
  let [r_data;r_size;_;_] = s2n_hcpa_raw parsed chain pcs in
  let v9 = SYM r_data in
  let nlt' = REWRITE_RULE[neq] nlt in
  let v10 = EQT_ELIM(REWRITE_CONV[r_size; VAL_WORD; DIMINDEX_32;
                                  MATCH_MP MOD_LT nlt'; neq]
    `val (read (memory :> bytes32
        (word_add conn (word s2n_connection__client_hello__raw_message__size)))
        s1) = LENGTH (body:byte list)`) in
  let b = SPECL [`pc:num`;`cfg:tls_cfg`;`conn:int64`;
                 `live:H->(int64#num)list`;`h:H`;`h1:H`;`tr:tls_ev list`;
                 `body:byte list`;`cdata:int64`;`p:int64`;`s0:armstate`;
                 `s1:armstate`] S2N_HCP_INT_HEAP in
  MP b (end_itlist CONJ [nz;heap;agr;cd;ba;oo;stat0;a1;v9;v10;memn;nov;fsame;
                         clen;stat2]);;

(* HASHES *)
let s2n_hcpa_hashes_derive (hs:thm list) : thm =
  let [ent;agr;hse;hsk;ine;ink;mdk;mdrf;suk;prfe;allb] = hs in
  let f = `\a. read (memory :> bytes8 (word_add conn
              (word(s2n_connection__handshake__required_hash_algs + a)))) s1`
                in
  let oh = MP (BETA_RULE (SPECL [`s2n_conn_suite conn s1`;`prf:int32`;f]
                                S2N_HCPA_ONEHOT))
              (CONJ prfe allb) in
  let oh' = oh in
  let one = oh' in
  let b = SPECL [`pc:num`;`mds:num->int64`;
                 `mdr:num->int64->num->byte list->bool`;`ka:int64`;`kl:num`;
                 `P:tls_prims`;`conn:int64`;`tr:tls_ev list`;`m:byte list`;
                 `hs:int64`;`ini:int64`;`s0:armstate`;`s1:armstate`]
                S2N_HCP_INT_HASHES in
  MP b (end_itlist CONJ [ent;agr;hse;hsk;ine;ink;mdk;mdrf;suk;one]);;



(* KEX *)
let s2n_hcpa_kex_derive (hs:thm list) : thm =
  let [ent;agr;msgch;nosh;hyb0;chain;pcs;k3;k2;k1;lb] = hs in
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let keys_ok = MP (SPECL [`d:num->byte list`;`pt:num`;`ccp:num`;`m':num`;
                           `ecnt:byte`;`ecv:num->int64`;`eids:num->int16`;
                           `csz:num->byte`;`cnid:num->int32`;
                           `kv:num->int64->kex_obj option`;
                           `ptf:num->byte list->byte list`]
      (REWRITE_RULE[GSYM S2N_HCPA_ELP_EQ] S2N_HCPA_KEYS_OK))
                   (CONJ k3 (CONJ k2 k1)) in
  let rd656 = s2n_hcpa_pc_rd pcs 8 656 and rd648 = s2n_hcpa_pc_rd pcs 8 648 in
  let c656 = s2n_hcpa_cn1_ccp cn1 656 8 and c648 = s2n_hcpa_cn1_ccp cn1 648 8
    in
  let ta = `read (memory :> bytes64 (word_add conn (word 656))) s1 = word 0
            ==> read (memory :> bytes64 (word_add conn (word 648))) s1 =
                word 0` in
  let eq_a = REWRITE_CONV[rd656; rd648; c656; c648] ta in
  let th_a = EQ_MP (SYM eq_a) keys_ok in
  let hyb0' = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) hyb0 in
  let ag760 = s2n_hcpa_agree_eq agr
    `read (memory :> bytes64 (word_add conn (word 760))) s1` in
  let th_b = TRANS ag760 hyb0' in
  let bk = SPECL [`P:tls_prims`;`ka:int64`;`kl:num`;
                  `kv:num->int64->kex_obj option`;`conn:int64`;
                  `tr:tls_ev list`;`body:byte list`;`ss:byte list`;
                  `ch:tls_client_hello`;`s0:armstate`;`s1:armstate`]
                 S2N_HCP_INT_KEX in
  let blockB = el 4 (conjuncts (lhand (concl bk))) in
  let goal = mk_imp(mk_conj(mk_conj(concl th_a,concl th_b),concl lb),blockB) in
  let blk = prove(goal,
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  MP bk (end_itlist CONJ [ent;agr;msgch;nosh;
                          MP blk (CONJ (CONJ th_a th_b) lb)]);;



(* ------------------------------------------------------------------------- *)
(* What a ClientHello handler finds in the connection after the hello.       *)
(* ------------------------------------------------------------------------- *)
(* a field kept by the parse and by the store of the curve, when the parse   *)
(* leaves the protocol version of the server as it is (cci = c0)             *)

let S2N_HCPA_CCX_C0E_B = prove
 (`!c0e c0 cci ccx u k l.
     S2N_HCK_EQ c0 c0e S2N_CHV2_PARSE_KEEP /\ cci = c0 /\
     ccx = S2N_HCK_SPLICE cci 0 4280 [600,8,u] /\
     EX (\(k0,l0). k0 <= k /\ k + l <= k0 + l0) S2N_CHV2_PARSE_KEEP /\
     (k + l <= 600 \/ 608 <= k) /\ k + l <= 4280
     ==> S2N_HCK_ELP ccx k l = S2N_HCK_ELP c0e k l`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> try lhs(concl th) = `ccx:num` with _ -> false)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> try lhs(concl th) = `cci:num` with _ -> false)) THEN
  MP_TAC(SPECL [`[600,8,u]:(num#num#num)list`; `c0:num`; `4280`; `k:num`;
                `l:num`] S2N_HCK_SPLICE_OUT0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC S2N_HCPA_EQ_PIECE THEN EXISTS_TAC `S2N_CHV2_PARSE_KEEP` THEN
  ASM_REWRITE_TAC[]);;

(* the bits of the flags of the hello that the parse stores *)

let S2N_HCPA_FLAGS_BITS = prove
 (`!(fle:byte) (h:bool) (b1:bool).
     ~bit 2 fle /\ ~bit 5 fle
     ==> ~bit 2 (word_or (word_or (if h then word 0 else fle) (word 16))
                         (if h \/ b1 then word 0 else word 2):byte) /\
         ~bit 5 (word_or (word_or (if h then word 0 else fle) (word 16))
                         (if h \/ b1 then word 0 else word 2):byte)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ASM_CASES_TAC [`h:bool`; `b1:bool`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

(* a name of 256 bytes with a NUL byte, read as a list *)

let S2N_HCPA_NAME_MEM = prove
 (`!(sn:byte list) (x:num) (a:int64) (s:armstate).
     LENGTH sn = 256 /\ num_of_bytelist sn = x /\
     (?i. i < 256 /\ EL i sn = word 0) /\
     read (memory :> bytes(a,256)) s = x
     ==> MEM (word 0:byte) (read (memory :> bytelist(a,256)) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_HCPA_BYTELIST_NUM] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> try lhs(concl th) = `num_of_bytelist (sn:byte list)`
                     with _ -> false)) THEN
  SUBGOAL_THEN `bytelist_of_num 256 (num_of_bytelist sn) = sn:byte list`
    SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if (try lhs(concl th) = `LENGTH(sn:byte list)` with _ -> false)
      then SUBST1_TAC(SYM th) else failwith "no") THEN
    REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST];
    ALL_TAC] THEN
  REWRITE_TAC[MEM_EXISTS_EL] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;

(* the count of the signature schemes stays at most 128 as a byte *)

let S2N_HCPA_VAL_BYTE_LE = prove
 (`!n. n <= 128 ==> val(word n:byte) <= 128`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* FRESH *)
let s2n_hcpa_fresh_derive (hs:thm list) : thm =
  let [ent;agr;shp;c0e;parsed;chain;pcs;fl8d;nb2;nb5;ccic;a163;av34;snl1;snl2;
       sni;g1e;ed2a;ed2n;atm_eds;atm_async;async_th;curv;sniptr;sniz;snii;
       msgch;pc912;assle;ass1412;last2383;kem784;kem864] = hs in
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let pcs_ = s2n_hcpa_parsed_cs parsed in
  let ent_c = CONJUNCTS(REWRITE_RULE[s2n_int_fresh; LET_DEF; LET_END_DEF] ent)
    in
  let ent_by l = find (fun th -> try lhs(concl th) = l with _ -> false) ent_c
    in
  (* the flags byte *)
  let f3586 = REWRITE_RULE[el 6 pcs_] (s2n_hcpa_rd_c0 pcs chain 3586 1) in
  let bits = MP (SPECL [`fle:byte`;
                        `s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0`;
                        `bit 1 (fle:byte)`] S2N_HCPA_FLAGS_BITS) (CONJ nb2 nb5)
                          in
  let bits' = REWRITE_RULE[SYM fl8d] bits in
  let b3 = EQT_ELIM(REWRITE_CONV[f3586; CONJUNCT1 bits']
    `~bit 2 (read (memory :> bytes8
       (word_add conn
         (word s2n_connection__client_hello__callback_invoked))) s1)`) in
  let b4 = EQT_ELIM(REWRITE_CONV[f3586; CONJUNCT2 bits']
    `~bit 5 (read (memory :> bytes8
       (word_add conn
         (word s2n_connection__client_hello__callback_invoked))) s1)`) in
  (* the versions *)
  let av_eq = SYM(REWRITE_RULE[av34] (ISPEC `av0:byte` WORD_VAL)) in
  let r163 = s2n_hcpa_pc_rd pcs 1 163 in
  let c163 = s2n_hcpa_cn1_ccp cn1 163 1 in
  let b6 = REWRITE_RULE[c163; a163; av_eq] r163 in
  let r162 = s2n_hcpa_pc_rd pcs 1 162 in
  let c162 = s2n_hcpa_cn1_ccp cn1 162 1 in
  let k162 = s2n_hcpa_ccp_ccx kps 162 1 in
  let pk_eq = MP (SPECL [`c0:num`;`c0e:num`] S2N_HCPA_PARSE_EQ) pk in
  let ccx_th = el 2 (s2n_hcpa_chain_cs chain) in
  let x_c0e k l =
    let ar = s2n_hcpa_arith (Printf.sprintf
      "(%d + %d <= 600 \\/ 608 <= %d) /\\ %d + %d <= 4280" k l k k l) in
    MP (SPECL [`c0e:num`;`c0:num`;`cci:num`;`ccx:num`;`u:num`;
               mk_small_numeral k;mk_small_numeral l] S2N_HCPA_CCX_C0E_B)
       (CONJ pk_eq (CONJ ccic (CONJ ccx_th
         (CONJ (s2n_hcpa_cover_def S2N_CHV2_PARSE_KEEP k l) ar)))) in
  let n162 = s2n_hcpa_num_rd c0e 1 162 in
  let e162 = ent_by `read (memory :> bytes8
    (word_add conn (word s2n_connection__server_protocol_version))) s0` in
  let b7 = REWRITE_RULE[c162; k162; x_c0e 162 1; SYM n162; e162] r162 in
  (* the server name *)
  let rb = MP (SPECL [`conn:int64`;`cn:num`;`s1:armstate`;`2128`;`256`]
                 S2N_HCPA_PIECE_BYTES)
    (CONJ pcs (s2n_hcpa_es_cover 2128 256)) in
  let c2128 = s2n_hcpa_cn2_ccp c2eq cn2 2128 256 in
  let rb' = REWRITE_RULE[c2128] rb in
  let b8 = MP (SPECL [`sn:byte list`;`S2N_HCK_ELP ccp 2128 256`;
                      `word_add conn (word 2128):int64`;`s1:armstate`]
                 S2N_HCPA_NAME_MEM)
    (CONJ snl1 (CONJ snl2 (CONJ sni rb'))) in
  (* the async state *)
  let w2 = CONJUNCTS(MP (SPECL [`ccp:num`;`cn:num`;`e1:num`;`f1:num`;
                                `g1:num`] S2N_HCPA_W2)
                        (REWRITE_RULE[c2eq] cn2)) in
  let eds2eq = REWRITE_RULE[ed2n] (SYM ed2a) in
  let eds_eq = MP (SPECL [`eds2:int32`;`eds:int32`;`kd:num`;`g1:num`;
                          `cn:num`] S2N_HCPA_EDS2)
    (CONJ eds2eq (CONJ g1e (CONJ (el 2 w2) atm_eds))) in
  let ne1 = REWRITE_RULE[SYM eds_eq] S2N_HCPA_NE21 in
  let as1 = MP async_th ne1 in
  let c2048 = s2n_hcpa_cn2_ccp c2eq cn2 2048 8 in
  let k2048 = s2n_hcpa_ccp_ccx kps 2048 8 in
  let n2048 = s2n_hcpa_num_rd c0e 8 2048 in
  let e2048 = ent_by `read (memory :> bytes64
    (word_add conn
      (word s2n_connection__handshake__early_data_async_state__conn))) s0` in
  let async0 = REWRITE_RULE[c2048; k2048; x_c0e 2048 8; SYM n2048; e2048]
                 atm_async in
  let b9 = REWRITE_RULE[SYM async0] as1 in
  (* the count of the signature schemes and the last byte of the name *)
  let piece912 k l =
    let ar = s2n_hcpa_arith (Printf.sprintf
      "912 + 0 = 912 /\\ 0 + 504 <= 3368 /\\ 912 <= %d /\\ %d + %d <= 912 + \
        504 /\\ (%d + %d <= 2028 \\/ 2032 <= %d) /\\ (%d + %d <= 2060 \\/ \
        2064 <= %d) /\\ (%d + %d <= 4120 \\/ 4124 <= %d)"
      k k l k l k k l k k l k) in
    MP (SPECL [`ccp:num`;`cn:num`;`c2:num`;`e1:num`;`f1:num`;`g1:num`;
               `912`;`0`;`504`;mk_small_numeral k;mk_small_numeral l]
         S2N_HCPA_CN2)
       (CONJ c2eq (CONJ pc912 ar)) in
  let r1412 = REWRITE_RULE[piece912 1412 1; ass1412]
                (s2n_hcpa_pc_rd pcs 1 1412) in
  let b11 = REWRITE_RULE[SYM r1412]
    (MP (SPEC `LENGTH (ass:int16 list)` S2N_HCPA_VAL_BYTE_LE) assle) in
  let r2383 = REWRITE_RULE[s2n_hcpa_cn2_ccp c2eq cn2 2383 1; last2383]
                (s2n_hcpa_pc_rd pcs 1 2383) in
  let b12 = REWRITE_RULE[SYM(NUM_ADD_CONV `2128 + 255`)] r2383 in
  (* D1b-xv, item 4: the blobs of the client's KEM parameters (784) and the *)
  (* key slot of its group (864) are zero at the exit: ccp has them zero and *)
  (* the first piece of the late writes copies them from ccp                 *)
  let rb784 = MP (SPECL [`conn:int64`;`cn:num`;`s1:armstate`;`784`;`72`]
                    S2N_HCPA_PIECE_BYTES)
                 (CONJ pcs (s2n_hcpa_es_cover 784 72)) in
  let k784 = PURE_REWRITE_RULE[ARITH_RULE `784 = 768 + 16`]
               (REWRITE_RULE[s2n_hcpa_cn1_ccp cn1 784 72; kem784] rb784) in
  let k864 = PURE_REWRITE_RULE[ARITH_RULE `864 = 768 + 96`]
               (REWRITE_RULE[s2n_hcpa_cn1_ccp cn1 864 8; kem864]
                 (s2n_hcpa_pc_rd pcs 8 864)) in
  let b = SPECL [`conn:int64`;`tr:tls_ev list`;`body:byte list`;
                 `ch:tls_client_hello`;`s0:armstate`;`s1:armstate`]
                S2N_HCP_INT_FRESH in
  MP b (end_itlist CONJ [ent;agr;shp;b3;b4;curv;b6;b7;b8;b9;sniptr;sniz;snii;
                         msgch;b11;b12;k784;k864]);;



(* ------------------------------------------------------------------------- *)
(* The stored hello: the layout of the message, the table of extensions and  *)
(* the view.                                                                 *)
(* ------------------------------------------------------------------------- *)
(* lists: the part of an append at an offset past the first list *)

let S2N_HCPA_SUBLIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 n m.
     SUB_LIST(LENGTH l1 + n,m) (APPEND l1 l2) = SUB_LIST(n,m) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_HCPA_SUBLIST_LEFT = prove
 (`!(a:A list) y n. LENGTH a = n ==> SUB_LIST(0,n) (APPEND a y) = a`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH]);;

let S2N_HCPA_SUBLIST_RIGHT = prove
 (`!(pp:A list) x m. LENGTH pp = m
     ==> SUB_LIST(m,LENGTH(APPEND pp x) - m) (APPEND pp x) = x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[LENGTH_APPEND; ADD_SUB2] THEN
  MP_TAC(ISPECL [`pp:A list`; `x:A list`; `0`; `LENGTH(x:A list)`]
           S2N_HCPA_SUBLIST_APPEND_RIGHT) THEN
  REWRITE_TAC[ADD_CLAUSES; SUB_LIST_LENGTH]);;

(* the message with the random erased, for a message of the library's form *)

let S2N_HCPA_ERASED_EQ = prove
 (`!(l:byte list) v r X.
     l = APPEND (tls_u16 v) (APPEND r X) /\ LENGTH r = 32
     ==> S2N_CHV2_ERASED l =
         APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0)) X)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_CHV2_ERASED] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `l:byte list` with _ -> false)) THEN
  MP_TAC(ISPECL [`tls_u16 v`; `APPEND r (X:byte list)`; `2`]
           S2N_HCPA_SUBLIST_LEFT) THEN
  REWRITE_TAC[LENGTH_TLS_U16] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `LENGTH(APPEND (tls_u16 v) (r:byte list)) = 34` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ISPECL [`APPEND (tls_u16 v) (r:byte list)`;
    `X:byte list`; `34`] S2N_HCPA_SUBLIST_RIGHT)) THEN
  REWRITE_TAC[APPEND_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the message block with the random erased: the bytes of the session id, *)
(* the cipher suites, the compression methods and the extensions           *)

let s2n_hcpa_msgl =
  "APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte)) (APPEND \
    (tls_vector 1 sid) (APPEND (tls_vector 2 (tls_list tls_u16 cs)) (APPEND \
    (tls_vector 1 m) (APPEND (tls_extensions es) rest)))))";;

let s2n_hcpa_msgl_eq = "read (memory :> bytelist(md,LENGTH(" ^ s2n_hcpa_msgl ^
  "))) s = " ^ s2n_hcpa_msgl;;

(* one field: the prefix pp, the field x, the rest y *)
let s2n_hcpa_msg_case pp x y len =
  SUBGOAL_THEN (parse_term(Printf.sprintf "LENGTH(%s) = %s" pp len))
    ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_REPLICATE;
                LENGTH_TLS_UINT; LENGTH_TLS_VECTOR; S2N_CHB_LENGTH_LIST_U16]
                  THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`md:int64`; parse_term pp; parse_term x; parse_term y;
                `s:armstate`] S2N_CHB_BYTELIST_MID) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC (parse_term s2n_hcpa_msgl_eq) THEN
    REWRITE_TAC[tls_vector; APPEND_ASSOC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[S2N_CHB_LENGTH_LIST_U16];;

let S2N_HCPA_MSG_FIELDS = prove
 (parse_term(
  "!(md:int64) (v:int16) (sid:byte list) (cs:int16 list) (m:byte list)
     (es:tls_exts) (rest:byte list) (s:armstate).
     " ^ s2n_hcpa_msgl_eq ^ "
     ==> read (memory :> bytelist(word_add md (word 35),LENGTH sid)) s = sid \
       /\\
         read (memory :> bytelist(word_add md (word(37 + LENGTH sid)),
                                  2 * LENGTH cs)) s = tls_list tls_u16 cs /\\
         read (memory :> bytelist(word_add md
                 (word(38 + LENGTH sid + 2 * LENGTH cs)),LENGTH m)) s = m"),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [s2n_hcpa_msg_case
      "APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte)) (tls_uint 1 \
        (LENGTH(sid:byte list))))"
      "sid:byte list"
      "APPEND (tls_vector 2 (tls_list tls_u16 cs)) (APPEND (tls_vector 1 m) \
        (APPEND (tls_extensions es) rest))"
      "35";
    s2n_hcpa_msg_case
      "APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte)) (APPEND \
        (tls_vector 1 sid) (tls_uint 2 (LENGTH(tls_list tls_u16 cs)))))"
      "tls_list tls_u16 cs"
      "APPEND (tls_vector 1 m) (APPEND (tls_extensions es) rest)"
      "37 + LENGTH(sid:byte list)";
    s2n_hcpa_msg_case
      "APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte)) (APPEND \
        (tls_vector 1 sid) (APPEND (tls_vector 2 (tls_list tls_u16 cs)) \
        (tls_uint 1 (LENGTH(m:byte list))))))"
      "m:byte list"
      "APPEND (tls_extensions es) rest"
      "38 + LENGTH(sid:byte list) + 2 * LENGTH(cs:int16 list)"]);;

(* the block of the extensions *)

let S2N_HCPA_MSG_EXT = prove
 (parse_term(
  "!(md:int64) (v:int16) (sid:byte list) (cs:int16 list) (m:byte list)
     (es:tls_exts) (rest:byte list) (s:armstate).
     " ^ s2n_hcpa_msgl_eq ^ "
     ==> read (memory :> bytelist(word_add md
                 (word(40 + LENGTH sid + 2 * LENGTH cs + LENGTH m)),
                 LENGTH(tls_list tls_extension es))) s =
         tls_list tls_extension es"),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(SPECL [`md:int64`; `v:int16`; `REPLICATE 32 (word 0:byte)`;
    `sid:byte list`; `cs:int16 list`; `m:byte list`; `es:tls_exts`;
    `rest:byte list`; `s:armstate`] S2N_CHB_EXT_BLOCK_BYTES) THEN
  REWRITE_TAC[LENGTH_REPLICATE] THEN ASM_REWRITE_TAC[]);;

let S2N_HCPA_ID_NOT_MEM = prove
 (`!t. ~MEM t s2n_supported_extensions_gcc13_O2
       ==> s2n_extension_id_gcc13_O2 t = 21`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(SPECL [`s2n_supported_extensions_gcc13_O2`; `t:int16`]
               S2N_CHB_INDEX_NOT_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* a zero 32-byte entry has zero pointer, size and type *)

let S2N_HCPA_ENTRY_ZERO = prove
 (`!(c:num) (x:num).
     S2N_HCK_ELP c x 32 = 0
     ==> S2N_HCK_ELP c x 8 = 0 /\ S2N_HCK_ELP c (x + 8) 4 = 0 /\
         S2N_HCK_ELP c (x + 24) 2 = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `x:num`; `32`; `x:num`; `8`] S2N_HCK_ELP_SUB) THEN
  MP_TAC(SPECL [`c:num`; `x:num`; `32`; `x + 8`; `4`] S2N_HCK_ELP_SUB) THEN
  MP_TAC(SPECL [`c:num`; `x:num`; `32`; `x + 24`; `2`] S2N_HCK_ELP_SUB) THEN
  ASM_REWRITE_TAC[S2N_HCPA_ELP_ZERO] THEN
  REWRITE_TAC[ADD_SUB2; SUB_REFL] THEN
  REWRITE_TAC[S2N_HCPA_ELP_ZERO; LE_REFL; LE_ADD] THEN
  ARITH_TAC);;

let S2N_HCPA_BYTELIST0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read;
              bytelist_of_num]);;

(* the entry of the table for the id k, as the comparison of two hellos sees *)
(* it: its size and bytes, and its type *)

let s2n_hcpa_entry_stmt = `!(c:num) (toff:num) (base:int64) (es:tls_exts)
     (k:num) (s:armstate) (a:int64) (a8:int64) (a24:int64).
     k < 21 /\
     S2N_CHV2_PEL c toff base es /\
     read (memory :> bytelist(base,LENGTH(tls_list tls_extension es))) s =
       tls_list tls_extension es /\
     LENGTH(tls_list tls_extension es) < 2 EXP 32 /\
     read (memory :> bytes64 a) s = word(S2N_HCK_ELP c (toff + 32 * k) 8) /\
     read (memory :> bytes32 (a8)) s =
       word(S2N_HCK_ELP c (toff + 32 * k + 8) 4) /\
     read (memory :> bytes16 (a24)) s =
       word(S2N_HCK_ELP c (toff + 32 * k + 24) 2)
     ==> ((read (memory :> bytes32 (a8)) s,
           read (memory :> bytelist(read (memory :> bytes64 a) s,
                   val(read (memory :> bytes32 (a8)) s))) s),
          read (memory :> bytes16 (a24)) s) =
         S2N_CHV2_EXTENT (SOME es) k`;;

let S2N_HCPA_ENTRY_NONE = prove
 (`!(c:num) (toff:num) (base:int64) (es:tls_exts) (k:num) (s:armstate)
     (a:int64) (a8:int64) (a24:int64).
     k < 21 /\
     S2N_CHV2_PEL c toff base es /\
     ~(?j. j < LENGTH es /\
           MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
           s2n_extension_id_gcc13_O2 (FST(EL j es)) = k) /\
     read (memory :> bytes64 a) s = word(S2N_HCK_ELP c (toff + 32 * k) 8) /\
     read (memory :> bytes32 (a8)) s =
       word(S2N_HCK_ELP c (toff + 32 * k + 8) 4) /\
     read (memory :> bytes16 (a24)) s =
       word(S2N_HCK_ELP c (toff + 32 * k + 24) 2)
     ==> ((read (memory :> bytes32 (a8)) s,
           read (memory :> bytelist(read (memory :> bytes64 a) s,
                   val(read (memory :> bytes32 (a8)) s))) s),
          read (memory :> bytes16 (a24)) s) =
         S2N_CHV2_EXTENT (SOME es) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `S2N_HCK_ELP c (toff + 32 * k) 32 = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[S2N_CHV2_PEL; GSYM S2N_HCPA_ELP_EQ] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "S2N_CHV2_PEL" with _ -> false)) THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `MEM (FST(EL j (es:tls_exts)))
        s2n_supported_extensions_gcc13_O2` THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
           is_exists(rand(concl th)))) THEN
        REWRITE_TAC[NOT_EXISTS_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
        MP_TAC(SPEC `FST(EL j (es:tls_exts))` S2N_HCPA_ID_NOT_MEM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HCPA_ENTRY_ZERO) THEN
  REWRITE_TAC[ADD_ASSOC] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
  ASM_REWRITE_TAC[S2N_CHV2_EXTENT; S2N_HCPA_BYTELIST0; VAL_WORD_0;
                  PAIR_EQ]);;

let S2N_HCPA_ENTRY_SOME = prove
 (`!(c:num) (toff:num) (base:int64) (es:tls_exts) (k:num) (s:armstate)
     (a:int64) (a8:int64) (a24:int64).
     S2N_CHV2_PEL c toff base es /\
     read (memory :> bytelist(base,LENGTH(tls_list tls_extension es))) s =
       tls_list tls_extension es /\
     LENGTH(tls_list tls_extension es) < 2 EXP 32 /\
     (?j. j < LENGTH es /\
          MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
          s2n_extension_id_gcc13_O2 (FST(EL j es)) = k) /\
     read (memory :> bytes64 a) s = word(S2N_HCK_ELP c (toff + 32 * k) 8) /\
     read (memory :> bytes32 (a8)) s =
       word(S2N_HCK_ELP c (toff + 32 * k + 8) 4) /\
     read (memory :> bytes16 (a24)) s =
       word(S2N_HCK_ELP c (toff + 32 * k + 24) 2)
     ==> ((read (memory :> bytes32 (a8)) s,
           read (memory :> bytelist(read (memory :> bytes64 a) s,
                   val(read (memory :> bytes32 (a8)) s))) s),
          read (memory :> bytes16 (a24)) s) =
         S2N_CHV2_EXTENT (SOME es) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?n. n < LENGTH(es:tls_exts) /\
      MEM (FST(EL n es)) s2n_supported_extensions_gcc13_O2 /\
      s2n_extension_id_gcc13_O2 (FST(EL n es)) = k` ASSUME_TAC THENL
   [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
    (SPEC `\j. j < LENGTH(es:tls_exts) /\
               MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
               s2n_extension_id_gcc13_O2 (FST(EL j es)) = k` MINIMAL)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_CHV2_EXTENT; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`minimal j. j < LENGTH(es:tls_exts) /\
              MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
              s2n_extension_id_gcc13_O2 (FST(EL j es)) = k`,`j0:num`) THEN
  X_GEN_TAC `j0:num` THEN STRIP_TAC THEN
  MP_TAC(ISPEC `EL j0 (es:tls_exts)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int16` (X_CHOOSE_THEN `d:byte list`
    (LABEL_TAC "E"))) THEN
  USE_THEN "E" (fun e ->
    RULE_ASSUM_TAC(fun th -> if concl th = concl e then th
                              else REWRITE_RULE[e; FST; SND] th)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j0:num` o CONJUNCT1 o
    REWRITE_RULE[S2N_CHV2_PEL; GSYM S2N_HCPA_ELP_EQ] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "S2N_CHV2_PEL" with _ -> false)) THEN
  USE_THEN "E" (fun th -> REWRITE_TAC[th; FST; SND]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_CHV2_PEXT; GSYM S2N_HCPA_ELP_EQ] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN REWRITE_TAC[ADD_ASSOC] THEN
  MP_TAC(SPECL [`es:tls_exts`; `j0:num`; `t:int16`; `d:byte list`]
         S2N_CHB_EXT_LENGTHS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`base:int64`; `es:tls_exts`; `j0:num`; `t:int16`;
                `d:byte list`; `s:armstate`] S2N_CHB_EXT_DATA_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `LENGTH(d:byte list) MOD 2 EXP 32 = LENGTH d`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_HCPA_ENTRY = prove(s2n_hcpa_entry_stmt,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?j. j < LENGTH(es:tls_exts) /\
      MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
      s2n_extension_id_gcc13_O2 (FST(EL j es)) = k` THENL
   [MP_TAC(SPECL [`c:num`; `toff:num`; `base:int64`; `es:tls_exts`; `k:num`;
                  `s:armstate`; `a:int64`; `a8:int64`; `a24:int64`]
                    S2N_HCPA_ENTRY_SOME) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL [`c:num`; `toff:num`; `base:int64`; `es:tls_exts`; `k:num`;
                  `s:armstate`; `a:int64`; `a8:int64`; `a24:int64`]
                    S2N_HCPA_ENTRY_NONE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]]);;

(* the copy of the entry function in the invariant is that of the chain *)

let s2n_hcpa_binop nm th =
  try fst(dest_const(rator(rator(concl th)))) = nm with _ -> false;;

let S2N_HCPA_HEXT_EXTENT = prove
 (`!(e:tls_exts option) (k:num). s2n_pch_hext e k = S2N_CHV2_EXTENT e k`,
  GEN_TAC THEN GEN_TAC THEN
  MP_TAC(ISPEC `e:tls_exts option` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_pch_hext; S2N_CHV2_EXTENT]);;

let s2n_hcpa_view_stmt =
  let ch = "(word_add conn (word 2752))" in
  let blob off = Printf.sprintf "(word_add %s (word %d))" ch off in
  parse_term (Printf.sprintf
"!(conn:int64) (md:int64) (s:armstate) (c:num) (v:int16) (r:byte list)
   (sid:byte list) (cs:int16 list) (m:byte list) (es:tls_exts)
   (rest:byte list).
    LENGTH r = 32 /\\
    LENGTH(%s) < 2 EXP 24 /\\
    read (memory :> bytelist(md,LENGTH(%s))) s = %s /\\
    read (memory :> bytes8 (word_add %s (word 832))) s = \
      s2n_pch_version_gcc13_O2 v /\\
    read (memory :> bytelist (word_add %s (word 24),32)) s = r /\\
    read (memory :> bytes64 %s) s = word_add md (word 35) /\\
    read (memory :> bytes32 (word_add %s (word 8))) s = word(LENGTH sid) /\\
    read (memory :> bytes64 %s) s = word_add md (word(37 + LENGTH sid)) /\\
    read (memory :> bytes32 (word_add %s (word 8))) s = word(2 * LENGTH cs) /\\
    read (memory :> bytes64 %s) s =
      word_add md (word(38 + LENGTH sid + 2 * LENGTH cs)) /\\
    read (memory :> bytes32 (word_add %s (word 8))) s = word(LENGTH m) /\\
    S2N_CHV2_PEL c 2808
      (word_add md (word(40 + LENGTH sid + 2 * LENGTH cs + LENGTH m))) es /\\
    (!k. k < 21
         ==> read (memory :> bytes64
                    (word_add %s (word(56 + 32 * k)))) s =
             word(S2N_HCK_ELP c (2808 + 32 * k) 8) /\\
             read (memory :> bytes32
                    (word_add (word_add %s (word(56 + 32 * k))) (word 8))) s =
             word(S2N_HCK_ELP c (2808 + 32 * k + 8) 4) /\\
             read (memory :> bytes16
                    (word_add %s (word(56 + 24 + 32 * k)))) s =
             word(S2N_HCK_ELP c (2808 + 32 * k + 24) 2))
    ==> s2n_pch_view_gcc13_O2 %s (read memory s) =
        s2n_pch_hview (ClientHello v r sid cs m (SOME es))"
  s2n_hcpa_msgl s2n_hcpa_msgl s2n_hcpa_msgl
  ch ch (blob 784) (blob 784) (blob 760) (blob 760) (blob 808) (blob 808)
  ch ch ch ch);;

let s2n_hcpa_view_tac =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (* the lengths of the fields are small *)
  SUBGOAL_THEN
   `LENGTH(sid:byte list) + 2 * LENGTH(cs:int16 list) + LENGTH(m:byte list) +
    LENGTH(tls_list tls_extension es) + 40 <=
    LENGTH(APPEND (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte))
      (APPEND (tls_vector 1 sid) (APPEND (tls_vector 2 (tls_list tls_u16 cs))
        (APPEND (tls_vector 1 m) (APPEND (tls_extensions es) rest))))))`
   ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_REPLICATE;
                LENGTH_TLS_VECTOR; S2N_CHB_LENGTH_LIST_U16; tls_extensions]
                  THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun fa ->
    MP_TAC(SPECL [`md:int64`; `v:int16`; `sid:byte list`; `cs:int16 list`;
                  `m:byte list`; `es:tls_exts`; `rest:byte list`;
                  `s:armstate`] S2N_HCPA_MSG_FIELDS) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
         (try lhs(concl th) = `read (memory :> bytelist(md,LENGTH(APPEND
           (tls_u16 v) (APPEND (REPLICATE 32 (word 0:byte)) (APPEND (tls_vector
           1 sid) (APPEND (tls_vector 2 (tls_list tls_u16 cs)) (APPEND
           (tls_vector 1 m) (APPEND (tls_extensions es) rest)))))))) s` with _
           -> false)
         then ACCEPT_TAC th else failwith "no");
      ALL_TAC]) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`md:int64`; `v:int16`; `sid:byte list`; `cs:int16 list`;
                `m:byte list`; `es:tls_exts`; `rest:byte list`;
                `s:armstate`] S2N_HCPA_MSG_EXT) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
       (try lhs(concl th) = `read (memory :> bytelist(md,LENGTH(APPEND (tls_u16
         v) (APPEND (REPLICATE 32 (word 0:byte)) (APPEND (tls_vector 1 sid)
         (APPEND (tls_vector 2 (tls_list tls_u16 cs)) (APPEND (tls_vector 1 m)
         (APPEND (tls_extensions es) rest)))))))) s` with _ -> false)
       then ACCEPT_TAC th else failwith "no");
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_pch_view_gcc13_O2; s2n_pch_blob_gcc13_O2; s2n_pch_hview;
              PAIR_EQ; GSYM READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `LENGTH(sid:byte list) MOD 2 EXP 32 = LENGTH sid /\
                (2 * LENGTH(cs:int16 list)) MOD 2 EXP 32 = 2 * LENGTH cs /\
                LENGTH(m:byte list) MOD 2 EXP 32 = LENGTH m /\
                LENGTH(tls_list tls_extension es) < 2 EXP 32` MP_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC MOD_LT) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> s2n_hcpa_binop "<=" th &&
      (try lhand(concl th) = `LENGTH(sid:byte list) + 2 * LENGTH(cs:int16 list)
        + LENGTH(m:byte list) + LENGTH(tls_list tls_extension es) + 40` with _
        -> false))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> s2n_hcpa_binop "<" th &&
      (try rand(concl th) = `2 EXP 24` with _ -> false))) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ARITH_TAC;
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32];
    ABS_TAC THEN ASM_CASES_TAC `k < 21` THEN
    ASM_REWRITE_TAC[COND_CLAUSES] THEN
    REWRITE_TAC[S2N_HCPA_HEXT_EXTENT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      (try lhand(snd(dest_forall(concl th))) = `k < 21` with _ -> false))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      MP_TAC(SPECL [`c:num`; `2808`;
        `word_add md (word(40 + LENGTH(sid:byte list) + 2 * LENGTH(cs:int16
          list) + LENGTH(m:byte list))):int64`;
        `es:tls_exts`; `k:num`; `s:armstate`;
        `word_add (word_add conn (word 2752)) (word(56 + 32 * k)):int64`;
        `word_add (word_add (word_add conn (word 2752)) (word(56 + 32 * k)))
          (word 8):int64`;
        `word_add (word_add conn (word 2752)) (word(56 + 24 + 32 * k)):int64`]
        S2N_HCPA_ENTRY) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
        DISCH_THEN ACCEPT_TAC])];;

let S2N_HCPA_VIEW = prove(s2n_hcpa_view_stmt, s2n_hcpa_view_tac);;

(* a blob of the struct that the parse leaves inside the message block *)

let S2N_HCPA_ELP4_LT = prove
 (`!c k. S2N_HCK_ELP c k 4 < 2 EXP 32`,
  REWRITE_TAC[S2N_HCK_ELP] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ]);;

let S2N_HCPA_WITHIN1 = prove
 (`!(c:num) (off:num) (md:int64) (n:num) (conn:int64) (s:armstate).
     S2N_CHV2_BLOB_IN c off md n /\
     read (memory :> bytes64 (word_add conn (word off))) s =
       word(S2N_HCK_ELP c off 8) /\
     read (memory :> bytes32 (word_add conn (word(off + 8)))) s =
       word(S2N_HCK_ELP c (off + 8) 4)
     ==> s2n_blob_within conn off (md,n) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_BLOB_IN; s2n_blob_within;
    LET_DEF; LET_END_DEF; GSYM S2N_HCPA_ELP_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  REWRITE_TAC[MATCH_MP MOD_LT (SPECL [`c:num`; `off + 8`] S2N_HCPA_ELP4_LT)]
    THEN
  ASM_CASES_TAC `S2N_HCK_ELP c (off + 8) 4 = 0` THENL
   [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]);;

(* the 24 blobs of the struct lie inside the message block *)

let s2n_hcpa_pchin_stmt =
  let ch = "(word_add conn (word 2752))" in
  let blob off = Printf.sprintf "(word_add %s (word %d))" ch off in
  parse_term (Printf.sprintf
"!(conn:int64) (md:int64) (n:num) (s:armstate) (c:num).
    S2N_CHV2_IN c 2752 md n /\\
    read (memory :> bytes64 %s) s = word(S2N_HCK_ELP c 3536 8) /\\
    read (memory :> bytes32 (word_add %s (word 8))) s =
      word(S2N_HCK_ELP c 3544 4) /\\
    read (memory :> bytes64 %s) s = word(S2N_HCK_ELP c 3512 8) /\\
    read (memory :> bytes32 (word_add %s (word 8))) s =
      word(S2N_HCK_ELP c 3520 4) /\\
    read (memory :> bytes64 %s) s = word(S2N_HCK_ELP c 3560 8) /\\
    read (memory :> bytes32 (word_add %s (word 8))) s =
      word(S2N_HCK_ELP c 3568 4) /\\
    (!k. k < 21
         ==> read (memory :> bytes64
                    (word_add %s (word(56 + 32 * k)))) s =
             word(S2N_HCK_ELP c (2808 + 32 * k) 8) /\\
             read (memory :> bytes32
                    (word_add (word_add %s (word(56 + 32 * k))) (word 8))) s =
             word(S2N_HCK_ELP c (2808 + 32 * k + 8) 4))
    ==> s2n_pch_in_gcc13_O2 %s md n (read memory s)"
  (blob 784) (blob 784) (blob 760) (blob 760) (blob 808) (blob 808)
  ch ch ch);;

let S2N_HCPA_BLOB_IN_STEP = prove
 (`!(x:num) (y:num) (md:int64) (n:num).
     x < 2 EXP 32 /\
     (~(x = 0) ==> contained (word y:int64,x) (md,n))
     ==> (~(word x:int32 = word 0) ==> contained (word y:int64,val(word
       x:int32)) (md,n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word x:int32) = x` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
  REWRITE_TAC[]);;

let s2n_hcpa_pchin_blob_tac =
  MATCH_MP_TAC S2N_HCPA_BLOB_IN_STEP THEN
  REWRITE_TAC[S2N_HCPA_ELP4_LT];;

let S2N_HCPA_PCHIN_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_pch_in_gcc13_O2; s2n_pch_blob_in_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CHV2_IN; S2N_CHV2_BLOB_IN; ADD_ASSOC;
                              GSYM S2N_HCPA_ELP_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_conj(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "contained"
                             with _ -> false)) (concl th))) THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC;;

let s2n_hcpa_pchin_named_tac =
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCPA_BLOB_IN_STEP THEN
  CONJ_TAC THENL [REWRITE_TAC[S2N_HCPA_ELP4_LT]; FIRST_ASSUM ACCEPT_TAC];;

let S2N_HCPA_PCHIN = prove(s2n_hcpa_pchin_stmt,
  S2N_HCPA_PCHIN_TAC THEN
  FIRST
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         is_conj(rand(snd(dest_forall(concl th))))
      then STRIP_ASSUME_TAC(MP (SPEC `k:num` th) (ASSUME `k < 21`))
      else failwith "no") THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCPA_BLOB_IN_STEP THEN
    CONJ_TAC THENL
     [REWRITE_TAC[S2N_HCPA_ELP4_LT];
      FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) &&
           can (find_term (fun t -> try fst(dest_const t) = "contained"
                                    with _ -> false)) (concl th)
        then MP_TAC(SPEC `k:num` th) else failwith "no") THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];
    s2n_hcpa_pchin_named_tac]);;

(* the facts about the 21 entries of the table, from the 21 cases *)

let S2N_HCPA_FORALL21 = prove
 (`!(P:num->bool). (!k. k < 21 ==> P k) <=>
     (P 0 /\ P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7 /\ P 8 /\ P 9 /\
      P 10 /\ P 11 /\ P 12 /\ P 13 /\ P 14 /\ P 15 /\ P 16 /\ P 17 /\ P 18 /\
      P 19 /\ P 20)`,
  GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[]);;

(* the normal form of the numeral instances of the address terms *)
let s2n_hcpa_norm =
  DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

let s2n_hcpa_all21 (patt:term) (mk:int -> thm) : thm =
  let inst i =
    let ci = mk_small_numeral i in
    let r = s2n_hcpa_norm (mk_comb(patt, ci)) in
    let m = CONV_RULE s2n_hcpa_norm (mk i) in
    EQ_MP (SYM r) m in
  let conj = end_itlist CONJ (map inst (0--20)) in
  BETA_RULE(EQ_MP (SYM (SPEC patt S2N_HCPA_FORALL21)) conj);;

(* a blob that starts at an offset of the message and ends inside it *)

let S2N_HCPA_WITHIN_EXT = prove
 (`!(conn:int64) (md:int64) (n:num) (s:armstate) (off:num) (x:num) (l:num).
     x + l <= n /\ n < 2 EXP 24 /\
     read (memory :> bytes64 (word_add conn (word off))) s =
       word_add md (word x) /\
     read (memory :> bytes32 (word_add conn (word(off + 8)))) s = word l
     ==> s2n_blob_within conn off (md,n) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_within; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `l MOD 2 EXP 32 = l` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ARITH_RULE `2 EXP 24 <= 2 EXP 32`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISJ2_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add md (word x)) md = word x:int64`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `x MOD 2 EXP 64 = x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ARITH_RULE `2 EXP 24 <= 2 EXP 64`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* an entry of the table that is not NULL is for an extension of the hello *)

let S2N_HCPA_PRES_EXT = prove
 (`!(c:num) (base:int64) (es:tls_exts) (t:int16).
     S2N_CHV2_PEL c 2808 base es /\
     MEM t s2n_supported_extensions_gcc13_O2 /\
     ~(word(S2N_HCK_ELP c (2808 + 32 * s2n_extension_id_gcc13_O2 t) 8):int64 =
       word 0)
     ==> ~(tls_find_ext t es = NONE)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:int16`; `es:tls_exts`] S2N_CHB_FIND_EXT_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[S2N_CHV2_PEL; GSYM S2N_HCPA_ELP_EQ] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "S2N_CHV2_PEL" with _ -> false)) THEN
  DISCH_THEN(MP_TAC o SPEC `s2n_extension_id_gcc13_O2 t`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`t:int16`; `FST(EL j (es:tls_exts))`] S2N_CHB_ID_INJ) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> t = `FST:int16#byte list->int16`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HCPA_ENTRY_ZERO) THEN
    STRIP_TAC THEN
    UNDISCH_TAC `~(word(S2N_HCK_ELP c (2808 + 32 * s2n_extension_id_gcc13_O2 t)
      8):int64 = word 0)` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCPA_IDS = prove
 (`s2n_extension_id_gcc13_O2 (word 43) = 11 /\
   s2n_extension_id_gcc13_O2 (word 51) = 12 /\
   s2n_extension_id_gcc13_O2 (word 0) = 2 /\
   s2n_extension_id_gcc13_O2 (word 16) = 8`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2; s2n_supported_extensions_gcc13_O2;
              s2n_extension_index_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[COND_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCPA_IANAS = prove
 (`S2N_KT_IANA 0 = word 43 /\ S2N_KT_IANA 2 = word 51 /\
   S2N_KT_IANA 4 = word 0 /\ S2N_KT_IANA 5 = word 16`,
  REWRITE_TAC[S2N_KT_IANA] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

(* the presence of the extension of an entry of the table in the numbers *)

let S2N_HCPA_PRES_AT = prove
 (`!(pt:num) (ccx:num) (j:num) (id:num).
     pt = S2N_HCK_ELP ccx 2808 704 /\
     s2n_extension_id_gcc13_O2 (S2N_KT_IANA j) = id /\ id < 21
     ==> (S2N_KT_PRES pt j <=>
          ~(word(S2N_HCK_ELP ccx (2808 + 32 * id) 8):int64 = word 0))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_KT_PRES; s2n_elp_pdata_gcc13_O2; GSYM S2N_HCPA_ELP_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ccx:num`; `2808`; `704`; `32 * id`; `8`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;

let S2N_HCPA_SUBLIST_RAND = prove
 (`!(body:byte list) v (r:byte list) (xx:byte list).
     body = APPEND (tls_u16 v) (APPEND r xx) /\ LENGTH r = 32
     ==> SUB_LIST(2,32) body = r`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `body:byte list` with _ -> false)) THEN
  MP_TAC(ISPECL [`tls_u16 v`; `APPEND (r:byte list) xx`; `0`; `32`]
           S2N_HCPA_SUBLIST_APPEND_RIGHT) THEN
  REWRITE_TAC[LENGTH_TLS_U16; ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:byte list`; `xx:byte list`; `32`] S2N_HCPA_SUBLIST_LEFT)
    THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCPA_LENGTH_BYTELIST = prove
 (`!(a:int64) n (s:armstate). LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read;
              LENGTH_BYTELIST_OF_NUM]);;

(* the length and the bytes of the block of the stored hello *)
let S2N_HCPA_CH_LAYOUT = prove
 (`!(body:byte list) (n:num) (p:int64) (s:armstate) (v:int16) (r:byte list)
     (xx:byte list).
     body = APPEND (tls_u16 v) (APPEND r xx) /\ LENGTH r = 32 /\
     read (memory :> bytelist(p,n)) s = S2N_CHV2_ERASED body
     ==> n = LENGTH body /\
         read (memory :> bytelist(p,LENGTH body)) s =
         APPEND (SUB_LIST(0,2) body)
                (APPEND (REPLICATE 32 (word 0))
                        (SUB_LIST(34,LENGTH body - 34) body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n = LENGTH(body:byte list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:int64`; `n:num`; `s:armstate`] S2N_HCPA_LENGTH_BYTELIST)
     THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`body:byte list`; `v:int16`; `r:byte list`; `xx:byte list`]
             S2N_HCPA_ERASED_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE; LENGTH_TLS_U16] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        (try lhs(concl th) = `body:byte list` with _ -> false)
      then SUBST1_TAC th else failwith "no") THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        (try lhs(concl th) = `read (memory :> bytelist(p,n)) s` with _ ->
          false)
      then MP_TAC th else failwith "no") THEN
    ASM_REWRITE_TAC[S2N_CHV2_ERASED]]);;

(* the address forms of the view are those of the definition *)
let s2n_hcpa_as (target:term) (fact:thm) : thm =
  let r = s2n_hcpa_norm target in
  let f = CONV_RULE s2n_hcpa_norm fact in
  EQ_MP (SYM r) f;;

let S2N_HCPA_GE34 = prove
 (`!(body:byte list) a. LENGTH body = 2 + (32 + a) ==> 34 <= LENGTH body`,
  ARITH_TAC);;

let s2n_hcpa_ch_derive (hs:thm list) : thm =
  let [wf;leq;dec;nn;parsed;chain;pcs;erased;memn;stat;pte;table;pres2;bm] = hs
    in
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 chain in
  let pcs_ = s2n_hcpa_parsed_cs parsed in
  let fl = CONJUNCTS(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[S2N_CHV2_FIELDS; S2N_CHV2_BLOB; GSYM S2N_HCPA_ELP_EQ;
                  option_DISTINCT; option_INJ; IMP_CLAUSES] (el 5 pcs_))) in
  let in_c = CONJUNCTS(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[S2N_CHV2_IN] (el 11 pcs_))) in
  let hello = `ClientHello hv hr hsid hcs hcm (SOME es)` in
  (* the decode of the hello *)
  let dec' = REWRITE_RULE[leq] dec in
  let [len_r;len_sid;len_m;bnd;dist;body_eq] =
    CONJUNCTS(MATCH_MP S2N_CHB_HELLO_BYTES_SOME dec') in
  let msgch = MP (SPECL [`body:byte list`; hello; `hrest:byte list`]
                    S2N_CHB_MSG_CH_HS) (CONJ wf dec') in
  let erased' = REWRITE_RULE[leq] erased in
  let [n_eq; bytes14] =
    CONJUNCTS(MATCH_MP S2N_HCPA_CH_LAYOUT (CONJ body_eq (CONJ len_r erased')))
      in
  let lt24 = MP (prove(`tls_handshake_wf (word 1:byte,body)
      ==> LENGTH(body:byte list) < 2 EXP 24`,
      REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC)) wf in
  let ge34 = MATCH_MP S2N_HCPA_GE34
    (REWRITE_RULE[LENGTH_APPEND; LENGTH_TLS_U16; len_r]
       (AP_TERM `LENGTH:byte list->num` body_eq)) in
  let lt32 = MP (prove(`LENGTH(body:byte list) < 2 EXP 24
      ==> LENGTH body < 2 EXP 32`,
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC)) lt24 in
  (* the raw message *)
  let [r_data; r_size; r_alloc; r_bit] = s2n_hcpa_raw parsed chain pcs in
  let valn name rd =
    EQT_ELIM(REWRITE_CONV[rd; VAL_WORD; DIMINDEX_32;
        MATCH_MP MOD_LT lt32; n_eq]
      (parse_term(Printf.sprintf
        "val (read (memory :> bytes32 (word_add conn (word %d))) s1) = LENGTH \
          (body:byte list)" name))) in
  let b4 = valn 2760 r_size in
  let b5 = valn 2764 r_alloc in
  let b7 = REWRITE_RULE[n_eq] memn in
  (* the blobs inside the block *)
  let rd k w = s2n_hcpa_rd_c0 pcs chain k w in
  let within k in_th =
    let sp = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (SPECL [`c0:num`; mk_small_numeral k; `p:int64`; `n:num`; `conn:int64`;
              `s1:armstate`] S2N_HCPA_WITHIN1) in
    MP sp (CONJ in_th (CONJ (rd k 8) (rd (k + 8) 4))) in
  let sub l = (fun t -> vsubst l t) in
  (* the fields of the hello *)
  let in_sid = el 0 in_c and in_cs = el 1 in_c and in_cm = el 2 in_c in
  let w_sid = within 3536 in_sid and w_cs = within 3512 in_cs
  and w_cm = within 3560 in_cm in
  (* the raw extensions blob *)
  let pel = CONJUNCTS(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[S2N_CHV2_PEL; GSYM S2N_HCPA_ELP_EQ]
      (MP (SPEC `es:tls_exts` (el 14 fl)) (REFL `es:tls_exts`)))) in
  let pel_base = el 2 pel and pel_size = el 3 pel in
  (* the lengths: the message is the fields in order *)
  let lenb = REWRITE_RULE[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
      S2N_CHB_LENGTH_LIST_U16; tls_extensions; len_r]
    (AP_TERM `LENGTH:byte list->num` body_eq) in
  let xl = prove(`LENGTH(body:byte list) =
      2 + (32 + ((1 + LENGTH(hsid:byte list)) +
        ((2 + 2 * LENGTH(hcs:int16 list)) +
         ((1 + LENGTH(hcm:byte list)) +
          ((2 + LENGTH(tls_list tls_extension es)) + LENGTH(hrest:byte
            list))))))
      ==> n = LENGTH body
      ==> (40 + LENGTH hsid + 2 * LENGTH hcs + LENGTH hcm) +
          LENGTH(tls_list tls_extension es) <= n`,
    ARITH_TAC) in
  let xl' = MP (MP xl lenb) n_eq in
  let w_ext = MP (CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (SPECL [`conn:int64`;
    `p:int64`; `n:num`; `s1:armstate`;
      `3480`; `40 + LENGTH(hsid:byte list) + 2 * LENGTH(hcs:int16 list) +
        LENGTH(hcm:byte list)`;
      `LENGTH(tls_list tls_extension es)`] S2N_HCPA_WITHIN_EXT))
    (CONJ xl' (CONJ (REWRITE_RULE[SYM n_eq] lt24)
      (CONJ (REWRITE_RULE[pel_base] (rd 3480 8))
            (REWRITE_RULE[pel_size] (rd 3488 4))))) in
  (* the random *)
  let rb = MP (SPECL [`conn:int64`; `cn:num`; `s1:armstate`; `2776`; `32`]
                 S2N_HCPA_PIECE_BYTES)
    (CONJ pcs (s2n_hcpa_es_cover 2776 32)) in
  let rw1 = s2n_hcpa_cn2_ccp c2eq cn2 2776 32 in
  let rw2 = s2n_hcpa_ccp_ccx kps 2776 32 in
  let rw3 = s2n_hcpa_ccx_c0 cci ccx 2776 32 in
  let rnum = REWRITE_RULE[rw1; rw2; rw3; el 1 fl] rb in
  let bl = SPECL [`word_add conn (word 2776):int64`; `32`; `s1:armstate`]
                 S2N_HCPA_BYTELIST_NUM in
  let rnd_list = REWRITE_RULE[rnum; REWRITE_RULE[len_r]
    (SPEC `hr:byte list` BYTELIST_OF_NUM_OF_BYTELIST)] bl in
  let sl = MATCH_MP S2N_HCPA_SUBLIST_RAND (CONJ body_eq len_r) in
  let b15 = REWRITE_RULE[SYM sl] rnd_list in
  (* the 24 blobs: the numeral instances for the 21 entries *)
  let ent_cache = Array.init 21 (fun i ->
    lazy (rd (2808 + 32 * i) 8, rd (2816 + 32 * i) 4, rd (2832 + 32 * i) 2)) in
  let pat_pchin = `\k. read (memory :> bytes64 (word_add (word_add conn (word
    2752)) (word(56 + 32 * k)))) s1 = word(S2N_HCK_ELP c0 (2808 + 32 * k) 8) /\
                      read (memory :> bytes32 (word_add (word_add (word_add
                        conn (word 2752)) (word(56 + 32 * k))) (word 8))) s1 =
                        word(S2N_HCK_ELP c0 (2808 + 32 * k + 8) 4)` in
  let pat_view = `\k. read (memory :> bytes64 (word_add (word_add conn (word
    2752)) (word(56 + 32 * k)))) s1 = word(S2N_HCK_ELP c0 (2808 + 32 * k) 8) /\
                     read (memory :> bytes32 (word_add (word_add (word_add conn
                       (word 2752)) (word(56 + 32 * k))) (word 8))) s1 =
                       word(S2N_HCK_ELP c0 (2808 + 32 * k + 8) 4) /\
                     read (memory :> bytes16 (word_add (word_add conn (word
                       2752)) (word(56 + 24 + 32 * k)))) s1 = word(S2N_HCK_ELP
                       c0 (2808 + 32 * k + 24) 2)` in
  let all_pchin = s2n_hcpa_all21 pat_pchin (fun i ->
    let (a,b,c) = Lazy.force ent_cache.(i) in CONJ a b) in
  let all_view = s2n_hcpa_all21 pat_view (fun i ->
    let (a,b,c) = Lazy.force ent_cache.(i) in CONJ a (CONJ b c)) in
  let asf target fact = s2n_hcpa_as target fact in
  (* pch_in *)
  let pi_inst = SPECL [`conn:int64`; `p:int64`; `n:num`; `s1:armstate`;
                       `c0:num`] S2N_HCPA_PCHIN in
  let pi_ants = conjuncts (lhand (concl pi_inst)) in
  let pi_facts = [el 11 pcs_;
                  asf (el 1 pi_ants) (rd 3536 8);
                  asf (el 2 pi_ants) (rd 3544 4);
                  asf (el 3 pi_ants) (rd 3512 8);
                  asf (el 4 pi_ants) (rd 3520 4);
                  asf (el 5 pi_ants) (rd 3560 8);
                  asf (el 6 pi_ants) (rd 3568 4);
                  all_pchin] in
  let b16 = MP pi_inst (end_itlist CONJ pi_facts) in
  (* the view *)
  let vw_inst = SPECL [`conn:int64`; `p:int64`; `s1:armstate`; `c0:num`;
                       `hv:int16`; `hr:byte list`; `hsid:byte list`;
                       `hcs:int16 list`; `hcm:byte list`; `es:tls_exts`;
                       `hrest:byte list`] S2N_HCPA_VIEW in
  let vw_ants = conjuncts (lhand (concl vw_inst)) in
  let lt_msg_t = el 1 vw_ants in
  let lenmsg = EQT_ELIM(REWRITE_CONV[body_eq; LENGTH_APPEND; LENGTH_REPLICATE;
      LENGTH_TLS_U16; len_r] (mk_eq(lhand lt_msg_t, `LENGTH(body:byte list)`)))
        in
  let lt_msg = EQ_MP (SYM (REWRITE_CONV[lenmsg] lt_msg_t)) lt24 in
  let erased_eq = MATCH_MP S2N_HCPA_ERASED_EQ (CONJ body_eq len_r) in
  let e_th = REWRITE_RULE[erased_eq; n_eq; SYM lenmsg] erased' in
  let ver = asf (el 3 vw_ants)
    (REWRITE_RULE[SYM(ISPEC `hv:int16` s2n_pch_version_gcc13_O2)]
      (REWRITE_RULE[el 0 fl] (rd 3584 1))) in
  let rnd = asf (el 4 vw_ants) rnd_list in
  let fld k n_ f = asf (el k vw_ants) (REWRITE_RULE[f] (rd n_ (if k mod 2 = 1
    then 8 else 4))) in
  let sidp = fld 5 3536 (el 2 fl) and sids = fld 6 3544 (el 3 fl) in
  let csp = fld 7 3512 (el 6 fl) and css = fld 8 3520 (el 7 fl) in
  let cmp = fld 9 3560 (el 10 fl) and cms = fld 10 3568 (el 11 fl) in
  let pel_th = MP (SPEC `es:tls_exts` (el 14 fl)) (REFL `es:tls_exts`) in
  let b22 = MP vw_inst (end_itlist CONJ
    [len_r; lt_msg; e_th; ver; rnd; sidp; sids; csp; css; cmp; cms; pel_th;
     all_view]) in
  (* the bitmap of the extensions received *)
  let bm_cn = MP (SPECL [`conn:int64`; `cn:num`; `s1:armstate`; `83`; `3`]
                    S2N_HCPA_PIECE_BYTES) (CONJ pcs (s2n_hcpa_es_cover 83 3))
                      in
  let bm_rd = REWRITE_RULE[s2n_hcpa_cn1_ccp cn1 83 3] bm_cn in
  let stat_all = el 1 (CONJUNCTS(REWRITE_RULE[S2N_KT_STATIC] stat)) in
  let iana_eq j = CONJUNCT1(MP (SPEC (mk_small_numeral j) stat_all)
    (s2n_hcpa_arith (Printf.sprintf "%d < 20" j))) in
  let ianas = CONJUNCTS S2N_HCPA_IANAS in
  let ids = CONJUNCTS S2N_HCPA_IDS in
  let bmj j = MP (SPEC (mk_small_numeral j) bm)
    (s2n_hcpa_arith (Printf.sprintf "%d < 20 /\\ ~(%d = 14)" j j)) in
  let bm_odd j = REWRITE_RULE[SYM bm_rd]
    (REWRITE_RULE (iana_eq j :: ianas) (bmj j)) in
  let tab = CONJUNCTS(REWRITE_RULE[S2N_KT_TABLE] table) in
  let pres0 = el 0 tab in
  let b17 = EQ_MP (SYM (bm_odd 0)) pres0 in
  let b18 = EQ_MP (SYM (bm_odd 2)) pres2 in
  let pel_th = MP (SPEC `es:tls_exts` (el 14 fl)) (REFL `es:tls_exts`) in
  let acc_ext = find (fun th -> can (find_term (fun t -> try fst(dest_const t)
    = "tls_ch_ext" with _ -> false)) (concl th))
    (CONJUNCTS(SPEC hello S2N_CHB_REPAIR_ACCESSORS)) in
  let acc_ext' = SPEC `word 0:int16` acc_ext in
  ignore acc_ext';
  let ext_present j id tval odd_t =
    let pres = EQ_MP (bm_odd j) (ASSUME odd_t) in
    let idj = EQT_ELIM(REWRITE_CONV (ianas @ ids)
      (parse_term(Printf.sprintf "s2n_extension_id_gcc13_O2 (S2N_KT_IANA %d) \
        = %d" j id))) in
    let pa = MP (SPECL [`pt:num`; `ccx:num`; mk_small_numeral j;
      mk_small_numeral id]
                   S2N_HCPA_PRES_AT)
      (CONJ pte (CONJ idj (s2n_hcpa_arith (Printf.sprintf "%d < 21" id)))) in
    let nz0 = CONV_RULE NUM_REDUCE_CONV (EQ_MP pa pres) in
    let nz = REWRITE_RULE[s2n_hcpa_ccx_c0 cci ccx (2808 + 32 * id) 8] nz0 in
    let pe = SPECL [`c0:num`; `word_add p (word(40 + LENGTH(hsid:byte list) + 2
      * LENGTH(hcs:int16 list) + LENGTH(hcm:byte list))):int64`; `es:tls_exts`;
      tval]
               S2N_HCPA_PRES_EXT in
    let pe_ants = conjuncts (lhand (concl pe)) in
    let mem_t = EQT_ELIM((REWRITE_CONV[s2n_supported_extensions_gcc13_O2; MEM]
      THENC
         DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV[]) (el 1 pe_ants)) in
    let nz_t = EQ_MP (SYM ((REWRITE_CONV ids THENC NUM_REDUCE_CONV) (el 2
      pe_ants))) nz in
    let nf = MP pe (CONJ pel_th (CONJ mem_t nz_t)) in
    let tgt = parse_term(Printf.sprintf "~(tls_ch_ext (tls_ch_repair \
      (ClientHello hv hr hsid hcs hcm (SOME es))) (%s) = NONE)" (string_of_term
      tval)) in
    let r = REWRITE_CONV[SPEC tval acc_ext; tls_ch_ext] tgt in
    DISCH odd_t (EQ_MP (SYM r) nf) in
  let b19 = ext_present 4 2 `word 0:int16`
    `ODD(read (memory :> bytes(word_add conn (word 83),3)) s1 DIV
         2 EXP s2n_extension_id_gcc13_O2 (word 0))` in
  let b20 = ext_present 5 8 `word 16:int16`
    `ODD(read (memory :> bytes(word_add conn (word 83),3)) s1 DIV
         2 EXP s2n_extension_id_gcc13_O2 (word 16))` in
  let w1 = REWRITE_RULE[n_eq] in
  let b = SPECL [`conn:int64`; `live:H->(int64#num)list`; `h1:H`;
                 `tr:tls_ev list`; `body:byte list`;
                 `tls_ch_repair (ClientHello hv hr hsid hcs hcm (SOME es))`;
                 `p:int64`; `LENGTH(body:byte list)`; hello; `hrest:byte list`;
                 `s1:armstate`] S2N_HCP_INT_CH in
  MP b (end_itlist CONJ
    [ge34; lt24; msgch; r_data; b4; b5; SPEC `LENGTH(body:byte list)` LE_REFL;
     b7; b7; r_bit; w1 w_ext; w1 w_cs; w1 w_sid; w1 w_cm; bytes14; b15;
     w1 b16; b17; b18; b19; b20; dec'; b22; msgch]);;



(* ------------------------------------------------------------------------- *)
(* The server name: the matches, the first byte of the name and the data of  *)
(* the extension.                                                            *)
(* ------------------------------------------------------------------------- *)
let s2n_hcpa_sni_derive (hs:thm list) : thm =
  let [hf1; hc0e; hwf; hleq; hdec; hnn; hmsg; hparsed; hchain; hpcs;
       hstat; hpte; hdj; hn2; hn3; hsnlen; hsnnum; hcn1440; hwin2; hlen;
       hptr; hdc0; hdc1; hrn] = hs in
  let (pk,cci,ccx,kps,c2eq,cn1,cn2) = s2n_hcpa_chain8 hchain in
  let hello = `ClientHello hv hr hsid hcs hcm (SOME es)` in
  let rdb s k = parse_term(Printf.sprintf
    "read (memory :> bytes8 (word_add conn (word %d))) %s" k s) in
  let wordb = `word:num->byte` in
  (* the name byte at the exit and at the entry *)
  let bs1 = REWRITE_RULE[s2n_hcpa_cn2_ccp c2eq cn2 2128 1]
              (s2n_hcpa_pc_rd hpcs 1 2128) in
  let bs0 = s2n_hcpa_num_rd hc0e 1 2128 in
  let cc2128 = s2n_hcpa_ccx_c0e pk cci ccx 2128 1 in
  let b0t = rdb "s0" 2128 and b1t = rdb "s1" 2128 in
  let fx0t = rdb "s0" 1504 and fw0t = rdb "s0" 1505 in
  let fx1t = rdb "s1" 1504 and fw1t = rdb "s1" 1505 in
  (* the unfolded entry invariant *)
  let f1c = CONJUNCTS(REWRITE_RULE[s2n_int_fresh; LET_DEF; LET_END_DEF] hf1) in
  let f0 = el 0 f1c and f10 = el 10 f1c and f11 = el 11 f1c in
  let heii = el 12 f1c in
  let chs0t = lhand(concl f0) in
  let k1 = DISCH chs0t
    (find (fun th -> try concl th = mk_eq(b0t,`word 0:byte`) with _ -> false)
       (CONJUNCTS(MP f0 (ASSUME chs0t)))) in
  let mcht = `tls_ms_ch (tls_ev_msgs tr)` in
  let nm0 = MP (SPECL [b0t; chs0t; `ch:tls_client_hello`; mcht]
                  S2N_HCPA_SNI_NM0) (CONJ k1 (CONJ heii hrn)) in
  (* the data of the hello: ch is the repaired hello *)
  let dec' = REWRITE_RULE[hleq] hdec in
  let msgch = MP (SPECL [`body:byte list`; hello; `hrest:byte list`]
                    S2N_CHB_MSG_CH_HS) (CONJ hwf dec') in
  let hch = REWRITE_RULE[option_INJ] (TRANS (SYM hmsg) msgch) in
  let acc_ext = find (fun th -> can (find_term (fun t ->
      try fst(dest_const t) = "tls_ch_ext" with _ -> false)) (concl th))
    (CONJUNCTS(SPEC hello S2N_CHB_REPAIR_ACCESSORS)) in
  let ext0 = EQT_ELIM(REWRITE_CONV[hch; SPEC `word 0:int16` acc_ext;
    tls_ch_ext]
    `tls_ch_ext ch (word 0) = tls_find_ext (word 0) es`) in
  (* the extension of the server name is in the table *)
  let pcs_ = s2n_hcpa_parsed_cs hparsed in
  let fl = CONJUNCTS(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[S2N_CHV2_FIELDS; S2N_CHV2_BLOB; GSYM S2N_HCPA_ELP_EQ;
                  option_DISTINCT; option_INJ; IMP_CLAUSES] (el 5 pcs_))) in
  let pel_th = MP (SPEC `es:tls_exts` (el 14 fl)) (REFL `es:tls_exts`) in
  let ianas = CONJUNCTS S2N_HCPA_IANAS in
  let ids = CONJUNCTS S2N_HCPA_IDS in
  let prest = `S2N_KT_PRES pt 4` in
  let pres = ASSUME prest in
  let idj = EQT_ELIM(REWRITE_CONV (ianas @ ids)
    `s2n_extension_id_gcc13_O2 (S2N_KT_IANA 4) = 2`) in
  let pa = MP (SPECL [`pt:num`; `ccx:num`; `4`; `2`] S2N_HCPA_PRES_AT)
    (CONJ hpte (CONJ idj (s2n_hcpa_arith "2 < 21"))) in
  let nz0 = CONV_RULE NUM_REDUCE_CONV (EQ_MP pa pres) in
  let nz = REWRITE_RULE[s2n_hcpa_ccx_c0 cci ccx (2808 + 32 * 2) 8] nz0 in
  let pe = SPECL [`c0:num`; `word_add p (word(40 + LENGTH(hsid:byte list) + 2 *
    LENGTH(hcs:int16 list) + LENGTH(hcm:byte list))):int64`; `es:tls_exts`;
    `word 0:int16`]
             S2N_HCPA_PRES_EXT in
  let pe_ants = conjuncts (lhand (concl pe)) in
  let mem_t = EQT_ELIM((REWRITE_CONV[s2n_supported_extensions_gcc13_O2; MEM]
    THENC
       DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV[]) (el 1 pe_ants)) in
  let nz_t = EQ_MP (SYM ((REWRITE_CONV ids THENC NUM_REDUCE_CONV) (el 2
    pe_ants))) nz in
  let nf = MP pe (CONJ pel_th (CONJ mem_t nz_t)) in
  let find_t = MP (SPECL [`es:tls_exts`; `word 0:int16`] S2N_HCPA_EXTD_FIND) nf
    in
  let stat_c = CONJUNCTS(REWRITE_RULE[S2N_KT_STATIC] hstat) in
  let nx20 = el 0 stat_c and stat_all = el 1 stat_c in
  let iana4 = CONJUNCT1(MP (SPEC `4` stat_all) (s2n_hcpa_arith "4 < 20")) in
  let lt4 = EQT_ELIM((REWRITE_CONV[nx20] THENC NUM_REDUCE_CONV) `4 < nx`) in
  let d4 = REWRITE_RULE[el 2 ianas] (REWRITE_RULE[iana4] (MP (SPEC `4` hdj)
    lt4)) in
  let extd = TRANS ext0 (REWRITE_RULE[SYM d4] find_t) in
  let k5 = (let a = `S2N_KT_PRES pt 4 /\ (?h r. s2n_get_server_name_gcc13_O2 (d
    4) = SOME(h,r) /\ ~(h = []) /\ LENGTH h < 256)` in
            DISCH a (PROVE_HYP (CONJUNCT1(ASSUME a)) extd)) in
  (* the byte at the exit *)
  let hn2' = REWRITE_RULE[SYM bs1] hn2 in
  let nota = `~(S2N_KT_PRES pt 4 /\ (?h r. s2n_get_server_name_gcc13_O2 (d 4) =
    SOME(h,r) /\ ~(h = []) /\ LENGTH h < 256))` in
  let k7 = DISCH nota
    (TRANS bs1 (TRANS (AP_TERM wordb (MP hn3 (ASSUME nota)))
       (TRANS (AP_TERM wordb cc2128) (SYM bs0)))) in
  (* the flags: the window is that of the entry when the name is empty *)
  let b1z = mk_eq(b1t, `word 0:byte`) in
  let z = ASSUME b1z in
  let hdn = TRANS (MP (SPECL [`sn:byte list`; `ccp:num`; `2128`]
    S2N_HCPA_SN_HD)
                     (CONJ hsnlen hsnnum))
                  (SYM bs1) in
  let hd0 = TRANS hdn z in
  let weq = TRANS hwin2 (MP (SPECL [`sn:byte list`; `mfound:byte list->bool`;
       `mval:byte list->byte list`; `S2N_HCK_ELP ccp 1440 66`]
         S2N_HCPA_WIN_ZERO) hd0) in
  let flag_eq off =
    let off' = off - 1440 in
    let rd1 = s2n_hcpa_pc_rd hpcs 1 off in
    let sub = MP (SPECL [`cn:num`; `1440`; `66`; mk_small_numeral off; `1`]
                    S2N_HCK_ELP_SUB) (s2n_hcpa_arith (Printf.sprintf
                    "1440 <= %d /\\ %d + 1 <= 1440 + 66" off off)) in
    let sub' = CONV_RULE(DEPTH_CONV NUM_SUB_CONV) (REWRITE_RULE[hcn1440] sub)
      in
    let e2 = MP (SPECL [`ccp:num`; `1440`; `66`; mk_small_numeral off'; `1`]
                   S2N_HCK_ELP_ELP) (s2n_hcpa_arith (Printf.sprintf "%d + 1 \
                     <= 66" off')) in
    let e2' = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) e2 in
    let k1_ = s2n_hcpa_ccp_ccx kps off 1 in
    let k2_ = s2n_hcpa_ccx_c0e pk cci ccx off 1 in
    let rd0 = s2n_hcpa_num_rd hc0e 1 off in
    REWRITE_RULE[sub'; weq; e2'; k1_; k2_; SYM rd0] rd1 in
  let k8 = DISCH b1z (CONJ (flag_eq 1504) (flag_eq 1505)) in
  let core = MP (SPECL [b0t; b1t; fx0t; fw0t; fx1t; fw1t; `d 4:byte list`;
                        prest; `ch:tls_client_hello`] S2N_HCPA_SNI_CORE)
     (end_itlist CONJ [nm0; f11; k5; hn2'; k7; k8]) in
  (* the pointers *)
  let all_to_univ f =
    let q = rand(rator(concl f)) in
    let e = BETA_RULE(SPEC q S2N_HCPA_FORALL8) in
    let conj = CONV_RULE(REWRITE_CONV[ALL] THENC DEPTH_CONV BETA_CONV) f in
    EQ_MP (SYM e) conj in
  let hent = all_to_univ f10 in
  let hwin0 = TRANS (s2n_hcpa_ccp_ccx kps 1440 66)
                    (s2n_hcpa_ccx_c0e pk cci ccx 1440 66) in
  let cfg_s1 = s2n_hcpa_pc_rd hpcs 8 8 in
  let cfg_c = TRANS (s2n_hcpa_cn1_ccp cn1 8 8)
    (TRANS (s2n_hcpa_ccp_ccx kps 8 8) (s2n_hcpa_ccx_c0e pk cci ccx 8 8)) in
  let cfg_s0 = s2n_hcpa_num_rd hc0e 8 8 in
  let hcfg = TRANS cfg_s1 (TRANS (AP_TERM `word:num->int64` cfg_c) (SYM
    cfg_s0)) in
  let ptrs = MP (SPECL [`conn:int64`; `s0:armstate`; `s1:armstate`; `c0e:num`;
                        `ccp:num`; `cn:num`; `win2:num`; `sn:byte list`;
                        `mfound:byte list->bool`; `mval:byte list->byte list`;
                        `dc:num->int64`] S2N_HCPA_PTRS)
    (end_itlist CONJ [hpcs; hcn1440; hwin2; hc0e; hwin0; hlen; hptr; hent;
                      hdc0; hdc1; hcfg]) in
  let (kv,bd) = dest_forall (concl ptrs) in
  let q = mk_abs(kv, rand bd) in
  let e = BETA_RULE(SPEC q S2N_HCPA_FORALL8) in
  let conj = EQ_MP e ptrs in
  let allq = list_mk_comb(`ALL:(num->bool)->(num)list->bool`,
               [q; `[0;1;2;3;4;5;6;7]`]) in
  let all8 = EQ_MP (SYM ((REWRITE_CONV[ALL] THENC DEPTH_CONV BETA_CONV) allq))
    conj in
  CONJ all8 core;;



(* ------------------------------------------------------------------------- *)
(* The lemmas.                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_hcpa_prove stmt derive =
  prove(stmt,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM S2N_HCPA_ELP_EQ; GSYM S2N_HCPA_SPLICE_EQ] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN ACCEPT_TAC(derive (CONJUNCTS
      th))));;

(* the lemmas whose hello has extensions: the statement says ~(hes = NONE)   *)
(* as its conjunct n, which is the case of hes = SOME es                     *)

let s2n_hcpa_prove_es stmt n derive =
  prove(stmt,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM S2N_HCPA_ELP_EQ; GSYM S2N_HCPA_SPLICE_EQ] THEN
    DISCH_THEN(fun th ->
      DISJ_CASES_THEN2
        (fun e -> fun g ->
           ACCEPT_TAC (CONTR (snd g)
             (MP (NOT_ELIM (el n (CONJUNCTS th))) e)) g)
        (X_CHOOSE_THEN `es:tls_exts` (fun e ->
           ACCEPT_TAC (derive (map (REWRITE_RULE[e]) (CONJUNCTS th)))))
        (ISPEC `hes:tls_exts option` (cases "option"))));;

let S2N_HCPA_MISC = s2n_hcpa_prove S2N_HCPA_MISC_STMT s2n_hcpa_misc_derive;;

let S2N_HCPA_FIELDS_IN =
  s2n_hcpa_prove S2N_HCPA_FIELDS_IN_STMT s2n_hcpa_fi_derive;;

let S2N_HCPA_FL_POS =
  s2n_hcpa_prove S2N_HCPA_FL_POS_STMT s2n_hcpa_flp_derive;;

let S2N_HCPA_CFG_OK_T =
  s2n_hcpa_prove S2N_HCPA_CFG_OK_T_STMT s2n_hcpa_cfgt_derive;;

let S2N_HCPA_BUFS = s2n_hcpa_prove S2N_HCPA_BUFS_STMT s2n_hcpa_bufs_derive;;

let S2N_HCPA_SID = s2n_hcpa_prove S2N_HCPA_SID_STMT s2n_hcpa_sid_derive;;

let S2N_HCPA_OUT = s2n_hcpa_prove S2N_HCPA_OUT_STMT s2n_hcpa_out_derive;;

let S2N_HCPA_RAW = s2n_hcpa_prove S2N_HCPA_RAW_STMT s2n_hcpa_raw_derive;;

let S2N_HCPA_HEAP = s2n_hcpa_prove S2N_HCPA_HEAP_STMT s2n_hcpa_heap_derive;;

let S2N_HCPA_HASHES =
  s2n_hcpa_prove S2N_HCPA_HASHES_STMT s2n_hcpa_hashes_derive;;

let S2N_HCPA_KEX = s2n_hcpa_prove S2N_HCPA_KEX_STMT s2n_hcpa_kex_derive;;

let S2N_HCPA_FRESH =
  s2n_hcpa_prove S2N_HCPA_FRESH_STMT s2n_hcpa_fresh_derive;;

let S2N_HCPA_CH = s2n_hcpa_prove_es S2N_HCPA_CH_STMT 3 s2n_hcpa_ch_derive;;

let S2N_HCPA_SNI = s2n_hcpa_prove_es S2N_HCPA_SNI_STMT 5 s2n_hcpa_sni_derive;;
