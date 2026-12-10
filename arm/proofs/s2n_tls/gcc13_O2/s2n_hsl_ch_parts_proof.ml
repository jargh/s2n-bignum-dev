(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The proofs of s2n_hsl_ch_parts_spec.ml: the post conversion of the        *)
(* handler of the ClientHello (package D3a). The helper lemmas have the      *)
(* prefix S2N_HCP_: the arithmetic of the agreement of two states on the     *)
(* bytes of the connection (S2N_HCP_AGREE: a read of any width inside a      *)
(* piece is a read of the piece), the finite lemma over the handshake types, *)
(* and the structure of the messages of the trace after the hello.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* A sub-range of equal bytes, and the equalities of reads of a connection   *)
(* that agree on the pieces S2N_HCP_GAPS.                                    *)
(* ------------------------------------------------------------------------- *)

(* a sub-range of equal bytes *)
let S2N_HCP_BYTES_SUB = prove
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

let S2N_HCP_AGREE_BYTES = prove
 (`!conn s0 s1 k l.
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k l
     ==> read (memory :> bytes(word_add conn (word k),l)) s1 =
         read (memory :> bytes(word_add conn (word k),l)) s0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HCP_AGREE; S2N_HCP_GAPEX; GSYM EX_MEM; GSYM ALL_MEM;
              EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCP_BYTES_SUB THEN
  EXISTS_TAC `p1:num` THEN EXISTS_TAC `p2:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p1:num`; `p2:num`]) THEN ASM_REWRITE_TAC[]);;

(* dev2: widths and the AGREE rewriting *)

let S2N_HCP_RB8 = prove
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

let S2N_HCP_RB16 = prove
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

let S2N_HCP_RB32 = prove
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

let S2N_HCP_RB64 = prove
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
let S2N_HCP_BYTES_AS_WORD = prove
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
                  `0`; `s:armstate`] S2N_HCP_RB8);
    MP_TAC(SPECL [`a:int64`; `2`; `read (memory :> bytes(a:int64,2)) s`;
                  `0`; `s:armstate`] S2N_HCP_RB16);
    MP_TAC(SPECL [`a:int64`; `4`; `read (memory :> bytes(a:int64,4)) s`;
                  `0`; `s:armstate`] S2N_HCP_RB32);
    MP_TAC(SPECL [`a:int64`; `8`; `read (memory :> bytes(a:int64,8)) s`;
                  `0`; `s:armstate`] S2N_HCP_RB64)] THEN
  REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; EXP; DIV_1; ARITH]);;

let S2N_HCP_AGREE_WIDTH = prove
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
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_AGREE_BYTES) THEN
  REWRITE_TAC[S2N_HCP_BYTES_AS_WORD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* dev3: bytelist, the keep tactic *)

let S2N_HCP_AGREE_BYTELIST = prove
 (`!conn s0 s1 k l.
     S2N_HCP_AGREE conn s0 s1 /\ S2N_HCP_GAPEX k l
     ==> read (memory :> bytelist(word_add conn (word k),l)) s1 =
         read (memory :> bytelist(word_add conn (word k),l)) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_AGREE_BYTES) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the conversion that decides S2N_HCP_GAPEX k l for numerals *)
let s2n_hcp_gapconv =
  REWRITE_CONV[S2N_HCP_GAPEX; S2N_HCP_GAPS; EX] THENC NUM_REDUCE_CONV THENC
  REWRITE_CONV[];;

let s2n_hcp_width_lemmas = CONJUNCTS S2N_HCP_AGREE_WIDTH;;

(* the equation read s1 = read s0 for a read of the connection that the
   agreement covers; fails if the field is touched *)
let s2n_hcp_agree_eq (agr:thm) (t:term) : thm =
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
           let side = s2n_hcp_gapconv
             (mk_comb(mk_comb(`S2N_HCP_GAPEX`,kk),mk_small_numeral w)) in
           MP (SPECL [conn;s0;s1;kk] (el i s2n_hcp_width_lemmas))
              (CONJ agr (EQ_MP (SYM side) TRUTH))
       | Comb(Const(b,_),Comb(Comb(Const(",",_),
              Comb(Comb(Const("word_add",_),c),Comb(Const("word",_),kk))),ll))
           when c = conn && is_numeral kk && is_numeral ll &&
                mem b ["bytes";"bytelist"] ->
           let side = s2n_hcp_gapconv
             (mk_comb(mk_comb(`S2N_HCP_GAPEX`,kk),ll)) in
           MP (SPECL [conn;s0;s1;kk;ll]
                (if b = "bytes" then S2N_HCP_AGREE_BYTES
                 else S2N_HCP_AGREE_BYTELIST))
              (CONJ agr (EQ_MP (SYM side) TRUTH))
       | _ -> failwith "no match")
  | _ -> failwith "no match";;

(* rewrite the goal with the equations of all the reads that agree *)
let S2N_HCP_KEEP_TAC : tactic =
  fun (asl,w) ->
    let agr = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(rator(concl th))))) = "S2N_HCP_AGREE"
      with Failure _ -> false) asl) in
    let reads = setify(find_terms (fun t ->
      try ignore(s2n_hcp_agree_eq agr t); true with Failure _ -> false) w) in
    let eqs = map (s2n_hcp_agree_eq agr) reads in
    REWRITE_TAC eqs (asl,w);;


(* ------------------------------------------------------------------------- *)
(* The equalities of reads inside a block that the chain keeps.              *)
(* ------------------------------------------------------------------------- *)

(* dev5: blocks that are kept, and the keep tactic v2 *)

let S2N_HCP_BLK_BYTES = prove
 (`!(p:int64) n k l (s0:armstate) (s1:armstate).
     read (memory :> bytes(p,n)) s1 = read (memory :> bytes(p,n)) s0 /\
     k + l <= n
     ==> read (memory :> bytes(word_add p (word k),l)) s1 =
         read (memory :> bytes(word_add p (word k),l)) s0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:int64`; `0`; `n:num`; `k:num`; `l:num`; `s0:armstate`;
                `s1:armstate`] S2N_HCP_BYTES_SUB) THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let s2n_hcp_blk_width_tac rb =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:int64`; `n:num`;
                `read (memory :> bytes(p:int64,n)) s1`; `k:num`;
                `s1:armstate`] rb) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`p:int64`; `n:num`;
                `read (memory :> bytes(p:int64,n)) s0`; `k:num`;
                `s0:armstate`] rb) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[];;

let S2N_HCP_BLK_W8 = prove
 (`!(p:int64) n k s0 s1.
     read (memory :> bytes(p,n)) s1 = read (memory :> bytes(p,n)) s0 /\
     k + 1 <= n
     ==> read (memory :> bytes8 (word_add p (word k))) s1 =
         read (memory :> bytes8 (word_add p (word k))) s0`,
  s2n_hcp_blk_width_tac S2N_HCP_RB8);;

let S2N_HCP_BLK_W16 = prove
 (`!(p:int64) n k s0 s1.
     read (memory :> bytes(p,n)) s1 = read (memory :> bytes(p,n)) s0 /\
     k + 2 <= n
     ==> read (memory :> bytes16 (word_add p (word k))) s1 =
         read (memory :> bytes16 (word_add p (word k))) s0`,
  s2n_hcp_blk_width_tac S2N_HCP_RB16);;

let S2N_HCP_BLK_W32 = prove
 (`!(p:int64) n k s0 s1.
     read (memory :> bytes(p,n)) s1 = read (memory :> bytes(p,n)) s0 /\
     k + 4 <= n
     ==> read (memory :> bytes32 (word_add p (word k))) s1 =
         read (memory :> bytes32 (word_add p (word k))) s0`,
  s2n_hcp_blk_width_tac S2N_HCP_RB32);;

let S2N_HCP_BLK_W64 = prove
 (`!(p:int64) n k s0 s1.
     read (memory :> bytes(p,n)) s1 = read (memory :> bytes(p,n)) s0 /\
     k + 8 <= n
     ==> read (memory :> bytes64 (word_add p (word k))) s1 =
         read (memory :> bytes64 (word_add p (word k))) s0`,
  s2n_hcp_blk_width_tac S2N_HCP_RB64);;

let S2N_HCP_BLK_BYTELIST = prove
 (`!(p:int64) n k l s0 s1.
     read (memory :> bytes(p,n)) s1 = read (memory :> bytes(p,n)) s0 /\
     k + l <= n
     ==> read (memory :> bytelist(word_add p (word k),l)) s1 =
         read (memory :> bytelist(word_add p (word k),l)) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_BLK_BYTES) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the equation for a read inside a kept block *)
let s2n_hcp_blk_eq (blk:thm) (t:term) : thm =
  let (lhs0,s0r) = dest_eq(concl blk) in
  let (p,n,s1) = (match lhs0 with
      Comb(Comb(Const("read",_),
                Comb(Comb(Const(":>",_),Const("memory",_)),
                     Comb(Const("bytes",_),Comb(Comb(Const(",",_),p),n)))),
           st) -> (p,n,st)
    | _ -> failwith "blk") in
  let s0 = (match s0r with Comb(_,st) -> st | _ -> failwith "blk") in
  if not(is_numeral n) then failwith "blk n" else
  let le w kk =
    let c = mk_binop `(<=):num->num->bool`
              (mk_binop `(+):num->num->num` kk (mk_small_numeral w)) n in
    EQT_ELIM(NUM_REDUCE_CONV c) in
  match t with
    Comb(Comb(Const("read",_),
              Comb(Comb(Const(":>",_),Const("memory",_)),comp)),st)
      when st = s1 ->
      (match comp with
         Comb(Const(b,_),Comb(Comb(Const("word_add",_),pp),
                              Comb(Const("word",_),kk)))
           when pp = p && is_numeral kk &&
                mem b ["bytes8";"bytes16";"bytes32";"bytes64"] ->
           let (lem,w) = (match b with
              "bytes8" -> (S2N_HCP_BLK_W8,1) | "bytes16" -> (S2N_HCP_BLK_W16,2)
            | "bytes32" -> (S2N_HCP_BLK_W32,4) | _ -> (S2N_HCP_BLK_W64,8)) in
           MP (SPECL [p;n;kk;s0;s1] lem) (CONJ blk (le w kk))
       | Comb(Const(b,_),Comb(Comb(Const(",",_),
              Comb(Comb(Const("word_add",_),pp),Comb(Const("word",_),kk))),ll))
           when pp = p && is_numeral kk && is_numeral ll &&
                mem b ["bytes";"bytelist"] ->
           let c = mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num` kk ll) n in
           MP (SPECL [p;n;kk;ll;s0;s1]
                (if b = "bytes" then S2N_HCP_BLK_BYTES
                 else S2N_HCP_BLK_BYTELIST))
              (CONJ blk (EQT_ELIM(NUM_REDUCE_CONV c)))
       | _ -> failwith "no match")
  | _ -> failwith "no match";;

(* the keep tactic v2: AGREE and the kept blocks among the assumptions *)
let S2N_HCP_KEEP2_TAC : tactic =
  fun (asl,w) ->
    let agrs = filter (fun th ->
      try fst(dest_const(rator(rator(rator(concl th))))) = "S2N_HCP_AGREE"
      with Failure _ -> false) (map snd asl) in
    let blks = filter (fun th ->
      try (match concl th with
            Comb(Comb(Const("=",_),
              Comb(Comb(Const("read",_),
                    Comb(Comb(Const(":>",_),Const("memory",_)),
                         Comb(Const("bytes",_),_))),_)),_) -> true
          | _ -> false) with Failure _ -> false) (map snd asl) in
    let eqf t =
      tryfind (fun f -> f t)
        (map (fun a -> s2n_hcp_agree_eq a) agrs @
         map (fun b -> s2n_hcp_blk_eq b) blks) in
    let reads = setify(find_terms (fun t ->
      try ignore(eqf t); true with Failure _ -> false) w) in
    if reads = [] then failwith "S2N_HCP_KEEP2_TAC: no read" else
    REWRITE_TAC (map eqf reads) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The messages of the trace after the hello, and the events in flight.      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_EV_MSGS_APPEND = prove
 (`!tr r m. tls_ev_msgs (APPEND tr [EvMsg r m]) =
            APPEND (tls_ev_msgs tr) [m]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_msgs] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_msgs]);;

(* the new last conjunct of s2n_int_misc (D1b-xv, a249) does not depend on   *)
(* the flight: the ghost state at the end has the trace and the records      *)
(* read of the state at the entry                                            *)
let S2N_HCP_NOPROT_FL = prove
 (`!(ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
    (R:byte list) (rest:byte list) (S:byte list) (inp:byte list)
    (m:byte list).
     s2n_int_noprot (TlsGhost ss tr [EvMsg T m] ri ro R rest S inp) <=>
     s2n_int_noprot (TlsGhost ss tr [] ri ro R rest S inp)`,
  REWRITE_TAC[s2n_int_noprot; tls_g_tr; tls_g_ri]);;

let S2N_HCP_INT_MISC = prove
 (S2N_HCP_INT_MISC_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_misc; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp; APPEND_NIL;
              S2N_HCP_EV_MSGS_APPEND; APPEND_EQ_NIL; NOT_CONS_NIL; LET_DEF;
              LET_END_DEF; COND_CLAUSES; S2N_HCP_NOPROT_FL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add conn
      (word s2n_connection__actual_protocol_version_established))) s0 =
    word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  S2N_HCP_KEEP_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The finite lemma over the handshake types: for each of the 14 pairs       *)
(* (t0,t1) of the types of the tables with the middlebox compatibility mode  *)
(* and a full handshake, that can be changed by the hello (the bits 128, 32  *)
(* and 16 of the type are kept and the bits 35 added), the relation of the   *)
(* trace to the row of t0 up to the message number is the relation to the    *)
(* row of t1, for the shapes of the trace of S2N_HCP_TR_SHAPE.               *)
(* ------------------------------------------------------------------------- *)

let s2n_hcp_rec_th t mn =
  TLS13_RFC_CONV_GCC13_O2
    (parse_term (Printf.sprintf
      "tls13_rfc_records_of_gcc13_O2 %d 0 \
       (SUB_LIST(0,%d) (tls13_handshake_row_gcc13_O2 %d))" t mn t));;

let s2n_hcp_len_th t =
  TLS13_RFC_CONV_GCC13_O2
    (parse_term (Printf.sprintf "LENGTH(tls13_handshake_gcc13_O2 %d)" t));;

let s2n_hcp_len_of t =
  int_of_string(string_of_term(rhs(concl(s2n_hcp_len_th t))));;

let S2N_HCP_TREC_DIST = distinctness "tls_server_record_event";;

let S2N_HCP_TREC_INJ = injectivity "tls_server_record_event";;

let s2n_hcp_table_for t =
  let n = s2n_hcp_len_of t in
  s2n_hcp_len_th t :: map (fun mn -> s2n_hcp_rec_th t mn) (0 -- (n-1));;

let s2n_hcp_tabcache = Hashtbl.create 20;;

let s2n_hcp_tab_of t =
  try Hashtbl.find s2n_hcp_tabcache t with Not_found ->
  (let x = s2n_hcp_table_for t in Hashtbl.add s2n_hcp_tabcache t x; x);;

let s2n_hcp_pair_goal t0 t1 =
  let n0 = s2n_hcp_len_of t0 in
  parse_term (Printf.sprintf
   "!E:(tls_server_record_event option)list.
      (E = [] \\/
       E = [SOME(HandshakeEvent RecvClientHello);
            SOME(HandshakeEvent SendHelloRetryRequest)] \\/
       E = [SOME(HandshakeEvent RecvClientHello);
            SOME(HandshakeEvent SendHelloRetryRequest);
            SOME SendChangeCipherSpec])
      ==> !mn. mn < %d
          ==> (tls_opt_all (\\rs. E = tls_no_rccs (MAP SOME rs))
                (tls13_rfc_records_of_gcc13_O2 %d 0
                  (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 %d)))
               ==> mn < LENGTH(tls13_handshake_gcc13_O2 %d) /\\
                   tls_opt_all (\\rs. E = tls_no_rccs (MAP SOME rs))
                    (tls13_rfc_records_of_gcc13_O2 %d 0
                      (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 %d))))"
   n0 t0 t0 t1 t1 t1);;

let s2n_hcp_pair_tac tab =
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC (tab @ [tls_opt_all; tls_no_rccs; MAP; FILTER; CONS_11;
                      NOT_CONS_NIL; S2N_HCP_TREC_DIST; S2N_HCP_TREC_INJ;
                      option_DISTINCT; option_INJ; ARITH; LENGTH]);;

let s2n_hcp_pairs =
  [(35,51); (39,35); (39,51); (47,35); (47,51); (55,51); (63,51);
   (163,179); (167,163); (167,179); (175,163); (175,179); (183,179);
   (191,179)];;

let s2n_hcp_pair_thms =
  map (fun (t0,t1) ->
        ((t0,t1),
         prove(s2n_hcp_pair_goal t0 t1,
               s2n_hcp_pair_tac (s2n_hcp_tab_of t0 @ s2n_hcp_tab_of t1))))
      s2n_hcp_pairs;;

let s2n_hcp_pairfull_goal t0 t1 = parse_term (Printf.sprintf
  "!mn (tr:tls_ev list).
     S2N_HCP_TR_SHAPE tr /\\ mn < LENGTH(tls13_handshake_gcc13_O2 %d) /\\
     s2n_rel_progress 2 %d mn tr
     ==> mn < LENGTH(tls13_handshake_gcc13_O2 %d) /\\
         s2n_rel_progress 2 %d mn tr" t0 t0 t1 t1);;

let s2n_hcp_pairfull_tac t0 t1 pair_th =
  let l0 = s2n_hcp_len_th t0 and l1 = s2n_hcp_len_th t1 in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[l0; l1; s2n_rel_progress; COND_CLAUSES]) THEN
  MP_TAC(SPEC `tls_no_rccs (MAP tls_ev_event (tr:tls_ev list))` pair_th) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `S2N_HCP_TR_SHAPE (tr:tls_ev list)` THEN
    REWRITE_TAC[S2N_HCP_TR_SHAPE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `mn:num`) THEN
  REWRITE_TAC[l0; l1; s2n_rel_progress; COND_CLAUSES] THEN
  ASM_REWRITE_TAC[];;

let s2n_hcp_pairfull_thms =
  map (fun ((t0,t1),pth) ->
        ((t0,t1),
         prove(s2n_hcp_pairfull_goal t0 t1, s2n_hcp_pairfull_tac t0 t1 pth)))
      s2n_hcp_pair_thms;;

(* the handshake types of the tables with the full handshake and the         *)
(* middlebox compatibility bits                                              *)

let S2N_HCP_T0_CASES = prove
 (`!t0. ~(tls13_handshake_gcc13_O2 t0 = []) /\ ODD(t0 DIV FULL_HANDSHAKE) /\
        ODD(t0 DIV MIDDLEBOX_COMPAT)
        ==> t0 = 35 \/ t0 = 39 \/ t0 = 47 \/ t0 = 51 \/ t0 = 55 \/ t0 = 63 \/
            t0 = 163 \/ t0 = 167 \/ t0 = 175 \/ t0 = 179 \/ t0 = 183 \/
            t0 = 191`,
  GEN_TAC THEN
  ASM_CASES_TAC `MEM t0 (MAP FST tls13_handshake_types_gcc13_O2)` THENL
   [FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[TLS13_HANDSHAKE_KEYS_GCC13_O2; MEM]) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC TLS13_RFC_CONV_GCC13_O2;
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP TLS13_HANDSHAKE_DEFAULT_GCC13_O2 th])]);;

(* the facts about the four types that the hello can give *)

let s2n_hcp_types_pure =
  flat(map (fun t1 ->
    CONJUNCTS(prove(parse_term(Printf.sprintf
      "%d < 256 /\\ ~(tls13_handshake_gcc13_O2 %d = []) /\\
       ODD(%d DIV FULL_HANDSHAKE) /\\ ODD(%d DIV MIDDLEBOX_COMPAT)"
      t1 t1 t1 t1),
      CONV_TAC TLS13_RFC_CONV_GCC13_O2))) [35; 51; 163; 179]);;

let s2n_hcp_types_finish =
  FIRST ([ASM_REWRITE_TAC s2n_hcp_types_pure THEN NO_TAC] @
         map (fun (_,th) ->
           MP_TAC(SPECL [`mn:num`; `tr:tls_ev list`] th) THEN
           ANTS_TAC THENL
            [ASM_REWRITE_TAC[] THEN NO_TAC;
             STRIP_TAC THEN ASM_REWRITE_TAC s2n_hcp_types_pure THEN NO_TAC])
           s2n_hcp_pairfull_thms);;

let S2N_HCP_TYPES = prove
 (S2N_HCP_TYPES_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `t0 = 35 \/ t0 = 39 \/ t0 = 47 \/ t0 = 51 \/ t0 = 55 \/ t0 = 63 \/
    t0 = 163 \/ t0 = 167 \/ t0 = 175 \/ t0 = 179 \/ t0 = 183 \/ t0 = 191`
   MP_TAC THENL
   [MATCH_MP_TAC S2N_HCP_T0_CASES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_RED_CONV) THEN
  s2n_hcp_types_finish);;

let S2N_HCP_TYPES0 = prove
 (S2N_HCP_TYPES0_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
    (CONJUNCTS_THEN2 SUBST_ALL_TAC (DISJ_CASES_THEN SUBST_ALL_TAC))) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC(s2n_hcp_tab_of 35 @ s2n_hcp_tab_of 51 @ s2n_hcp_types_pure @
     [s2n_rel_progress; COND_CLAUSES; tls_opt_all; tls_no_rccs; MAP; FILTER;
      CONS_11; NOT_CONS_NIL; ARITH; LENGTH]));;

(* ------------------------------------------------------------------------- *)
(* The last ClientHello of the messages, and the session id.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_ORELSE_ASSOC = prove
 (`!(x:A option) y z.
     tls_orelse (tls_orelse x y) z = tls_orelse x (tls_orelse y z)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_orelse]);;

let S2N_HCP_ORELSE_NONE = prove
 (`!(x:A option). tls_orelse x NONE = x`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_orelse]);;

let S2N_HCP_LAST_DEC_APPEND = prove
 (`!(f:byte list->A option) l m.
     tls_last_dec f (APPEND l [m]) = tls_orelse (f m) (tls_last_dec f l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_last_dec; tls_orelse; S2N_HCP_ORELSE_NONE] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[S2N_HCP_ORELSE_ASSOC]);;

let S2N_HCP_MS_CH_APPEND = prove
 (`!ms m.
     tls_ms_ch (APPEND ms [m]) = tls_orelse (tls_msg_ch m) (tls_ms_ch ms)`,
  REWRITE_TAC[tls_ms_ch; S2N_HCP_LAST_DEC_APPEND]);;

let S2N_HCP_INT_SID = prove
 (S2N_HCP_INT_SID_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_int_sid; S2N_HCP_EV_MSGS_APPEND; S2N_HCP_MS_CH_APPEND;
              APPEND_EQ_NIL; NOT_CONS_NIL] THEN
  ASM_REWRITE_TAC[tls_orelse; tls_opt_all]);;

(* ------------------------------------------------------------------------- *)
(* The signature scheme.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_SCHEME = prove
 (S2N_HCP_INT_SCHEME_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_int_scheme; S2N_HCP_EV_MSGS_APPEND; FILTER_APPEND; FILTER;
              tls_handshake; HD; NOT_CONS_NIL; tls_msg_client_hello;
              APPEND_EQ_NIL; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 1. s2n_srv_fields_in.                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_hcp_ty0 = `read (memory :> bytes32
  (word_add conn (word s2n_connection__handshake__handshake_type))) s0`;;
let s2n_hcp_sm0 = `read (memory :> bytes32
  (word_add conn (word s2n_connection__handshake__state_machine))) s0`;;
let s2n_hcp_mn0 = `read (memory :> bytes32
  (word_add conn (word s2n_connection__handshake__message_number))) s0`;;

(* ------------------------------------------------------------------------- *)
(* The handshake type after the callbacks: from 0, 35 or 51 at the entry,    *)
(* the callbacks keep the type or add the bit 16, and the handshake type     *)
(* computed by the code (bits 176 kept, bits 35 set) is 35 or 51.            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_TYPE_NEW = prove
 (`!(t0:num) (u:int32).
     (t0 = 0 \/ t0 = 35 \/ t0 = 51) /\
     (u = word t0 \/ u = word_or (word t0) (word 16))
     ==> val(word_or (word_and u (word 176)) (word 35):int32) = 35 \/
         val(word_or (word_and u (word 176)) (word 35):int32) = 51`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCP_FIELDS_IN = prove
 (S2N_HCP_FIELDS_IN_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hfi = CONJUNCT1 th in
    let r1 = CONJUNCT2 th in
    let hag = CONJUNCT1 r1 in
    let r2 = CONJUNCT2 r1 in
    let hsh = CONJUNCT1 r2 in
    let r3 = CONJUNCT2 r2 in
    let hsm = CONJUNCT1 r3 in
    let r4 = CONJUNCT2 r3 in
    let hty = CONJUNCT1 r4 in
    let r5 = CONJUNCT2 r4 in
    let hu = CONJUNCT1 r5 in
    let hav = CONJUNCT2 r5 in
    let hfi' = REWRITE_RULE[s2n_srv_fields_in; LET_DEF; LET_END_DEF] hfi in
    REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
    MP_TAC hfi' THEN MP_TAC hu THEN MP_TAC hsh THEN
    ASSUME_TAC hag THEN S2N_HCP_KEEP_TAC THEN
    REWRITE_TAC[hsm; hty; hav] THEN
    SUBGOAL_THEN `val (word 2:int32) = 2` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `val (word 34:byte) = 34` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(LABEL_TAC "SHAPE") THEN DISCH_THEN(LABEL_TAC "U") THEN
  DISCH_THEN(fun th ->
    let r92 = CONJUNCT1 th in
    let rest1 = CONJUNCT2 th in
    let r4114 = CONJUNCT1 rest1 in
    let rest2 = CONJUNCT2 rest1 in
    let hA = CONJUNCT1 rest2 in
    let rest3 = CONJUNCT2 rest2 in
    let hnc = CONJUNCT1 (CONJUNCT2 rest3) in
    let hB = CONJUNCT2 hA in
    let h2 = CONJUNCT1 hB in
    let hC = CONJUNCT2 hB in
    let h3 = CONJUNCT1 hC in
    let hD = CONJUNCT2 hC in
    let h4 = CONJUNCT1 hD in
    let h5 = CONJUNCT2 hD in
    CONJ_TAC THENL [ACCEPT_TAC r92; ALL_TAC] THEN
    CONJ_TAC THENL [ACCEPT_TAC r4114; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC hnc] THEN
    ASM_CASES_TAC (mk_eq(mk_comb(`val:int32->num`,s2n_hcp_sm0),`2`)) THENL
     [FIRST_ASSUM(fun case ->
        let m4a = MP h4 case in
        let a0 = CONJUNCT1 m4a in
        let m4 = CONJUNCT2 m4a in
        let a1 = CONJUNCT1 m4 in
        let m4b = CONJUNCT2 m4 in
        let a2 = CONJUNCT1 m4b in
        let m4c = CONJUNCT2 m4b in
        let a3 = CONJUNCT1 m4c in
        let a4 = CONJUNCT2 m4c in
        let h3' = REWRITE_RULE[case] h3 in
        let tyn = mk_comb(`val:int32->num`,s2n_hcp_ty0) in
        USE_THEN "U" (fun hu ->
          ASSUME_TAC(MP (REWRITE_RULE[WORD_VAL]
                           (SPECL [tyn; `u:int32`] S2N_HCP_TYPE_NEW))
                        (CONJ (DISJ2 (mk_eq(tyn,`0`)) a0) hu))) THEN
        MP_TAC(SPECL [tyn; `u:int32`;
                      mk_comb(`val:int32->num`,s2n_hcp_mn0);
                      `tr:tls_ev list`] S2N_HCP_TYPES) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [ASM_REWRITE_TAC[]; ACCEPT_TAC a1; ACCEPT_TAC a2; ACCEPT_TAC a3;
            ACCEPT_TAC a4; ACCEPT_TAC h3';
            REWRITE_TAC[WORD_VAL] THEN ASM_REWRITE_TAC[]];
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASSUME_TAC h2 THEN
          ASM_REWRITE_TAC[]]);
      FIRST_ASSUM(fun case ->
        let h5' = MP h5 case in
        let h3' = REWRITE_RULE[case; s2n_rel_progress] h3 in
        USE_THEN "U" (fun hu ->
          let hu0 = REWRITE_RULE[REWRITE_RULE[VAL_EQ_0] h5'] hu in
          ASSUME_TAC(MP (SPECL [`0`; `u:int32`] S2N_HCP_TYPE_NEW)
                       (CONJ (DISJ1 (REFL `0`) `0 = 35 \/ 0 = 51`) hu0))) THEN
        MP_TAC(SPECL [`u:int32`; mk_comb(`val:int32->num`,s2n_hcp_mn0);
                      `tr:tls_ev list`] S2N_HCP_TYPES0) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [ACCEPT_TAC(CONJUNCT1 h3'); ACCEPT_TAC(CONJUNCT2 h3');
            USE_THEN "U" (fun hu ->
              ACCEPT_TAC(REWRITE_RULE[REWRITE_RULE[VAL_EQ_0] h5'] hu))];
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASSUME_TAC h2 THEN
          ASM_REWRITE_TAC[]])]));;

(* ------------------------------------------------------------------------- *)
(* S2N_HCP_FL_POS: the position of the handshake after a ClientHello in      *)
(* flight (s2n_srv_fl_pos): the row of the new type up to the message number *)
(* + 1 has the events of the trace and of the hello.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_EVENT_CH = prove
 (`!m ch. tls_msg_ch m = SOME ch
          ==> tls_ev_event (EvMsg T m) = SOME(HandshakeEvent RecvClientHello)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_msg_ch; tls_ev_event; tls_server_event_of] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`d:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_msg_ch_aux;
              tls_server_handshake_event; option_DISTINCT] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `p1:byte = tls_msg_client_hello` THEN
  ASM_REWRITE_TAC[option_DISTINCT; tls_opt_map]);;

let S2N_HCP_NORCCS_APPEND_CH = prove
 (`!(tr:tls_ev list) (m:byte list).
     tls_ev_event (EvMsg T m) = SOME(HandshakeEvent RecvClientHello)
     ==> tls_no_rccs (MAP tls_ev_event (APPEND tr [EvMsg T m])) =
         APPEND (tls_no_rccs (MAP tls_ev_event tr))
                [SOME(HandshakeEvent RecvClientHello)]`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP_APPEND; MAP; tls_no_rccs; FILTER_APPEND; FILTER;
                  S2N_HCP_TREC_DIST; option_INJ; option_DISTINCT;
                  S2N_HCP_TREC_INJ]);;

let s2n_hcp_msgt_th t k =
  TLS13_RFC_CONV_GCC13_O2
    (parse_term (Printf.sprintf
      "tls13_sm_message_type_gcc13_O2 \
       (EL %d (tls13_handshake_row_gcc13_O2 %d))" k t));;

let s2n_hcp_flp_tab t0 t1 =
  let n0 = s2n_hcp_len_of t0 and n1 = s2n_hcp_len_of t1 in
  s2n_hcp_tab_of t0 @ s2n_hcp_tab_of t1 @
  map (fun k -> s2n_hcp_rec_th t1 k) (n1 -- n0) @
  map (fun k -> s2n_hcp_msgt_th t0 k) (0 -- (n0 - 1));;

let s2n_hcp_flp_pair_goal t0 t1 =
  let n0 = s2n_hcp_len_of t0 in
  parse_term (Printf.sprintf
   "!E:(tls_server_record_event option)list.
      (E = [] \\/
       E = [SOME(HandshakeEvent RecvClientHello);
            SOME(HandshakeEvent SendHelloRetryRequest)] \\/
       E = [SOME(HandshakeEvent RecvClientHello);
            SOME(HandshakeEvent SendHelloRetryRequest);
            SOME SendChangeCipherSpec])
      ==> !mn. mn < %d
          ==> (tls_opt_all (\\rs. E = tls_no_rccs (MAP SOME rs))
                (tls13_rfc_records_of_gcc13_O2 %d 0
                  (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 %d))) /\\
               tls13_sm_message_type_gcc13_O2
                 (EL mn (tls13_handshake_row_gcc13_O2 %d)) = 1
               ==> tls_opt_all
                    (\\rs. APPEND E [SOME(HandshakeEvent RecvClientHello)] =
                          tls_no_rccs (MAP SOME rs))
                    (tls13_rfc_records_of_gcc13_O2 %d 0
                      (SUB_LIST(0,mn + 1)
                        (tls13_handshake_row_gcc13_O2 %d))))"
   n0 t0 t0 t0 t1 t1);;

let s2n_hcp_flp_pair_tac tab =
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC (tab @ [tls_opt_all; tls_no_rccs; MAP; FILTER; APPEND; CONS_11;
                      NOT_CONS_NIL; S2N_HCP_TREC_DIST; S2N_HCP_TREC_INJ;
                      option_DISTINCT; option_INJ; ARITH; LENGTH]);;

let s2n_hcp_flp_pairs = [(35,35); (35,51); (51,51)];;

let s2n_hcp_flp_pair_thms =
  map (fun (t0,t1) ->
        ((t0,t1),
         prove(s2n_hcp_flp_pair_goal t0 t1,
               s2n_hcp_flp_pair_tac (s2n_hcp_flp_tab t0 t1))))
      s2n_hcp_flp_pairs;;

let s2n_hcp_flp_goal t0 t1 = parse_term (Printf.sprintf
  "!mn (tr:tls_ev list) (m:byte list).
     S2N_HCP_TR_SHAPE tr /\\ mn < LENGTH(tls13_handshake_gcc13_O2 %d) /\\
     s2n_rel_progress 2 %d mn tr /\\
     tls13_sm_message_type_gcc13_O2
       (EL mn (tls13_handshake_row_gcc13_O2 %d)) = 1 /\\
     tls_ev_event (EvMsg T m) = SOME(HandshakeEvent RecvClientHello)
     ==> s2n_rel_progress 2 %d (mn + 1) (APPEND tr [EvMsg T m])" t0 t0 t0 t1);;

let s2n_hcp_flp_full_tac t0 pair_th =
  let l0 = s2n_hcp_len_th t0 in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `tls_ev_event (EvMsg T m) =
                  SOME(HandshakeEvent RecvClientHello)`
    then ASSUME_TAC(MP (SPECL [`tr:tls_ev list`; `m:byte list`]
                          S2N_HCP_NORCCS_APPEND_CH) th)
    else failwith "no") THEN
  MP_TAC(SPEC `tls_no_rccs (MAP tls_ev_event (tr:tls_ev list))` pair_th) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `S2N_HCP_TR_SHAPE (tr:tls_ev list)` THEN
    REWRITE_TAC[S2N_HCP_TR_SHAPE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `mn:num`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[l0; s2n_rel_progress; COND_CLAUSES]) THEN
  REWRITE_TAC[l0; s2n_rel_progress; COND_CLAUSES] THEN
  ASM_REWRITE_TAC[];;

let s2n_hcp_flp_full_thms =
  map (fun ((t0,t1),pth) ->
        ((t0,t1), prove(s2n_hcp_flp_goal t0 t1, s2n_hcp_flp_full_tac t0 pth)))
      s2n_hcp_flp_pair_thms;;

let S2N_HCP_FLPOS_PURE = prove
 (`!t0 (u:int32) mn (tr:tls_ev list) (m:byte list).
     S2N_HCP_TR_SHAPE tr /\ (t0 = 35 \/ t0 = 51) /\
     mn < LENGTH(tls13_handshake_gcc13_O2 t0) /\
     s2n_rel_progress 2 t0 mn tr /\
     tls13_sm_message_type_gcc13_O2
       (EL mn (tls13_handshake_row_gcc13_O2 t0)) = 1 /\
     tls_ev_event (EvMsg T m) = SOME(HandshakeEvent RecvClientHello) /\
     (u = word t0 \/ u = word_or (word t0) (word 16))
     ==> s2n_rel_progress 2
           (val(word_or (word_and u (word 176)) (word 35):int32))
           (mn + 1) (APPEND tr [EvMsg T m])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    check (fun th -> is_disj(concl th) &&
                     can (find_term (fun t -> t = `35`)) (concl th) &&
                     not(can (find_term (fun t -> t = `u:int32`))
                           (concl th)))) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    check (fun th -> is_disj(concl th) &&
                     can (find_term (fun t -> t = `u:int32`)) (concl th))) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_RED_CONV) THEN
  FIRST (map (fun (_,th) ->
    MP_TAC(SPECL [`mn:num`; `tr:tls_ev list`; `m:byte list`] th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN ACCEPT_TAC])
    s2n_hcp_flp_full_thms));;

let S2N_HCP_FLPOS_PURE0 = prove
 (`!(u:int32) (m:byte list).
     tls_ev_event (EvMsg T m) = SOME(HandshakeEvent RecvClientHello) /\
     (u = word 0 \/ u = word_or (word 0) (word 16))
     ==> s2n_rel_progress 2
           (val(word_or (word_and u (word 176)) (word 35):int32))
           (0 + 1) (APPEND [] [EvMsg T m])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    check (fun th -> is_disj(concl th))) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_RED_CONV) THEN
  FIRST (map (fun (_,th) ->
    MP_TAC(SPECL [`0`; `[]:tls_ev list`; `m:byte list`] th) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[S2N_HCP_TR_SHAPE; tls_no_rccs; MAP; FILTER] THEN
      REWRITE_TAC(s2n_hcp_tab_of 35 @ s2n_hcp_tab_of 51 @
        [s2n_rel_progress; COND_CLAUSES; tls_opt_all; tls_no_rccs; MAP;
         FILTER; ARITH; LENGTH; s2n_hcp_msgt_th 35 0; s2n_hcp_msgt_th 51 0])
      THEN NO_TAC;
      DISCH_THEN ACCEPT_TAC])
    s2n_hcp_flp_full_thms));;

let S2N_HCP_FL_POS = prove
 (S2N_HCP_FL_POS_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let [hfi; hag; hsh; hmt; hch; hsm; hty; hu] = CONJUNCTS th in
    let m = `tls_handshake (word 1:byte,body)` in
    let hev = MP (SPECL [m; `ch:tls_client_hello`] S2N_HCP_EVENT_CH) hch in
    let fc = CONJUNCTS(REWRITE_RULE[s2n_srv_fields_in; LET_DEF; LET_END_DEF]
                         hfi) in
    let is_rel th = try fst(dest_const(fst(strip_comb(concl th)))) =
                          "s2n_rel_progress" with Failure _ -> false in
    let rel = find is_rel fc in
    let sm0 = `val (read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__state_machine))) s0)` in
    let hA = find (fun th -> is_imp(concl th) &&
                   lhand(concl th) = mk_eq(sm0,`2`)) fc in
    let hB = find (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))
                  fc in
    let tyn = `val (read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__handshake_type))) s0)` in
    let mnn = `val (read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__message_number))) s0)` in
    let ag_mn = s2n_hcp_agree_eq hag
      `read (memory :> bytes32 (word_add conn
         (word s2n_connection__handshake__message_number))) s1` in
    REWRITE_TAC[s2n_srv_fl_pos; s2n_srv_fl_nc; LET_DEF; LET_END_DEF;
                NOT_CONS_NIL; hsm; hty; ag_mn] THEN
    SUBGOAL_THEN `val (word 2:int32) = 2` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_CASES_TAC (mk_eq(sm0,`2`)) THENL
     [POP_ASSUM(fun case ->
        let a = CONJUNCTS(MP hA case) in
        let t35 = el 0 a and lenok = last a in
        let rel2 = REWRITE_RULE[case] rel in
        let mt = MP hmt case in
        let hu' = REWRITE_RULE[GSYM WORD_VAL] hu in
        let inst = MP (REWRITE_RULE[WORD_VAL]
          (SPECL [tyn; `u:int32`; mnn; `tr:tls_ev list`; m]
                 S2N_HCP_FLPOS_PURE))
          (end_itlist CONJ [hsh; t35; lenok; rel2; mt; hev; hu]) in
        ignore hu';
        ASM_REWRITE_TAC[] THEN ACCEPT_TAC inst);
      POP_ASSUM(fun case ->
        let t0z = MP hB case in
        let rel0 = REWRITE_RULE[case; s2n_rel_progress; COND_CLAUSES] rel in
        let [mn0; tr0] = CONJUNCTS rel0 in
        let tyz = REWRITE_RULE[VAL_EQ_0] t0z in
        let hu0 = REWRITE_RULE[tyz] hu in
        let inst = MP (REWRITE_RULE[mn0; tr0]
          (SPECL [`u:int32`; m] S2N_HCP_FLPOS_PURE0)) (CONJ hev hu0) in
        ASM_REWRITE_TAC[mn0; tr0] THEN ACCEPT_TAC inst)]));;

(* ------------------------------------------------------------------------- *)
(* The bits of the first word of the connection that the callbacks keep.     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_MASK_BIT = prove
 (`!(d0:num) (d1:num) (i:num).
     i < 32 /\ bit i (word 3590021:int32) /\
     word_and (word d1:int32) (word 3590021) =
     word_and (word d0:int32) (word 3590021)
     ==> (ODD(d1 DIV 2 EXP i) <=> ODD(d0 DIV 2 EXP i))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `bit i:int32->bool`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIT_WORD; DIMINDEX_32]) THEN
  REWRITE_TAC[BIT_WORD_AND; BIT_WORD; DIMINDEX_32] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCP_FIRST_WORD_BIT = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate) k j.
     k < 4 /\ j < 8 /\ bit (8 * k + j) (word 3590021:int32) /\
     word_and (read (memory :> bytes32 conn) s1) (word 3590021) =
     word_and (read (memory :> bytes32 conn) s0) (word 3590021)
     ==> (bit j (read (memory :> bytes8 (word_add conn (word k))) s1) <=>
          bit j (read (memory :> bytes8 (word_add conn (word k))) s0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `4`; `read (memory :> bytes(conn:int64,4)) s1`;
                `k:num`; `s1:armstate`] S2N_HCP_RB8) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [REFL_TAC; ASM_ARITH_TAC]; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `4`; `read (memory :> bytes(conn:int64,4)) s0`;
                `k:num`; `s0:armstate`] S2N_HCP_RB8) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [REFL_TAC; ASM_ARITH_TAC]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  MP_TAC(SPECL [`read (memory :> bytes(conn:int64,4)) s0`;
                `read (memory :> bytes(conn:int64,4)) s1`; `8 * k + j`]
          S2N_HCP_MASK_BIT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `word_and (read (memory :> bytes32 conn) s1) (word 3590021) =
      word_and (read (memory :> bytes32 conn) s0) (word 3590021)` THEN
    REWRITE_TAC[S2N_HCP_BYTES_AS_WORD];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of s2n_cfg_ok that read the bytes of the connection that    *)
(* the chain writes.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_BIT1_OR = WORD_BLAST
 `!x:byte. ~bit 1 x ==> ~bit 1 (word_or x (word 1))`;;

let S2N_HCP_BIT3_OR = WORD_BLAST
 `!x:byte. ~bit 3 x ==> ~bit 3 (word_or x (word 1))`;;

let s2n_hcp_fw_inst k j =
  MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `s1:armstate`;
                mk_small_numeral k; mk_small_numeral j]
               S2N_HCP_FIRST_WORD_BIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BIT_WORD; DIMINDEX_32] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[ARITH];
    DISCH_TAC];;

let S2N_HCP_CFG_OK_T = prove
 (S2N_HCP_CFG_OK_T_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
                                fst(dest_const t) = "s2n_cfg_ok")) (concl th)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF] th))
    else failwith "no") THEN
  REWRITE_TAC[S2N_HCP_CFG_T] THEN
  s2n_hcp_fw_inst 0 2 THEN s2n_hcp_fw_inst 1 7 THEN s2n_hcp_fw_inst 1 2 THEN
  s2n_hcp_fw_inst 2 5 THEN s2n_hcp_fw_inst 2 4 THEN
  s2n_hcp_fw_inst 1 6 THEN s2n_hcp_fw_inst 2 1 THEN
  s2n_hcp_fw_inst 0 0 THEN s2n_hcp_fw_inst 0 7 THEN s2n_hcp_fw_inst 1 0 THEN
  s2n_hcp_fw_inst 2 2 THEN s2n_hcp_fw_inst 1 1 THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCP_BIT1_OR THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HCP_BIT3_OR THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The buffers: a stuffer whose fields are kept (the read cursor of          *)
(* handshake.io may move up to the write cursor) and whose blob is a live    *)
(* block that the chain keeps.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_STUFFER_STEP = prove
 (`!(st:int64) (live:H->(int64#num)list) (h:H) (h1:H) (cdata:int64)
    (s0:armstate) (s1:armstate).
    s2n_int_stuffer st live h s0 /\
    read (memory :> bytes64 st) s1 = read (memory :> bytes64 st) s0 /\
    read (memory :> bytes32 (word_add st (word 8))) s1 =
    read (memory :> bytes32 (word_add st (word 8))) s0 /\
    val(read (memory :> bytes32 (word_add st (word 24))) s1) <=
    val(read (memory :> bytes32 (word_add st (word 28))) s0) /\
    read (memory :> bytes32 (word_add st (word 28))) s1 =
    read (memory :> bytes32 (word_add st (word 28))) s0 /\
    read (memory :> bytes32 (word_add st (word 32))) s1 =
    read (memory :> bytes32 (word_add st (word 32))) s0 /\
    read (memory :> bytes8 (word_add st (word 36))) s1 =
    read (memory :> bytes8 (word_add st (word 36))) s0 /\
    (bit 0 (read (memory :> bytes8 (word_add st (word 36))) s0) /\
     ~(read (memory :> bytes64 st) s0 = word 0)
     ==> ~(read (memory :> bytes64 st) s0 = cdata)) /\
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1))
    ==> s2n_int_stuffer st live h1 s1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FST]);;

let S2N_HCP_STUFFER_RC_LE = prove
 (`!(st:int64) live h (s:armstate).
    s2n_int_stuffer st live h s
    ==> val(read (memory :> bytes32 (word_add st (word 24))) s) <=
        val(read (memory :> bytes32 (word_add st (word 28))) s)`,
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;

(* the addresses as word_add conn (word k) *)

let s2n_hcp_norm_conv =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

let s2n_hcp_norm_tac =
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

let s2n_hcp_stuffer_step off =
  MP_TAC(SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                        mk_comb(`word:num->int64`,mk_small_numeral off));
                `live:H->(int64#num)list`; `h:H`; `h1:H`; `cdata:int64`;
                `s0:armstate`; `s1:armstate`] S2N_HCP_STUFFER_STEP) THEN
  ANTS_TAC THENL
   [s2n_hcp_norm_tac THEN S2N_HCP_KEEP_TAC THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC;
           FIRST_ASSUM(fun th ->
             ACCEPT_TAC(CONV_RULE s2n_hcp_norm_conv
                          (MATCH_MP S2N_HCP_STUFFER_RC_LE th)))];
    DISCH_TAC];;

let S2N_HCP_INT_BUFS = prove
 (S2N_HCP_INT_BUFS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(rator(rator(concl th)))) = "<=" with _ -> false)
    then MP_TAC th else failwith "no") THEN
  S2N_HCP_KEEP_TAC THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_int_bufs; S2N_HCP_BLOBS_APART; ALL;
                              LET_DEF; LET_END_DEF]) THEN
  RULE_ASSUM_TAC(CONV_RULE s2n_hcp_norm_conv) THEN
  REWRITE_TAC[s2n_int_bufs; ALL; LET_DEF; LET_END_DEF] THEN
  s2n_hcp_norm_tac THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) &&
       can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "s2n_int_stuffer")) (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) = "bit"))
           (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else failwith "no") THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST (map (fun off ->
      s2n_hcp_stuffer_step off THEN FIRST_ASSUM ACCEPT_TAC)
      [1632; 1672; 1712; 1752; 1816; 1872]);
    S2N_HCP_KEEP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The output buffer.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_BIT0_WORD3 = WORD_BLAST `bit 0 (word 3:byte)`;;

(* the block of the output buffer that the entry owns is live at the exit    *)
(* when it is not the block of the hello (the abstract facts of the case).   *)
let S2N_HCP_OUT_LIVE = prove
 (`!(live:H->(int64#num)list) (h:H) (h1:H) (cdata:int64) (x:int64) (n:num)
    (f:byte).
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
    f = word 3 /\
    (bit 0 f /\ ~(x = word 0) ==> ~(x = cdata)) /\
    (~(x = word 0) ==> MEM (x,n) (live h))
    ==> (~(x = word 0) ==> MEM (x,n) (live h1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x:int64,n:num)`) THEN
  REWRITE_TAC[FST] THEN
  SUBGOAL_THEN `bit 0 (f:byte)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_HCP_BIT0_WORD3]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let S2N_HCP_INT_OUT = prove
 (S2N_HCP_INT_OUT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "ini"
    then SUBST_ALL_TAC th else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "cdata"
    then SUBST_ALL_TAC th else failwith "no") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_int_out; S2N_HCP_BLOBS_APART; ALL;
                              LET_DEF; LET_END_DEF]) THEN
  REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF] THEN s2n_hcp_norm_tac THEN
  RULE_ASSUM_TAC(CONV_RULE s2n_hcp_norm_conv) THEN
  S2N_HCP_KEEP2_TAC THEN S2N_HCP_KEEP2_TAC THEN
  W(fun (asl,w) ->
    let ths = map snd asl in
    let mentions t th = can (find_term (fun u -> u = t)) (concl th) in
    let big = find (fun th ->
      is_conj(concl th) &&
      (try rand(concl(hd(CONJUNCTS th))) = `word 3:byte`
       with Failure _ -> false)) ths in
    let asm0 = find (fun th -> is_eq(concl th) &&
      mentions `s1:armstate` th && mentions `word 2064:int64` th) ths in
    let asm4 = find (fun th -> is_eq(concl th) &&
      mentions `g1:tls_ghost` th) ths in
    let asm1 = find (fun th -> is_forall(concl th) &&
      can (find_term (fun u -> u = `h1:H`)) (concl th)) ths in
    let asm2 = find (fun th -> is_conj(concl th) &&
      mentions `word 1788:int64` th && not (th = big)) ths in
    let cs = CONJUNCTS big in
    let imp2 = el 3 cs and ofl = el 0 cs in
    let apart = find (fun th -> is_imp(concl th) &&
      mentions `word 1752:int64` th && mentions `word 1788:int64` th)
      (CONJUNCTS asm2) in
    let x = `read (memory :> bytes64 (word_add conn (word 1752))) s0` in
    let nz = mk_neg(mk_eq(x,`word 0:int64`)) in
    let mem_imp = DISCH nz (CONJUNCT1(CONJUNCT2(MP imp2 (ASSUME nz)))) in
    let cdata = rand(lhand(snd(dest_forall(concl asm1)))) in
    ignore cdata;
    let hm = MP (SPECL [`live:H->(int64#num)list`; `h:H`; `h1:H`;
        `read (memory :> bytes64 (word_add conn (word 2752))) s0`; x;
        `val (read (memory :> bytes32 (word_add conn (word 1764))) s0)`;
        `read (memory :> bytes8 (word_add conn (word 1788))) s0`]
        S2N_HCP_OUT_LIVE) (CONJ asm1 (CONJ ofl (CONJ apart mem_imp))) in
    REWRITE_TAC[asm0; asm4] THEN MP_TAC big THEN MP_TAC hm THEN
    CONV_TAC TAUT));;

(* ------------------------------------------------------------------------- *)
(* The key exchange.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_DEC_NIL = prove
 (`tls_decode tls_get_handshake [] = NONE`,
  REWRITE_TAC[tls_decode; tls_get_handshake; tls_get_u8; tls_bind;
              tls_complete]);;

let S2N_HCP_SHM_NIL = prove
 (`tls_dec_typed tls_msg_server_hello tls_get_server_hello [] = NONE`,
  REWRITE_TAC[tls_dec_typed; S2N_HCP_DEC_NIL; tls_dec_typed_aux]);;

let S2N_HCP_LAST_APPEND1 = prove
 (`!(l:A list) x. LAST (APPEND l [x]) = x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LAST] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_HCP_MS_SH_APPEND_CH = prove
 (`!ms m ch. tls_msg_ch m = SOME ch
     ==> tls_ms_sh (APPEND ms [m]) = tls_ms_sh ms`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ms_sh; S2N_HCP_LAST_DEC_APPEND] THEN
  SUBGOAL_THEN `tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
                NONE`
   (fun th -> REWRITE_TAC[th; tls_orelse]) THEN
  UNDISCH_TAC `tls_msg_ch m = SOME ch` THEN
  REWRITE_TAC[tls_msg_ch; tls_dec_typed] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`d:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_msg_ch_aux;
              tls_dec_typed_aux; option_DISTINCT] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_msg_client_hello; tls_msg_server_hello] THEN
  ASM_CASES_TAC `p1:byte = word 1` THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HCP_SENT_SH_APPEND_CH = prove
 (`!ms m ch. tls_msg_ch m = SOME ch
     ==> (tls_sent_sh (APPEND ms [m]) <=> tls_sent_sh ms)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tls_sent_sh; S2N_HCP_MS_SH_APPEND_CH]);;

let S2N_HCP_HD_HANDSHAKE = prove
 (`!t b. HD (tls_handshake (t,b)) = t /\ ~(tls_handshake (t,b) = [])`,
  REWRITE_TAC[tls_handshake; HD; NOT_CONS_NIL]);;
let S2N_HCP_INT_KEX = prove
 (S2N_HCP_INT_KEX_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hent = CONJUNCT1 th in
    let r1 = CONJUNCT2 th in
    let hag = CONJUNCT1 r1 in
    let r2 = CONJUNCT2 r1 in
    let hch = CONJUNCT1 r2 in
    let r3 = CONJUNCT2 r2 in
    let hnosh = CONJUNCT1 r3 in
    let hks = REWRITE_RULE[s2n_hcp_agree_eq hag
      `read (memory :> bytes64 (word_add conn (word 760))) s1`]
      (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
        (REWRITE_RULE[LET_DEF; LET_END_DEF] (CONJUNCT2 r3))) in
    let hent' = REWRITE_RULE[s2n_int_kex; LET_DEF; LET_END_DEF; s2n_fl_msg;
                  S2N_HCP_SHM_NIL; tls_opt_all; NOT_CLAUSES; IMP_CLAUSES]
                  hent in
    ASSUME_TAC hag THEN ASSUME_TAC hch THEN ASSUME_TAC hnosh THEN
    ASSUME_TAC hks THEN ASSUME_TAC hent') THEN
  REWRITE_TAC[s2n_int_kex; LET_DEF; LET_END_DEF; s2n_fl_msg; OR_CLAUSES;
              COND_CLAUSES; S2N_HCP_SHM_NIL; tls_opt_all; NOT_CLAUSES;
              IMP_CLAUSES; S2N_HCP_EV_MSGS_APPEND] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_HCP_KEEP_TAC THEN
  REWRITE_TAC[S2N_HCP_LAST_APPEND1; S2N_HCP_HD_HANDSHAKE; APPEND_EQ_NIL;
              NOT_CONS_NIL; tls_msg_client_hello; S2N_HCP_MS_CH_APPEND] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       (try fst(dest_const(rator(lhs(concl th)))) = "tls_msg_ch"
        with _ -> false)
    then ASSUME_TAC(MP (SPECL [`tls_ev_msgs tr`; rand(lhs(concl th));
                               `ch:tls_client_hello`]
                          S2N_HCP_SENT_SH_APPEND_CH) th)
    else failwith "no") THEN
  ASM_REWRITE_TAC[tls_orelse; tls_opt_all] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) &&
       can (find_term (fun t -> t = `s1:armstate`)) (concl th) &&
       can (find_term (fun t -> try fst(dest_const t) = "s2n_kex_pub"
                                with _ -> false)) (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && is_neg(lhand(concl th))
    then MATCH_MP_TAC th else failwith "no") THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The hash states of the connection are kept: the block of the handshake    *)
(* hashes is kept, and the contexts of AWS-LC (not NULL) keep their          *)
(* relations.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_HASH_STATE_KEPT = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (m0:num) (m1:num)
    (st:int64) ctx alg ready bs (s0:armstate) (s1:armstate).
    s2n_hash_state_gcc13_O2 pc mds mdr m0 st ctx alg ready bs s0 /\
    read (memory :> bytes64 st) s1 = read (memory :> bytes64 st) s0 /\
    read (memory :> bytes32 (word_add st (word 8))) s1 =
    read (memory :> bytes32 (word_add st (word 8))) s0 /\
    read (memory :> bytes8 (word_add st (word 12))) s1 =
    read (memory :> bytes8 (word_add st (word 12))) s0 /\
    read (memory :> bytes64 (word_add st (word 16))) s1 =
    read (memory :> bytes64 (word_add st (word 16))) s0 /\
    read (memory :> bytes64 (word_add st (word 32))) s1 =
    read (memory :> bytes64 (word_add st (word 32))) s0 /\
    (!q a bs. ~(q = word 0) /\ mdr m0 q a bs ==> mdr m1 q a bs)
    ==> s2n_hash_state_gcc13_O2 pc mds mdr m1 st ctx alg ready bs s1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_HCP_HASHES_KEPT = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (m0:num) (m1:num)
    (hs:int64) ctx bss wa wr (s0:armstate) (s1:armstate).
    s2n_handshake_hashes_gcc13_O2 pc mds mdr m0 hs ctx bss wa wr s0 /\
    read (memory :> bytes(hs,s2n_handshake_hashes_size)) s1 =
    read (memory :> bytes(hs,s2n_handshake_hashes_size)) s0 /\
    (!q a bs. ~(q = word 0) /\ mdr m0 q a bs ==> mdr m1 q a bs)
    ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m1 hs ctx bss wa wr s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_handshake_hashes_gcc13_O2")) (concl th)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(REWRITE_RULE[s2n_handshake_hashes_gcc13_O2] th))
    else failwith "no") THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  REPEAT CONJ_TAC THENL
   (map (fun _ ->
      MATCH_MP_TAC S2N_HCP_HASH_STATE_KEPT THEN EXISTS_TAC `m0:num` THEN
      EXISTS_TAC `s0:armstate` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        s2n_hcp_norm_tac THEN S2N_HCP_KEEP2_TAC;
        s2n_hcp_norm_tac THEN S2N_HCP_KEEP2_TAC;
        s2n_hcp_norm_tac THEN S2N_HCP_KEEP2_TAC;
        s2n_hcp_norm_tac THEN S2N_HCP_KEEP2_TAC;
        s2n_hcp_norm_tac THEN S2N_HCP_KEEP2_TAC;
        FIRST_ASSUM ACCEPT_TAC]) (1--8) @
    [FIRST_ASSUM ACCEPT_TAC]));;

let S2N_HCP_HASHES_KEPT2 = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (m0:num) (m1:num)
    (hs:int64) (ctx0:num->int64) (ctx1:num->int64)
    (bss0:num->byte list) (bss1:num->byte list) wa0 wa1 wr0 wr1
    (s0:armstate) (s1:armstate).
    s2n_handshake_hashes_gcc13_O2 pc mds mdr m0 hs ctx0 bss0 wa0 wr0 s0 /\
    read (memory :> bytes(hs,s2n_handshake_hashes_size)) s1 =
    read (memory :> bytes(hs,s2n_handshake_hashes_size)) s0 /\
    (!q a bs. ~(q = word 0) /\ mdr m0 q a bs ==> mdr m1 q a bs) /\
    (!i. i < 8 ==> ctx1 i = ctx0 i) /\ bss1 = bss0 /\
    wa1 = wa0 /\ wr1 = wr0
    ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m1 hs ctx1 bss1 wa1 wr1 s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`; `m0:num`; `m1:num`;
                `hs:int64`; `ctx0:num->int64`; `bss0:num->byte list`;
                `wa0:num`; `wr0:bool`; `s0:armstate`; `s1:armstate`]
               S2N_HCP_HASHES_KEPT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> try fst(dest_const t) = "<" with _ -> false))
         (concl th) && is_forall(concl th)
    then MAP_EVERY ASSUME_TAC
         (map (fun i -> MP (SPEC (mk_small_numeral i) th)
                           (EQT_ELIM(NUM_REDUCE_CONV
                              (mk_binop `(<):num->num->bool`
                                 (mk_small_numeral i) `8`)))) (0--7))
    else failwith "no") THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
              s2n_handshake_hashes_ctxs_gcc13_O2] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_hcp_small_conv =
  DEPTH_CONV (NUM_SUB_CONV ORELSEC NUM_MULT_CONV ORELSEC NUM_ADD_CONV ORELSEC
              NUM_EQ_CONV);;

let S2N_HCP_HASHES_BSS = prove
 (`!P (ms:(byte list)list) (m:byte list) (u1:int16) (u0:int16).
     (~(ms = []) ==> u1 = u0)
     ==> (\a. if a = tls_suite_prf u1 /\ ~(ms = [])
              then s2n_absorbed (tls_p_H P a) ms [EvMsg T m] else []) =
         (\a. if a = tls_suite_prf u0 /\ ~(ms = [])
              then s2n_absorbed (tls_p_H P a) ms [] else [])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `u1:int16 = u0` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[S2N_ABSORBED_RECV; S2N_ABSORBED_NIL]]);;

(* ------------------------------------------------------------------------- *)
(* The keyed HMAC of the record MAC of the initial crypto parameters: the    *)
(* block of the parameters is kept, and the contexts of AWS-LC (not NULL)    *)
(* keep their relations.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_HASH_STATE_IN_BLOCK = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (m0:num) (m1:num)
    (p:int64) k n ctx alg ready bs (s0:armstate) (s1:armstate).
    s2n_hash_state_gcc13_O2 pc mds mdr m0 (word_add p (word k)) ctx alg
      ready bs s0 /\
    read (memory :> bytes(p,n)) s1 = read (memory :> bytes(p,n)) s0 /\
    k + 40 <= n /\
    (!q a bs. ~(q = word 0) /\ mdr m0 q a bs ==> mdr m1 q a bs)
    ==> s2n_hash_state_gcc13_O2 pc mds mdr m1 (word_add p (word k)) ctx alg
          ready bs s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCP_HASH_STATE_KEPT THEN EXISTS_TAC `m0:num` THEN
  EXISTS_TAC `s0:armstate` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`p:int64`; `n:num`; `k:num`; `s0:armstate`; `s1:armstate`]
                 S2N_HCP_BLK_W64) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[];
    MP_TAC(SPECL [`p:int64`; `n:num`; `k + 8`; `s0:armstate`; `s1:armstate`]
                 S2N_HCP_BLK_W32) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
    MP_TAC(SPECL [`p:int64`; `n:num`; `k + 12`; `s0:armstate`; `s1:armstate`]
                 S2N_HCP_BLK_W8) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
    MP_TAC(SPECL [`p:int64`; `n:num`; `k + 16`; `s0:armstate`; `s1:armstate`]
                 S2N_HCP_BLK_W64) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
    MP_TAC(SPECL [`p:int64`; `n:num`; `k + 32`; `s0:armstate`; `s1:armstate`]
                 S2N_HCP_BLK_W64) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
    FIRST_ASSUM ACCEPT_TAC]);;

let s2n_hcp_hs_tac : tactic =
  W(fun (asl,w) ->
    match strip_comb w with
      (hd,[pc;mds;mdr;m;stk;ctx;alg;ready;bs;s])
        when is_const hd && fst(dest_const hd) = "s2n_hash_state_gcc13_O2" ->
        let k = rand(rand stk) in
        MP_TAC(SPECL [pc;mds;mdr;`m0:num`;m;`st:int64`;k;`232`;ctx;alg;ready;
                      bs;`s0:armstate`;s] S2N_HCP_HASH_STATE_IN_BLOCK) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
          DISCH_THEN ACCEPT_TAC]
    | _ -> failwith "no");;

let S2N_HCP_HMAC_KEPT = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H (m0:num) (m1:num)
    (st:int64) ictx ikctx octx okctx alg key (s0:armstate) (s1:armstate).
    s2n_hmac_keyed_gcc13_O2 pc mds mdr H m0 st ictx ikctx octx okctx alg key
      s0 /\
    read (memory :> bytes(st,232)) s1 = read (memory :> bytes(st,232)) s0 /\
    (!q a bs. ~(q = word 0) /\ mdr m0 q a bs ==> mdr m1 q a bs)
    ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m1 st ictx ikctx octx okctx alg
          key s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_hmac_keyed_gcc13_O2")) (concl th)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(REWRITE_RULE[s2n_hmac_keyed_gcc13_O2;
                                  s2n_hmac_ctxs_gcc13_O2] th))
    else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if is_exists(concl th) then X_CHOOSE_TAC `r:bool` th
    else failwith "no") THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2] THEN
  REPEAT CONJ_TAC THENL
   (map (fun _ ->
      FIRST
       [S2N_HCP_KEEP2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        W(fun (asl,w) ->
          match strip_comb w with
            (hd,[m;x;a;bs])
              when hd = `mdr:num->int64->num->byte list->bool` ->
              let pers = snd(find (fun (_,th) ->
                is_forall(concl th) &&
                can (find_term (fun t -> t = `m1:num`)) (concl th)) asl) in
              MP_TAC(SPECL [x;a;bs] pers) THEN ANTS_TAC THENL
               [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]
          | _ -> failwith "no");
        s2n_hcp_hs_tac;
        W(fun (asl,w) ->
          if is_exists w then EXISTS_TAC `r:bool` THEN s2n_hcp_hs_tac
          else failwith "no");
        MP_TAC(SPECL [`st:int64`; `232`; `0`; `s0:armstate`; `s1:armstate`]
                 S2N_HCP_BLK_W32) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
        REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[]]) (1--31)));;

let S2N_HCP_INI_HMAC_KEPT = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) (m0:num) (m1:num) (ini:int64) ictx ikctx
    octx okctx key (s0:armstate) (s1:armstate).
    s2n_hmac_keyed_gcc13_O2 pc mds mdr H m0 (word_add ini (word 40)) ictx
      ikctx octx okctx 0 key s0 /\
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s1 =
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s0 /\
    (!q a bs. ~(q = word 0) /\ mdr m0 q a bs ==> mdr m1 q a bs)
    ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m1 (word_add ini (word 40)) ictx
          ikctx octx okctx 0 key s1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                `mdr:num->int64->num->byte list->bool`;
                `H:num->byte list->byte list`; `m0:num`; `m1:num`;
                `word_add ini (word 40):int64`; `ictx:int64`; `ikctx:int64`;
                `octx:int64`; `okctx:int64`; `0`; `key:byte list`;
                `s0:armstate`; `s1:armstate`] S2N_HCP_HMAC_KEPT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`ini:int64`; `s2n_crypto_parameters_size:num`; `40`; `232`;
                  `s0:armstate`; `s1:armstate`] S2N_HCP_BLK_BYTES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCP_INT_HASHES = prove
 (S2N_HCP_INT_HASHES_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hent = CONJUNCT1 th in
    let r1 = CONJUNCT2 th in
    let hag = CONJUNCT1 r1 in
    let r2 = CONJUNCT2 r1 in
    let hhs = CONJUNCT1 r2 in
    let r3 = CONJUNCT2 r2 in
    let hblk = REWRITE_RULE[hhs] (CONJUNCT1 r3) in
    let r4 = CONJUNCT2 r3 in
    let hini = CONJUNCT1 r4 in
    let r4b = CONJUNCT2 r4 in
    let hinik = REWRITE_RULE[hini] (CONJUNCT1 r4b) in
    let r4c = CONJUNCT2 r4b in
    let hevp = CONJUNCT1 r4c in
    let r5 = CONJUNCT2 r4c in
    let hmdr = CONJUNCT1 r5 in
    let r6 = CONJUNCT2 r5 in
    let hsuite = CONJUNCT1 r6 in
    let honehot = CONJUNCT2 r6 in
    let hent' = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (REWRITE_RULE[s2n_int_hashes; LET_DEF; LET_END_DEF] hent) in
    let e1 = CONJUNCT1 hent' in
    let q1 = CONJUNCT2 hent' in
    let e2 = CONJUNCT1 q1 in
    let q2 = CONJUNCT2 q1 in
    let e3 = CONJUNCT1 q2 in
    let q3 = CONJUNCT2 q2 in
    let ehm = last (CONJUNCTS hent') in
    SUBST_ALL_TAC hhs THEN
    ASSUME_TAC hag THEN ASSUME_TAC hblk THEN ASSUME_TAC hinik THEN
    ASSUME_TAC hevp THEN
    ASSUME_TAC hmdr THEN ASSUME_TAC hsuite THEN ASSUME_TAC honehot THEN
    REWRITE_TAC[s2n_int_hashes; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    S2N_HCP_KEEP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC e1;
      ASM_REWRITE_TAC[] THEN ACCEPT_TAC e2;
      W(fun (asl,w) ->
        let a0 = snd(strip_comb(concl e3)) and a1 = snd(strip_comb w) in
        let [pc;mds;mdr;m0;hs;ctx0;bss0;wa0;wr0;s0] = a0 in
        let [_;_;_;m1;_;ctx1;bss1;wa1;wr1;s1] = a1 in
        MP_TAC(SPECL [pc;mds;mdr;m0;m1;hs;ctx0;ctx1;bss0;bss1;wa0;wa1;wr0;wr1;
                      s0;s1] S2N_HCP_HASHES_KEPT2) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [ACCEPT_TAC e3;
            FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC;
            CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
            CONV_TAC(DEPTH_CONV BETA_CONV) THEN
            CONV_TAC s2n_hcp_small_conv THEN
            REWRITE_TAC[COND_CLAUSES] THEN S2N_HCP_KEEP2_TAC;
            MATCH_MP_TAC S2N_HCP_HASHES_BSS THEN FIRST_ASSUM ACCEPT_TAC;
            S2N_HCP_KEEP2_TAC THEN REFL_TAC;
            S2N_HCP_KEEP2_TAC THEN REFL_TAC];
          DISCH_THEN ACCEPT_TAC]);
      REWRITE_TAC[s2n_rel_hash_fl] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[tls_ev_msgs; APPEND_EQ_NIL; NOT_CONS_NIL; NOT_CLAUSES;
                  IMP_CLAUSES] THEN ACCEPT_TAC honehot;
      MP_TAC ehm THEN
      DISCH_THEN(X_CHOOSE_THEN `ictx:int64`
        (X_CHOOSE_THEN `ikctx:int64`
          (X_CHOOSE_THEN `octx:int64`
            (X_CHOOSE_THEN `okctx:int64`
              (X_CHOOSE_THEN `mkey:byte list` STRIP_ASSUME_TAC))))) THEN
      MAP_EVERY EXISTS_TAC [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                            `okctx:int64`; `mkey:byte list`] THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
                      `mdr:num->int64->num->byte list->bool`;
                      `tls_p_H P:num->byte list->byte list`;
                      `read (memory :> bytes(ka,kl)) s0`;
                      `read (memory :> bytes(ka,kl)) s1`;
                      `read (memory :> bytes64
                         (word_add conn (word s2n_connection__initial))) s0`;
                      `ictx:int64`; `ikctx:int64`; `octx:int64`;
                      `okctx:int64`; `mkey:byte list`; `s0:armstate`;
                      `s1:armstate`] S2N_HCP_INI_HMAC_KEPT) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN ACCEPT_TAC];
        (* D1b-xiv, B2: the four contexts are none of the eight contexts of
           the hashes, whose pointers are those of the entry *)
        W(fun (asl,w) ->
          let is_ctxs t = is_comb t && is_const(rator t) &&
            fst(dest_const(rator t)) = "s2n_handshake_hashes_ctxs_gcc13_O2" in
          let ctxs1 = find_term is_ctxs w in
          let h0 = snd(find (fun (_,th) ->
            (try fst(dest_const(fst(strip_comb(concl th)))) = "ALL"
             with Failure _ -> false) &&
            can (find_term is_ctxs) (concl th)) asl) in
          let ctxs0 = find_term is_ctxs (concl h0) in
          SUBGOAL_THEN (mk_eq(ctxs1,ctxs0))
            (fun eq -> SUBST1_TAC eq THEN ACCEPT_TAC h0) THEN
          REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; CONS_11] THEN
          REPEAT CONJ_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
          CONV_TAC s2n_hcp_small_conv THEN REWRITE_TAC[COND_CLAUSES] THEN
          S2N_HCP_KEEP2_TAC)]]));;

(* ------------------------------------------------------------------------- *)
(* What a ClientHello handler finds in the connection, after the hello.      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_FILTER_CH_APPEND = prove
 (`!ms body. ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                 (APPEND ms [tls_handshake (word 1:byte,body)]) = [])`,
  REWRITE_TAC[FILTER_APPEND; FILTER; S2N_HCP_HD_HANDSHAKE;
              tls_msg_client_hello;
              APPEND_EQ_NIL; NOT_CONS_NIL; tls_handshake; HD]);;

let S2N_HCP_HRR_HD = prove
 (`!h. tls_hello_retry_request h
        ==> ~(h = []) /\ ~(HD h = tls_msg_client_hello)`,
  GEN_TAC THEN REWRITE_TAC[tls_hello_retry_request] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[tls_handshake; HD; NOT_CONS_NIL; tls_msg_client_hello;
                  tls_msg_server_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HCP_NO_HRR_FIRST = prove
 (`!ms body. S2N_HCP_MS_SHAPE ms
    ==> ~(tls_has_hrr (APPEND ms [tls_handshake (word 1:byte,body)]) /\
          LENGTH (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                   (APPEND ms [tls_handshake (word 1:byte,body)])) = 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
       STRIP_ASSUME_TAC))) THENL
   [REWRITE_TAC[APPEND; tls_has_hrr; LENGTH] THEN ARITH_TAC;
    SUBST_ALL_TAC(ASSUME `ms:(byte list)list = [c;h]`) THEN
    SUBGOAL_THEN `~(HD (h:byte list) = tls_msg_client_hello)` ASSUME_TAC THENL
     [ASM_MESON_TAC[S2N_HCP_HRR_HD]; ALL_TAC] THEN
    ASM_REWRITE_TAC[APPEND; FILTER; S2N_HCP_HD_HANDSHAKE; LENGTH] THEN
    REWRITE_TAC[tls_handshake; HD; NOT_CONS_NIL; tls_msg_client_hello] THEN
    UNDISCH_TAC `HD (c:byte list) = tls_msg_client_hello` THEN
    REWRITE_TAC[tls_msg_client_hello] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The stored hello: the message as its header of 4 bytes and its body.      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_SUB_LIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 n m.
     SUB_LIST(LENGTH l1 + n,m) (APPEND l1 l2) = SUB_LIST(n,m) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_HCP_HS_HEADER = prove
 (`!(t:byte) body.
     ?h4. LENGTH h4 = 4 /\ tls_handshake (t,body) = APPEND h4 body`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `CONS (t:byte) (tls_uint 3 (LENGTH(body:byte list)))` THEN
  REWRITE_TAC[LENGTH; LENGTH_TLS_UINT; tls_handshake; tls_vector; APPEND] THEN
  ARITH_TAC);;

let S2N_HCP_HS_SUBLISTS = prove
 (`!body:byte list.
     34 <= LENGTH body
     ==> LENGTH (tls_handshake (word 1:byte,body)) - 4 = LENGTH body /\
         SUB_LIST(4,2) (tls_handshake (word 1:byte,body)) =
         SUB_LIST(0,2) body /\
         SUB_LIST(6,32) (tls_handshake (word 1:byte,body)) =
         SUB_LIST(2,32) body /\
         SUB_LIST(38,LENGTH (tls_handshake (word 1:byte,body)) - 38)
                  (tls_handshake (word 1:byte,body)) =
         SUB_LIST(34,LENGTH body - 34) body /\
         SUB_LIST(4,LENGTH (tls_handshake (word 1:byte,body)) - 4)
                  (tls_handshake (word 1:byte,body)) = body`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `h4:byte list` STRIP_ASSUME_TAC
    (SPECL [`word 1:byte`; `body:byte list`] S2N_HCP_HS_HEADER) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    MP_TAC(ISPECL [`h4:byte list`; `body:byte list`; `0`; `2`]
             S2N_HCP_SUB_LIST_APPEND_RIGHT) THEN
    ASM_REWRITE_TAC[ADD_0];
    MP_TAC(ISPECL [`h4:byte list`; `body:byte list`; `2`; `32`]
             S2N_HCP_SUB_LIST_APPEND_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
    MP_TAC(ISPECL [`h4:byte list`; `body:byte list`; `34`;
                  `(4 + LENGTH(body:byte list)) - 38`]
             S2N_HCP_SUB_LIST_APPEND_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(4 + LENGTH(body:byte list)) - 38 = LENGTH body - 34`
      (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `34 <= LENGTH(body:byte list)` THEN ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
    REWRITE_TAC[ADD_SUB2] THEN
    MP_TAC(ISPECL [`h4:byte list`; `body:byte list`; `0`;
                   `LENGTH(body:byte list)`]
             S2N_HCP_SUB_LIST_APPEND_RIGHT) THEN
    ASM_REWRITE_TAC[ADD_0; SUB_LIST_LENGTH]]);;

let S2N_HCP_LAST_FILTER_CH = prove
 (`!ms body.
     LAST (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
             (APPEND ms [tls_handshake (word 1:byte,body)])) =
     tls_handshake (word 1:byte,body)`,
  REWRITE_TAC[FILTER_APPEND; FILTER; S2N_HCP_HD_HANDSHAKE;
              tls_msg_client_hello;
              tls_handshake; HD; NOT_CONS_NIL; S2N_HCP_LAST_APPEND1]);;

(* D1b-xv, item 4: the conjunct of s2n_int_fresh about the KEM blobs and    *)
(* the key slots has the premise that the messages of the trace, without    *)
(* the last one, have no ServerHello (the trace at the entry of a hello is  *)
(* empty or CH1, HRR; with the new hello it is CH, or CH1, HRR, CH2).       *)
let S2N_HCP_BUTLAST_APPEND1 = prove
 (`!(l:A list) (x:A). BUTLAST (APPEND l [x]) = l`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; BUTLAST; APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_HCP_DEC_SH_CH = prove
 (`!c:byte list. ~(c = []) /\ HD c = tls_msg_client_hello
     ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello c = NONE`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_dec_typed] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake c` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[tls_dec_typed_aux];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte`
      (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)) THEN
    UNDISCH_TAC `tls_decode tls_get_handshake c = SOME (u,body)` THEN
    REWRITE_TAC[HS_DEC] THEN STRIP_TAC THEN
    UNDISCH_TAC `HD (c:byte list) = tls_msg_client_hello` THEN
    ASM_REWRITE_TAC[tls_handshake; HD] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[tls_dec_typed_aux; tls_msg_client_hello;
                    tls_msg_server_hello] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]]);;

let S2N_HCP_SENT_SH_SHAPE = prove
 (`!ms:(byte list)list. S2N_HCP_MS_SHAPE ms ==> ~tls_sent_sh ms`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
      STRIP_ASSUME_TAC))) THENL
   [REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; option_DISTINCT];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> t = `tls_hello_retry_request`))
          (concl th))) THEN
    REWRITE_TAC[TLS_HRR_EVAL] THEN
    MP_TAC(ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello h`
           (cases "option")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tls_opt_all] THEN
    REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; tls_orelse;
                tls_sh_is_hrr] THEN
    ASM_REWRITE_TAC[tls_orelse; option_INJ] THEN
    MESON_TAC[]]);;

let S2N_HCP_SENT_SH_BUTLAST = prove
 (`!ms:(byte list)list. S2N_HCP_MS_SHAPE ms ==> ~tls_sent_sh (BUTLAST ms)`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
      STRIP_ASSUME_TAC))) THENL
   [REWRITE_TAC[BUTLAST; tls_sent_sh; tls_ms_sh; tls_last_dec;
                option_DISTINCT];
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      try fst(dest_var(lhs(concl th))) = "ms" with _ -> false)) THEN
    REWRITE_TAC[BUTLAST_CLAUSES] THEN
    MP_TAC(SPEC `c:byte list` S2N_HCP_DEC_SH_CH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; tls_orelse] THEN
    ASM_REWRITE_TAC[tls_orelse; option_DISTINCT]]);;

let S2N_HCP_INT_FRESH = prove
 (S2N_HCP_INT_FRESH_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let hent = el 0 hs and hag = el 1 hs and hshape = el 2 hs in
    let hch = el 13 hs in
    let hcur = REWRITE_RULE[LET_DEF; LET_END_DEF; hch; tls_opt_all]
                 (el 5 hs) in
    let hsni = REWRITE_RULE[s2n_hcp_agree_eq hag
      `read (memory :> bytes64 (word_add conn (word 8))) s1`] (el 10 hs) in
    let hent' = REWRITE_RULE[s2n_int_fresh; LET_DEF; LET_END_DEF] hent in
    (* the four KEM facts of the entry: the premise of the last conjunct   *)
    (* holds for the two shapes of the trace                               *)
    let kem0 = MP (find (fun th -> is_imp(concl th) &&
                  can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "BUTLAST")) (concl th))
                (CONJUNCTS hent'))
              (MP (SPEC `tls_ev_msgs tr` S2N_HCP_SENT_SH_BUTLAST) hshape) in
    (* the server's KEM blobs (conn + 680) lie in a gap of the agreement *)
    let ag680 = PURE_REWRITE_RULE[ARITH_RULE `680 = 664 + 16`]
      (s2n_hcp_agree_eq hag
        `read (memory :> bytes (word_add conn (word 680),72)) s1`) in
    MAP_EVERY ASSUME_TAC
      [hag; el 3 hs; el 4 hs; hcur; el 6 hs; el 7 hs; el 8 hs; el 9 hs;
       hsni; hent'; el 11 hs; el 12 hs; hch; el 14 hs; el 15 hs;
       el 16 hs; el 17 hs; ag680; kem0] THEN
    ASSUME_TAC(EQF_INTRO(MP (SPECL [`tls_ev_msgs tr`; `body:byte list`]
                               S2N_HCP_NO_HRR_FIRST) hshape)) THEN
    ASSUME_TAC(EQF_INTRO(MP (SPEC `tls_ev_msgs tr` S2N_HCP_SENT_SH_SHAPE)
                               hshape)) THEN
    ASSUME_TAC(EQF_INTRO(MP (SPEC `tls_ev_msgs tr` S2N_HCP_SENT_SH_BUTLAST)
                               hshape))) THEN
  REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF; S2N_HCP_EV_MSGS_APPEND;
              S2N_HCP_FILTER_CH_APPEND; S2N_HCP_LAST_FILTER_CH;
              S2N_HCP_MS_CH_APPEND; S2N_HCP_BUTLAST_APPEND1] THEN
  S2N_HCP_KEEP_TAC THEN
  ASM_REWRITE_TAC[tls_orelse; tls_opt_all]);;

let S2N_HCP_INT_CH = prove
 (S2N_HCP_INT_CH_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let a1 = find (fun h -> is_eq(concl h) &&
                            rand(concl h) = `SOME (ch:tls_client_hello)`) hs in
    let a2 = last (filter (fun h -> is_eq(concl h) &&
         (try fst(dest_const(rator(lhs(concl h)))) = "tls_msg_ch"
          with Failure _ -> false)) hs) in
    let ch_eq = REWRITE_RULE[option_INJ] (TRANS (SYM a1) a2) in
    MAP_EVERY ASSUME_TAC hs THEN
    ASSUME_TAC(MP (SPEC `body:byte list` S2N_HCP_HS_SUBLISTS)
                  (CONJUNCT1 th)) THEN
    SUBST_ALL_TAC ch_eq) THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) &&
       can (find_term (fun t -> try fst(dest_const t) = "SUB_LIST"
                                with _ -> false)) (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else failwith "no") THEN
  REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF; S2N_HCP_EV_MSGS_APPEND;
              S2N_HCP_FILTER_CH_APPEND; S2N_HCP_LAST_FILTER_CH] THEN
  ASM_REWRITE_TAC[S2N_HCP_MS_CH_APPEND; tls_orelse; tls_opt_all] THEN
  MAP_EVERY EXISTS_TAC [`hello:tls_client_hello`; `hrest:byte list`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* What the entry invariant says of the stored hello and of the blobs of the *)
(* stuffers (S2N_HCP_ENTRY_APART): the blocks of the stuffers are not the    *)
(* block of the hello, and the live block at the address of the hello is the *)
(* hello.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_NOV_SAME = prove
 (`!(a:int64) m n. nonoverlapping (a,m) (a,n) ==> m = 0 \/ n = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonoverlapping; nonoverlapping_modulo] THEN
  DISCH_TAC THEN ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `0`]) THEN REWRITE_TAC[CONG_REFL] THEN
  ARITH_TAC);;

let S2N_HCP_LENGTH_BYTELIST = prove
 (`!(a:int64) n (s:armstate). LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read;
              LENGTH_BYTELIST_OF_NUM]);;

let S2N_HCP_PW12 = prove
 (`!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:int64#num.
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> nonoverlapping x6 x11 /\ nonoverlapping x8 x11 /\
         nonoverlapping x10 x11`,
  REWRITE_TAC[PAIRWISE; ALL] THEN MESON_TAC[]);;

(* the size of the stored hello: its content has the 32 bytes of the random *)

let S2N_HCP_CH_RAW_SIZE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s0:armstate).
     s2n_int_ch conn live h ms s0 /\
     ~(read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0 =
       word 0)
     ==> 32 <= val(read (memory :> bytes32
           (word_add conn
             (word s2n_connection__client_hello__raw_message__size))) s0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms =
                 ([]:(byte list)list)` THENL
   [FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) &&
         (try rand(lhand(concl th)) = `[]:(byte list)list` with _ -> false)
      then MP_TAC(MP th (ASSUME `FILTER (\m. ~(m = []) /\
                     HD m = tls_msg_client_hello) ms =
                     ([]:(byte list)list)`))
      else failwith "no") THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && is_neg(lhand(concl th))
      then MP_TAC(MP th (ASSUME `~(FILTER (\m. ~(m = []) /\
                     HD m = tls_msg_client_hello) ms =
                     ([]:(byte list)list))`))
      else failwith "no") THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:byte list->num` o
      check (fun th ->
        is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "read"
         with _ -> false) &&
        (try fst(dest_const(rator(rator(rhs(concl th))))) = "APPEND"
         with _ -> false))) THEN
    REWRITE_TAC[S2N_HCP_LENGTH_BYTELIST; LENGTH_APPEND; LENGTH_REPLICATE] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhs(concl th) = `val (read (memory :> bytes32
            (word_add conn (word 2760))) (s0:armstate))`
      then REWRITE_TAC[th] else failwith "no") THEN
    ARITH_TAC]);;

(* a stuffer whose block is that of the hello, with both sizes positive *)

let S2N_HCP_APART_ABS = prove
 (`!(d:int64) (c:int64) m n (fl:bool).
     nonoverlapping (if fl then s2n_fp_blk d m else (word 0:int64,0))
                    (s2n_fp_blk c n) /\
     fl /\ ~(d = word 0) /\ d = c /\ 0 < m /\ 0 < n
     ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC `nonoverlapping (if fl then s2n_fp_blk d m
                               else (word 0:int64,0)) (s2n_fp_blk d n)` THEN
  ASM_REWRITE_TAC[s2n_fp_blk] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_NOV_SAME) THEN
  ASM_ARITH_TAC);;

let S2N_HCP_APART_ABS2 = prove
 (`!(d:int64) (c:int64) m n.
     nonoverlapping (s2n_fp_blk d m) (s2n_fp_blk c n) /\
     ~(d = word 0) /\ d = c /\ 0 < m /\ 0 < n
     ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC `nonoverlapping (s2n_fp_blk d m) (s2n_fp_blk d n)` THEN
  ASM_REWRITE_TAC[s2n_fp_blk] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_NOV_SAME) THEN
  ASM_ARITH_TAC);;

(* live blocks at distinct addresses: two blocks at one address are one *)

let s2n_hcp_is_all th =
  (try fst(dest_const(rator(rator(concl th)))) = "ALL" with _ -> false);;

let S2N_HCP_DISTINCT_UNIQUE = prove
 (`!(l:(int64#num)list) (a:int64) m (b:int64) n.
     PAIRWISE (\(p,m) (q,n). ~(p = q)) l /\ MEM (a,m) l /\ MEM (b,n) l /\
     a = b ==> m = n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; ALL] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`; `b:int64`; `n:num`] THEN
  MP_TAC(ISPEC `h:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:int64` (X_CHOOSE_THEN `h2:num`
    SUBST_ALL_TAC)) THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[PAIR_EQ];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[PAIR_EQ] o
      check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
        (try fst(dest_const(rator(rator(lhs(concl th))))) = ","
         with _ -> false))) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
                  check s2n_hcp_is_all) THEN
    DISCH_THEN(MP_TAC o SPEC `(b:int64,n:num)`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[PAIR_EQ] o
      check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
        (try fst(dest_const(rator(rator(lhs(concl th))))) = ","
         with _ -> false))) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
                  check s2n_hcp_is_all) THEN
    DISCH_THEN(MP_TAC o SPEC `(a:int64,m:num)`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let S2N_HCP_OLD_ONLY_OF = prove
 (`!(live:H->(int64#num)list) (h:H) (cdata:int64) (n:num).
     ALL (\(p,n). ~(p = word 0)) (live h) /\
     PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h) /\
     (~(cdata = word 0) ==> MEM (cdata,n) (live h))
     ==> S2N_HCP_OLD_ONLY live h cdata n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCP_OLD_ONLY] THEN STRIP_TAC THEN
  X_GEN_TAC `b:int64#num` THEN
  MP_TAC(ISPEC `b:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:int64` (X_CHOOSE_THEN `b2:num`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[FST; PAIR_EQ] THEN STRIP_TAC THEN
  ASM_CASES_TAC `cdata:int64 = word 0` THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
                  check s2n_hcp_is_all) THEN
    DISCH_THEN(MP_TAC o SPEC `(b1:int64,b2:num)`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && is_neg(lhand(concl th))
      then MP_TAC(MP th (ASSUME `~(cdata:int64 = word 0)`))
      else failwith "no") THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`(live:H->(int64#num)list) (h:H)`; `cdata:int64`;
                   `n:num`; `b1:int64`; `b2:num`]
             S2N_HCP_DISTINCT_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* the last owned block is that of the hello *)

let S2N_HCP_OWNED_LAST = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s0:armstate).
     ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s0) /\
     ~(read (memory :> bytes64
         (word_add conn
           (word s2n_connection__client_hello__raw_message__data))) s0 =
       word 0) /\
     ~(val(read (memory :> bytes32
         (word_add conn
           (word s2n_connection__client_hello__raw_message__size))) s0) = 0)
     ==> MEM (read (memory :> bytes64
               (word_add conn
                 (word s2n_connection__client_hello__raw_message__data))) s0,
              val(read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__client_hello__raw_message__size))) s0))
             (live h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; ALL] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let n = length cs in
    let hlast = el (n - 3) cs and hd0 = el (n - 2) cs in
    let hsz = el (n - 1) cs in
    ACCEPT_TAC(REWRITE_RULE[s2n_fp_blk; EQF_INTRO hd0; EQF_INTRO hsz;
                            COND_CLAUSES; SND; OR_CLAUSES] hlast)));;

(* the reads of the connection and the terms of the owned blocks *)

let s2n_hcp_r64 k = parse_term (Printf.sprintf
  "read (memory :> bytes64 (word_add conn (word %d))) s0" k);;
let s2n_hcp_r32v k = parse_term (Printf.sprintf
  "val(read (memory :> bytes32 (word_add conn (word %d))) s0)" k);;
let s2n_hcp_r8 k = parse_term (Printf.sprintf
  "read (memory :> bytes8 (word_add conn (word %d))) s0" k);;
let s2n_hcp_bit0 k =
  mk_comb(mk_comb(`bit:num->byte->bool`,`0`),s2n_hcp_r8 k);;
let s2n_hcp_craw = s2n_hcp_r64 2752;;
let s2n_hcp_nraw = s2n_hcp_r32v 2760;;
let s2n_hcp_nz t = mk_neg(mk_eq(t,`word 0:int64`));;

let s2n_hcp_head_is name th =
  (try fst(dest_const(fst(strip_comb(concl th)))) = name with _ -> false);;

(* the unfolding of the entry facts, and the three overlaps with the hello *)

let S2N_HCP_EA_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0 =
       word 0)
     ==> 32 <= val(read (memory :> bytes32
           (word_add conn
             (word s2n_connection__client_hello__raw_message__size))) s0)`
    ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC S2N_HCP_CH_RAW_SIZE THEN
    MAP_EVERY EXISTS_TAC [`live:H->(int64#num)list`; `h:H`;
                          `ms:(byte list)list`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_hcp_head_is "s2n_int_heap" th then
      MAP_EVERY ASSUME_TAC
        (CONJUNCTS(REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th))
    else failwith "no") THEN
  SUBGOAL_THEN
   `~(read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0 =
      word 0)
    ==> MEM (read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0,
          val(read (memory :> bytes32
          (word_add conn
            (word s2n_connection__client_hello__raw_message__size))) s0))
         ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC S2N_HCP_OWNED_LAST THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(fun hr ->
      if is_imp(concl hr) && is_neg(lhand(concl hr)) &&
         (try rand(rator(rand(concl hr))) = `32` with _ -> false)
      then MP_TAC(MP hr (ASSUME `~(read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s0 =
      word 0)`))
      else failwith "no") THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_hcp_head_is "s2n_int_blobs" th then
      MAP_EVERY ASSUME_TAC
        (CONJUNCTS(REWRITE_RULE[s2n_int_blobs; LET_DEF; LET_END_DEF] th))
    else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_hcp_head_is "s2n_int_out" th then
      MAP_EVERY ASSUME_TAC
        (CONJUNCTS(REWRITE_RULE[s2n_int_out; LET_DEF; LET_END_DEF] th))
    else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_hcp_head_is "s2n_int_hio" th then
      ASSUME_TAC(REWRITE_RULE[s2n_int_hio; LET_DEF; LET_END_DEF] th)
    else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(rator(rator(concl th)))) = "PAIRWISE" &&
            rand(concl th) = `s2n_owned conn s0`
        with _ -> false)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(MATCH_MP S2N_HCP_PW12
             (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))
    else failwith "no") THEN
  RULE_ASSUM_TAC(CONV_RULE s2n_hcp_norm_conv) THEN
  REWRITE_TAC[S2N_HCP_BLOBS_APART; ALL; LET_DEF; LET_END_DEF] THEN
  s2n_hcp_norm_tac THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC;
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_HCP_OLD_ONLY_OF THEN ASM_REWRITE_TAC[]]];;

(* a view or a stuffer without a block of its own *)

let s2n_hcp_neg_bit_tac k =
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = mk_neg(s2n_hcp_bit0 k) then MP_TAC th
    else failwith "no") THEN
  ASM_REWRITE_TAC[];;

(* the stuffer with the data pointer at dof is not the hello: D = C and the *)
(* hello has 32 bytes at least                                               *)

let s2n_hcp_start_tac dof =
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN (s2n_hcp_nz s2n_hcp_craw) ASSUME_TAC THENL
   [UNDISCH_TAC (s2n_hcp_nz (s2n_hcp_r64 dof)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_binary "<" (`0`,s2n_hcp_nraw)) ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = s2n_hcp_nz s2n_hcp_craw &&
         (try fst(dest_const(rator(rator(rand(concl th))))) = "<="
          with _ -> false)
      then MP_TAC th else failwith "no") THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC];;

let S2N_HCP_EA_CASES =
  [(* header_in *)
   s2n_hcp_neg_bit_tac 1668;
   (* buffer_in *)
   s2n_hcp_start_tac 1672 THEN
   SUBGOAL_THEN (mk_binary "<" (`0`,s2n_hcp_r32v 1680)) ASSUME_TAC THENL
    [FIRST_X_ASSUM(fun th ->
       if is_imp(concl th) &&
          lhand(concl th) = s2n_hcp_nz (s2n_hcp_r64 1672)
       then MP_TAC th else failwith "no") THEN
     ASM_REWRITE_TAC[] THEN ARITH_TAC;
     ALL_TAC] THEN
   MP_TAC(SPECL [s2n_hcp_r64 1672; s2n_hcp_craw; s2n_hcp_r32v 1680;
                 s2n_hcp_nraw; s2n_hcp_bit0 1708] S2N_HCP_APART_ABS) THEN
   ASM_REWRITE_TAC[];
   (* in *)
   STRIP_TAC THEN
   FIRST_X_ASSUM(fun th ->
     if is_imp(concl th) && lhand(concl th) = s2n_hcp_bit0 1748
     then MP_TAC th else failwith "no") THEN
   ASM_REWRITE_TAC[];
   (* out *)
   s2n_hcp_start_tac 1752 THEN
   SUBGOAL_THEN (mk_binary "<" (`0`,s2n_hcp_r32v 1760)) ASSUME_TAC THENL
    [FIRST_X_ASSUM(fun th ->
       if is_imp(concl th) &&
          lhand(concl th) = s2n_hcp_nz (s2n_hcp_r64 1752)
       then MP_TAC th else failwith "no") THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     UNDISCH_TAC `MIN (val (read (memory :> bytes16
                          (word_add conn (word 2064))) s0)) 16384 + 22 <=
                  val (read (memory :> bytes32
                          (word_add conn (word 1760))) s0)` THEN
     ARITH_TAC;
     ALL_TAC] THEN
   MP_TAC(SPECL [s2n_hcp_r64 1752; s2n_hcp_craw; s2n_hcp_r32v 1760;
                 s2n_hcp_nraw; s2n_hcp_bit0 1788] S2N_HCP_APART_ABS) THEN
   ASM_REWRITE_TAC[];
   (* alert_in *)
   s2n_hcp_neg_bit_tac 1852;
   (* handshake.io *)
   s2n_hcp_start_tac 1872 THEN
   FIRST_X_ASSUM(fun th ->
     if is_conj(concl th) && is_disj(concl (CONJUNCT2(CONJUNCT2 th)))
     then DISJ_CASES_THEN2
            (fun x -> MAP_EVERY ASSUME_TAC (CONJUNCTS x))
            (fun y -> MAP_EVERY ASSUME_TAC (CONJUNCTS y))
            (CONJUNCT2(CONJUNCT2 th))
     else failwith "no") THENL
    [SUBGOAL_THEN (mk_binary "<" (`0`,s2n_hcp_r32v 1880)) ASSUME_TAC THENL
      [FIRST_X_ASSUM(fun th ->
         if concl th = mk_binary "<=" (`17413`,s2n_hcp_r32v 1880)
         then MP_TAC th else failwith "no") THEN ARITH_TAC;
       ALL_TAC] THEN
     MP_TAC(SPECL [s2n_hcp_r64 1872; s2n_hcp_craw; s2n_hcp_r32v 1880;
                   s2n_hcp_nraw] S2N_HCP_APART_ABS2) THEN
     ASM_REWRITE_TAC[];
     FIRST_X_ASSUM(fun th ->
       if concl th = mk_eq(s2n_hcp_r64 1872,`word 0:int64`) then MP_TAC th
       else failwith "no") THEN
     ASM_REWRITE_TAC[]]];;

let S2N_HCP_ENTRY_APART = prove
 (S2N_HCP_ENTRY_APART_STMT,
  S2N_HCP_EA_TAC THENL S2N_HCP_EA_CASES);;

(* ------------------------------------------------------------------------- *)
(* PART 2. S2N_HCP_INT_HEAP: the facts about regions, the owned blocks, the  *)
(* foreign regions and the certificates, and then the proof. Regions: the    *)
(* empty region, a region inside a region that it does not overlap.          *)
(* ------------------------------------------------------------------------- *)

(* a constant of the given name occurs in the term *)

let s2n_hcp_has_c name tm =
  can (find_term (fun t -> try fst(dest_const t) = name with _ -> false)) tm;;

let S2N_HCP_NOV_EMPTY = prove
 (`!(r:int64#num) (x:int64#num). SND r = 0
     ==> nonoverlapping r x /\ nonoverlapping x r`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `r:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `k:num`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `x:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int64` (X_CHOOSE_THEN `m:num`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SND] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
  REWRITE_TAC[]);;

let S2N_HCP_CONTAINED_REFL = prove
 (`!(a:int64) k. contained (a,k) (a,k)`,
  REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]);;

let S2N_HCP_CONT_NOV_EMPTY = prove
 (`!(r:int64#num) (b:int64#num).
     contained r b /\ nonoverlapping r b ==> SND r = 0`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `r:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `k:num`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `b:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int64` (X_CHOOSE_THEN `m:num`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `c:int64`; `m:num`; `a:int64`; `k:num`;
                 `a:int64`; `k:num`] NONOVERLAPPING_SUBREGIONS) THEN
  ASM_REWRITE_TAC[S2N_HCP_CONTAINED_REFL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_NOV_SAME) THEN
  REWRITE_TAC[]);;

let S2N_HCP_NOV_MONO = prove
 (`!(r:int64#num) (b:int64#num) (x:int64#num).
     contained r b /\ nonoverlapping b x ==> nonoverlapping r x`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `r:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `k:num`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `b:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int64` (X_CHOOSE_THEN `m:num`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `x:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int64` (X_CHOOSE_THEN `j:num`
    SUBST_ALL_TAC)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:int64`; `m:num`; `d:int64`; `j:num`; `a:int64`; `k:num`;
                 `d:int64`; `j:num`] NONOVERLAPPING_SUBREGIONS) THEN
  ASM_REWRITE_TAC[S2N_HCP_CONTAINED_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The owned blocks other than the stored hello are not its block.           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_OWN_KEPT = prove
 (`!(live:H->(int64#num)list) (h:H) (cdata:int64) (n:num) (x:int64#num).
     S2N_HCP_OLD_ONLY live h cdata n /\
     (SND x = 0 \/ MEM x (live h)) /\
     nonoverlapping x (s2n_fp_blk cdata n)
     ==> SND x = 0 \/ (MEM x (live h) /\ ~(FST x = cdata))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCP_OLD_ONLY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_CASES_TAC `SND (x:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM (x:int64#num) ((live:H->(int64#num)list) (h:H))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = `x:int64#num`
    then SUBST_ALL_TAC th else failwith "no") THEN
  UNDISCH_TAC `nonoverlapping (cdata:int64,n:num) (s2n_fp_blk cdata n)` THEN
  UNDISCH_TAC `~(SND (cdata:int64,n:num) = 0)` THEN
  ASM_REWRITE_TAC[s2n_fp_blk; SND] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HCP_NOV_SAME) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts about the lists of owned blocks and the new block.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_OWNED_KEPT = prove
 (`!(live:H->(int64#num)list) (h:H) (cdata:int64) (n:num)
    (l:(int64#num)list).
     S2N_HCP_OLD_ONLY live h cdata n /\
     ALL (\b. SND b = 0 \/ MEM b (live h)) (APPEND l [s2n_fp_blk cdata n]) /\
     PAIRWISE nonoverlapping (APPEND l [s2n_fp_blk cdata n])
     ==> ALL (\x. SND x = 0 \/ (MEM x (live h) /\ ~(FST x = cdata))) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_APPEND; PAIRWISE_APPEND] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HCP_OWN_KEPT THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:int64#num`; `s2n_fp_blk cdata n`] o
      check (fun th -> is_forall(concl th))) THEN
    ASM_REWRITE_TAC[MEM]]);;

let S2N_HCP_PW_SWAP = prove
 (`!(l:(int64#num)list) (r0:int64#num) (r1:int64#num).
     PAIRWISE nonoverlapping (APPEND l [r0]) /\
     ALL (\x. nonoverlapping x r1) l
     ==> PAIRWISE nonoverlapping (APPEND l [r1])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL; MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ALL_MEM]);;

let S2N_HCP_KEPT_NOV = prove
 (`!(live:H->(int64#num)list) (h:H) (cdata:int64) (r1:int64#num)
    (l:(int64#num)list).
     (!b. MEM b (live h) /\ ~(FST b = cdata) ==> nonoverlapping b r1) /\
     ALL (\x. SND x = 0 \/ (MEM x (live h) /\ ~(FST x = cdata))) l
     ==> ALL (\x. nonoverlapping x r1) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN MATCH_MP_TAC MONO_ALL THEN
  X_GEN_TAC `x:int64#num` THEN BETA_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[S2N_HCP_NOV_EMPTY]; ASM_MESON_TAC[]]);;

let S2N_HCP_FOREIGN_LIVE = prove
 (`!(live:H->(int64#num)list) (h:H) (h1:H) (cdata:int64) (n:num)
    (b:int64#num) (owned0:(int64#num)list) (stat:(int64#num)list).
     S2N_HCP_OLD_ONLY live h cdata n /\
     ALL (\b. EX (contained b) stat ==> SND b = 0) (live h) /\
     (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
     MEM b (live h) /\ ~(SND b = 0) /\
     (EX (contained b) stat \/
      (EX (contained b) (live h) /\ ALL (nonoverlapping b) owned0)) /\
     MEM (s2n_fp_blk cdata n) owned0
     ==> MEM b (live h1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCP_OLD_ONLY] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `b:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `k:num`
    SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && s2n_hcp_has_c "h1" (concl th) = false &&
    can (find_term (fun t -> t = `h1:H`)) (concl th))) THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REWRITE_TAC[FST] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a:int64,k:num)` o check (fun th ->
    is_forall(concl th) && s2n_hcp_has_c "FST" (concl th) &&
    not(can (find_term (fun t -> t = `h1:H`)) (concl th)))) THEN
  ASM_REWRITE_TAC[FST; PAIR_EQ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `(a:int64) = (cdata:int64)` then SUBST_ALL_TAC th
    else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `(k:num) = (n:num)` then SUBST_ALL_TAC th
    else failwith "no") THEN
  ASM_MESON_TAC[ALL_MEM; S2N_HCP_NOV_SAME; s2n_fp_blk; SND]);;

let S2N_HCP_NOV_EMPTY_L = prove
 (`!(a:int64) (x:int64#num). nonoverlapping (a,0) x`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`(a:int64,0)`; `x:int64#num`] S2N_HCP_NOV_EMPTY) THEN
  REWRITE_TAC[SND] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The regions of a list that the invariant reads: the stored hello may be   *)
(* freed, a region inside it is empty, and the new block is apart from       *)
(* the others.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_FOREIGN_KEPT = prove
 (`!(live:H->(int64#num)list) (h:H) (h1:H) (cdata:int64) (n:num)
    (r1:int64#num) (w:int64#num) (f0:(int64#num)list)
    (stat:(int64#num)list) (l:(int64#num)list).
     S2N_HCP_OLD_ONLY live h cdata n /\
     (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
     (!b. MEM b (live h) /\ ~(FST b = cdata) ==> nonoverlapping b r1) /\
     MEM w (live h1) /\
     ALL (\r. EX (contained r) stat \/
              (EX (contained r) (live h) /\
               ALL (nonoverlapping r) (APPEND f0 [s2n_fp_blk cdata n]))) l
     ==> ALL (\r. EX (contained r) stat \/
                  (EX (contained r) (live h1) /\
                   ALL (nonoverlapping r) (APPEND f0 [r1]))) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN MATCH_MP_TAC MONO_ALL THEN
  X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
    (fun th -> DISJ2_TAC THEN MP_TAC th)) THEN
  REWRITE_TAC[GSYM EX_MEM; ALL_APPEND; ALL; MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `FST (b:int64#num) = cdata` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num` o
      REWRITE_RULE[S2N_HCP_OLD_ONLY] o
      check (fun th -> s2n_hcp_has_c "S2N_HCP_OLD_ONLY" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `s2n_fp_blk cdata n = (b:int64#num)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[s2n_fp_blk]; ALL_TAC] THEN
    SUBGOAL_THEN `SND (r:int64#num) = 0` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HCP_CONT_NOV_EMPTY THEN EXISTS_TAC `b:int64#num` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `nonoverlapping r (s2n_fp_blk cdata n)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `r:int64#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `k:num`
      SUBST_ALL_TAC)) THEN
    UNDISCH_TAC `SND (a:int64,k:num) = 0` THEN REWRITE_TAC[SND] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `w:int64#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int64` (X_CHOOSE_THEN `m:num`
      SUBST_ALL_TAC)) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(c:int64,m:num)` THEN
      ASM_REWRITE_TAC[CONTAINED_TRIVIAL];
      REWRITE_TAC[S2N_HCP_NOV_EMPTY_L]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `b:int64#num` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_HCP_NOV_MONO]);;

(* ------------------------------------------------------------------------- *)
(* The owned blocks and the stuffers at the end of the handler.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_OWNED_SPLIT = prove
 (`!(conn:int64) (s:armstate).
     s2n_owned conn s =
       APPEND (BUTLAST (s2n_owned conn s))
         [s2n_fp_blk (read (memory :> bytes64
            (word_add conn
              (word s2n_connection__client_hello__raw_message__data))) s)
          (val(read (memory :> bytes32
            (word_add conn
              (word s2n_connection__client_hello__raw_message__size))) s))]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; BUTLAST; APPEND; NOT_CONS_NIL;
              COND_CLAUSES]);;

let S2N_HCP_OWNED_BUTLAST_SAME = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate).
     S2N_HCP_AGREE conn s0 s1
     ==> BUTLAST (s2n_owned conn s1) = BUTLAST (s2n_owned conn s0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; BUTLAST; NOT_CONS_NIL;
              COND_CLAUSES] THEN
  s2n_hcp_norm_tac THEN S2N_HCP_KEEP_TAC);;

let S2N_HCP_SHAPE_SAME = prove
 (`!(conn:int64) (s0:armstate) (s1:armstate).
     S2N_HCP_AGREE conn s0 s1
     ==> (s2n_int_shape conn s1 <=> s2n_int_shape conn s0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_int_shape; ALL; LET_DEF; LET_END_DEF] THEN
  s2n_hcp_norm_tac THEN S2N_HCP_KEEP_TAC);;

let S2N_HCP_BLOBS_SAME = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s0:armstate) (s1:armstate).
     S2N_HCP_AGREE conn s0 s1
     ==> (s2n_int_blobs conn live h s1 <=> s2n_int_blobs conn live h s0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_int_blobs; ALL; LET_DEF; LET_END_DEF] THEN
  s2n_hcp_norm_tac THEN S2N_HCP_KEEP_TAC);;

let S2N_HCP_BLOB_STEP = prove
 (`!(data:int64) (alc:num) (size:num) (fl:byte) (live:H->(int64#num)list)
    (h:H) (h1:H) (cdata:int64).
     (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
     (bit 0 fl /\ ~(data = word 0) ==> ~(data = cdata)) /\
     (bit 0 fl
      ==> size <= alc /\ (data = word 0 ==> alc = 0) /\
          (~(data = word 0) ==> MEM (data,alc) (live h)))
     ==> (bit 0 fl
          ==> size <= alc /\ (data = word 0 ==> alc = 0) /\
              (~(data = word 0) ==> MEM (data,alc) (live h1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(data:int64,alc:num)` o check (fun th ->
    is_forall(concl th))) THEN
  ASM_REWRITE_TAC[FST] THEN ASM_MESON_TAC[]);;

let S2N_HCP_BLOBS_LIVE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (cdata:int64)
    (s0:armstate).
     s2n_int_blobs conn live h s0 /\
     S2N_HCP_BLOBS_APART conn cdata s0 /\
     (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1))
     ==> s2n_int_blobs conn live h1 s0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_blobs; S2N_HCP_BLOBS_APART; ALL; LET_DEF;
              LET_END_DEF] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_HCP_BLOB_STEP THEN
         MAP_EVERY EXISTS_TAC [`h:H`; `cdata:int64`] THEN
         REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The certificates of the configuration.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_CERTS_REL_LENGTH = prove
 (`!pkv ka kl schemes (ds:(num#int64)list) (cs:tls_cert list) (s:armstate).
     s2n_certs_rel pkv ka kl schemes ds cs s ==> LENGTH ds = LENGTH cs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
  GEN_TAC THEN REWRITE_TAC[s2n_certs_rel; LENGTH] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_HCP_FP_CERTS_MEM = prove
 (`!(ds:(num#int64)list) (cs:tls_cert list) (s:armstate).
     LENGTH ds = LENGTH cs
     ==> ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size)
                      (s2n_fp_certs ds cs s) /\
                  MEM (read (memory :> bytes64
                       (word_add (SND p)
                         (word s2n_cert_chain_and_key__private_key))) s,48)
                      (s2n_fp_certs ds cs s)) ds`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
  REWRITE_TAC[LENGTH; ALL; s2n_fp_certs; NOT_SUC; SUC_INJ] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[s2n_fp_cert; LET_DEF; LET_END_DEF; MEM_APPEND; MEM;
                PAIR_EQ] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    POP_ASSUM MP_TAC THEN MATCH_MP_TAC MONO_ALL THEN
    GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The new block, the footprint of the configuration.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_NOV_EMPTY_R = prove
 (`!(a:int64) (x:int64#num). nonoverlapping x (a,0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`(a:int64,0)`; `x:int64#num`] S2N_HCP_NOV_EMPTY) THEN
  REWRITE_TAC[SND] THEN MESON_TAC[]);;

let S2N_HCP_FRESH_BLK = prove
 (`!(live:H->(int64#num)list) (h:H) (cdata:int64) (c1:int64) (m:num).
     (!b. MEM b (live h) /\ ~(FST b = cdata) ==> nonoverlapping b (c1,m))
     ==> (!b. MEM b (live h) /\ ~(FST b = cdata)
              ==> nonoverlapping b (s2n_fp_blk c1 m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `c1:int64 = word 0` THENL
   [ASM_REWRITE_TAC[s2n_fp_blk; S2N_HCP_NOV_EMPTY_R];
    ASM_REWRITE_TAC[s2n_fp_blk] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCP_BLK_MEM = prove
 (`!(l:(int64#num)list) (c1:int64) (m:num).
     MEM (c1,m) l ==> SND (s2n_fp_blk c1 m) = 0 \/ MEM (s2n_fp_blk c1 m) l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `c1:int64 = word 0` THEN
  ASM_REWRITE_TAC[s2n_fp_blk; SND]);;

let S2N_HCP_FP_FOREIGN_MEM = prove
 (`!(cfg:tls_cfg) (conn:int64) (ms:(byte list)list) (s:armstate)
    (x:int64#num).
     MEM x (s2n_fp_config conn s) \/ MEM x (s2n_fp_cfg_rel cfg conn s)
     ==> MEM x (s2n_fp_foreign cfg conn ms s)`,
  REWRITE_TAC[s2n_fp_foreign; MEM_APPEND] THEN MESON_TAC[]);;

let S2N_HCP_FP_CFG_REL_CERTS = prove
 (`!(cfg:tls_cfg) (conn:int64) (s:armstate) (x:int64#num).
     MEM x (s2n_fp_certs
       (s2n_default_certs (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s) s)
       (tls_cfg_certs cfg) s)
     ==> MEM x (s2n_fp_cfg_rel cfg conn s)`,
  REWRITE_TAC[s2n_fp_cfg_rel; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S2N_HCP_INT_HEAP: the assumptions are named (the entry heap part h0 to    *)
(* h7), and the facts about the owned blocks are derived once: the list f0   *)
(* of the owned blocks but the stored hello, which are kept (kept), and      *)
(* apart from the new block (knov).                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_hcp_hd th =
  (try fst(dest_const(fst(strip_comb(concl th)))) with _ -> "");;

let s2n_hcp_label name pred =
  FIRST_X_ASSUM(fun th ->
    if pred th then LABEL_TAC name th else failwith "no");;

let s2n_hcp_forall_hd th =
  (try fst(dest_const(fst(strip_comb(rand(snd(dest_forall(concl th)))))))
   with _ -> "");;

let s2n_hcp_has_var name tm =
  can (find_term (fun t -> try fst(dest_var t) = name with _ -> false)) tm;;

let s2n_hcp_eq_lhs tm th = is_eq(concl th) && lhs(concl th) = tm;;

let s2n_hcp_eq_rhs tm th = is_eq(concl th) && rhs(concl th) = tm;;

let S2N_HCP_HEAP_PREFIX =
  s2n_hcp_label "c0" (s2n_hcp_eq_lhs `cdata:int64`) THEN
  s2n_hcp_label "c1" (s2n_hcp_eq_lhs `cdata1:int64`) THEN
  REMOVE_THEN "c0" SUBST_ALL_TAC THEN REMOVE_THEN "c1" SUBST_ALL_TAC THEN
  s2n_hcp_label "oo" (fun th -> s2n_hcp_hd th = "S2N_HCP_OLD_ONLY") THEN
  s2n_hcp_label "ba" (fun th -> s2n_hcp_hd th = "S2N_HCP_BLOBS_APART") THEN
  s2n_hcp_label "fs" (fun th -> s2n_hcp_hd th = "S2N_HCP_FOREIGN_SAME") THEN
  s2n_hcp_label "ag" (fun th -> s2n_hcp_hd th = "S2N_HCP_AGREE") THEN
  s2n_hcp_label "hs" (fun th ->
    s2n_hcp_hd th = "ALL" && s2n_hcp_has_c "SND" (concl th) &&
    s2n_hcp_has_var "live" (concl th)) THEN
  s2n_hcp_label "hnew" (fun th ->
    s2n_hcp_hd th = "ALL" && s2n_hcp_has_c "s2n_fp_suite" (concl th)) THEN
  s2n_hcp_label "hlen" (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "LENGTH"
     with _ -> false)) THEN
  s2n_hcp_label "hmem1" (fun th -> s2n_hcp_hd th = "MEM") THEN
  s2n_hcp_label "hn1" (s2n_hcp_eq_rhs `LENGTH (body:byte list)`) THEN
  s2n_hcp_label "fresh" (fun th ->
    s2n_hcp_forall_hd th = "nonoverlapping") THEN
  s2n_hcp_label "a1" (fun th -> s2n_hcp_forall_hd th = "MEM") THEN
  s2n_hcp_label "hconn" (fun th -> is_neg(concl th)) THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_hcp_hd th = "s2n_int_heap" then
      MAP_EVERY (fun (i,c) -> LABEL_TAC ("h" ^ string_of_int i) c)
        (zip (0--8)
             (CONJUNCTS(REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th)))
    else failwith "no");;

let S2N_HCP_HEAP_DERIVE =
  SUBGOAL_THEN `?f0:(int64#num)list. f0 = BUTLAST (s2n_owned conn s0)`
    MP_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:(int64#num)list` (LABEL_TAC "f0def")) THEN
  USE_THEN "f0def" (fun f0def -> USE_THEN "ag" (fun ag ->
   USE_THEN "hn1" (fun hn1 ->
    let sym = SYM f0def in
    let same = MP (SPECL [`conn:int64`; `s0:armstate`; `s1:armstate`]
                     S2N_HCP_OWNED_BUTLAST_SAME) ag in
    let split0 = REWRITE_RULE[sym] (SPECL [`conn:int64`; `s0:armstate`]
                   S2N_HCP_OWNED_SPLIT) in
    let split1 = REWRITE_RULE[sym; hn1; same]
                   (SPECL [`conn:int64`; `s1:armstate`] S2N_HCP_OWNED_SPLIT) in
    LABEL_TAC "split0" split0 THEN LABEL_TAC "split1" split1))) THEN
  USE_THEN "split0" (fun split0 ->
    USE_THEN "h3" (fun h3 -> USE_THEN "h2" (fun h2 ->
      LABEL_TAC "pw0" (REWRITE_RULE[split0] h3) THEN
      LABEL_TAC "all0" (REWRITE_RULE[split0] h2)))) THEN
  USE_THEN "oo" (fun oo -> USE_THEN "all0" (fun all0 ->
   USE_THEN "pw0" (fun pw0 ->
    LABEL_TAC "kept"
      (MATCH_MP S2N_HCP_OWNED_KEPT (CONJ oo (CONJ all0 pw0)))))) THEN
  USE_THEN "fresh" (fun fresh ->
    LABEL_TAC "fresh1" (MATCH_MP S2N_HCP_FRESH_BLK fresh)) THEN
  USE_THEN "fresh1" (fun fresh1 -> USE_THEN "kept" (fun kept ->
    LABEL_TAC "knov" (MATCH_MP S2N_HCP_KEPT_NOV (CONJ fresh1 kept)))) THEN
  USE_THEN "split0" (fun split0 -> USE_THEN "h7" (fun h7 ->
    LABEL_TAC "h7f" (REWRITE_RULE[split0]
      (BETA_RULE(PURE_ONCE_REWRITE_RULE[GSYM ALL_MEM] h7)))));;

(* the terms of the entry and of the end: the stored hello, the owned list *)

let s2n_hcp_cd0 = `read (memory :> bytes64 (word_add conn (word 2752))) s0`;;
let s2n_hcp_n0 =
  `val (read (memory :> bytes32 (word_add conn (word 2760))) s0)`;;
let s2n_hcp_stat =
  `[word 0,4096; word pc,846976; word (pc + 1016080),205832]:(int64#num)list`;;
let s2n_hcp_owned0 =
  `APPEND f0 [s2n_fp_blk (read (memory :> bytes64
                (word_add conn (word 2752))) s0)
                (val (read (memory :> bytes32
                (word_add conn (word 2760))) s0))]`;;

let S2N_HCP_HEAP_C0 =
  USE_THEN "ag" (fun ag ->
    REWRITE_TAC[MP (SPECL [`conn:int64`; `s0:armstate`; `s1:armstate`]
                       S2N_HCP_SHAPE_SAME) ag]) THEN
  USE_THEN "h0" ACCEPT_TAC;;

let S2N_HCP_HEAP_C1 =
  USE_THEN "ag" (fun ag ->
    REWRITE_TAC[MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h1:H`;
                           `s0:armstate`; `s1:armstate`]
                       S2N_HCP_BLOBS_SAME) ag]) THEN
  MATCH_MP_TAC S2N_HCP_BLOBS_LIVE THEN
  MAP_EVERY EXISTS_TAC [`h:H`; s2n_hcp_cd0] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "h1" ACCEPT_TAC; USE_THEN "ba" ACCEPT_TAC;
    USE_THEN "a1" ACCEPT_TAC];;

let S2N_HCP_HEAP_C2 =
  USE_THEN "split1" (fun split1 -> REWRITE_TAC[split1]) THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN CONJ_TAC THENL
   [USE_THEN "kept" MP_TAC THEN MATCH_MP_TAC MONO_ALL THEN
    X_GEN_TAC `x:int64#num` THEN BETA_TAC THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[]; USE_THEN "a1" (fun a1 -> ASM_MESON_TAC[a1])];
    USE_THEN "hmem1" (fun hm -> ACCEPT_TAC(MATCH_MP S2N_HCP_BLK_MEM hm))];;

let S2N_HCP_HEAP_C3 =
  USE_THEN "split1" (fun split1 -> REWRITE_TAC[split1]) THEN
  MATCH_MP_TAC S2N_HCP_PW_SWAP THEN
  EXISTS_TAC `s2n_fp_blk (read (memory :> bytes64
                (word_add conn (word 2752))) s0)
                (val (read (memory :> bytes32
                (word_add conn (word 2760))) s0))` THEN
  CONJ_TAC THENL [USE_THEN "pw0" ACCEPT_TAC; USE_THEN "knov" ACCEPT_TAC];;

(* a block b of the entry, live and among the foreign regions, is live at   *)
(* the end                                                                   *)

let s2n_hcp_live_tac (b:term) =
  MATCH_MP_TAC S2N_HCP_FOREIGN_LIVE THEN
  MAP_EVERY EXISTS_TAC
   [`h:H`; s2n_hcp_cd0; s2n_hcp_n0; s2n_hcp_owned0; s2n_hcp_stat] THEN
  CONJ_TAC THENL [USE_THEN "oo" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "hs" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "a1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[SND; ARITH]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "h7f" (fun h7f -> MATCH_MP_TAC(SPEC b h7f)) THEN
    MATCH_MP_TAC S2N_HCP_FP_FOREIGN_MEM THEN DISJ2_TAC THEN
    MATCH_MP_TAC S2N_HCP_FP_CFG_REL_CERTS THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MEM_APPEND; MEM]];;

let S2N_HCP_HEAP_C4 =
  USE_THEN "ag" (fun ag ->
    REWRITE_TAC[s2n_hcp_agree_eq ag
      `read (memory :> bytes64 (word_add conn (word 8))) s1`]) THEN
  MATCH_MP_TAC S2N_HCP_FOREIGN_LIVE THEN
  MAP_EVERY EXISTS_TAC
   [`h:H`; s2n_hcp_cd0; s2n_hcp_n0; s2n_hcp_owned0; s2n_hcp_stat] THEN
  CONJ_TAC THENL [USE_THEN "oo" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "hs" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "a1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "h4" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[SND; ARITH]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "h7f" (fun h7f ->
      MATCH_MP_TAC(SPEC `(read (memory :> bytes64
                       (word_add conn (word 8))) s0,552)` h7f)) THEN
    MATCH_MP_TAC S2N_HCP_FP_FOREIGN_MEM THEN DISJ1_TAC THEN
    REWRITE_TAC[s2n_fp_config; MEM];
    REWRITE_TAC[MEM_APPEND; MEM]];;

let s2n_hcp_ds0 =
  `s2n_default_certs (read (memory :> bytes64 (word_add conn (word 8))) s0)
                     s0`;;

let S2N_HCP_HEAP_C5 =
  USE_THEN "fs" (fun fs ->
    let cs = CONJUNCTS (REWRITE_RULE[S2N_HCP_FOREIGN_SAME] fs) in
    LABEL_TAC "fs6" (el 5 cs) THEN LABEL_TAC "fs7" (el 6 cs)) THEN
  USE_THEN "fs6" (fun fs6 -> REWRITE_TAC[fs6]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
  USE_THEN "fs7" (fun fs7 ->
    FIRST_ASSUM(fun hp ->
      MP_TAC(MP (SPEC `p:num#int64` (REWRITE_RULE[GSYM ALL_MEM] fs7))
                hp))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "h5" (fun h5 ->
    FIRST_ASSUM(fun hp ->
      MP_TAC(MP (SPEC `p:num#int64` (REWRITE_RULE[GSYM ALL_MEM] h5))
                hp))) THEN
  STRIP_TAC THEN
  USE_THEN "hlen" (fun hlen ->
    FIRST_ASSUM(fun hp ->
      MP_TAC(MP (SPEC `p:num#int64`
        (REWRITE_RULE[GSYM ALL_MEM]
          (MP (SPECL [s2n_hcp_ds0; `tls_cfg_certs cfg`; `s0:armstate`]
                 S2N_HCP_FP_CERTS_MEM) hlen))) hp))) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [s2n_hcp_live_tac `(SND (p:num#int64),s2n_cert_chain_and_key_size)`;
    s2n_hcp_live_tac
      `(read (memory :> bytes64
          (word_add (SND (p:num#int64))
            (word s2n_cert_chain_and_key__private_key))) s0,48)`];;

let S2N_HCP_HEAP_C6 =
  USE_THEN "fs" (fun fs ->
    let fs5 = el 4 (CONJUNCTS (REWRITE_RULE[S2N_HCP_FOREIGN_SAME] fs)) in
    let fs5' = REWRITE_RULE[S2N_HCP_CFG_AP; LET_DEF; LET_END_DEF] fs5 in
    USE_THEN "ag" (fun ag ->
      REWRITE_TAC[fs5'] THEN
      REWRITE_TAC[s2n_hcp_agree_eq ag
        `read (memory :> bytes64 (word_add conn (word 8))) s1`])) THEN
  USE_THEN "h6" ACCEPT_TAC;;

let S2N_HCP_HEAP_C7 =
  USE_THEN "fs" (fun fs ->
  USE_THEN "split1" (fun split1 ->
  USE_THEN "split0" (fun split0 ->
  USE_THEN "h7" (fun h7 ->
  USE_THEN "oo" (fun oo -> USE_THEN "a1" (fun a1 ->
  USE_THEN "fresh1" (fun fresh1 -> USE_THEN "hmem1" (fun hmem1 ->
  USE_THEN "hnew" (fun hnew ->
    let cs = CONJUNCTS (REWRITE_RULE[S2N_HCP_FOREIGN_SAME] fs) in
    let h7' = REWRITE_RULE[split0]
                (REWRITE_RULE[s2n_fp_foreign; ALL_APPEND] h7) in
    let ps = CONJUNCTS h7' in
    let qs = CONJUNCTS (REWRITE_RULE[ALL_APPEND] hnew) in
    let kept p = MATCH_MP S2N_HCP_FOREIGN_KEPT
      (CONJ oo (CONJ a1 (CONJ fresh1 (CONJ hmem1 p)))) in
    let stat_tac q =
      MP_TAC q THEN MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN BETA_TAC THEN
      DISCH_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] in
    REWRITE_TAC[s2n_fp_foreign; ALL_APPEND; el 0 cs; el 1 cs; el 2 cs;
                el 3 cs] THEN
    REWRITE_TAC[split1] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(kept (el 0 ps)); ACCEPT_TAC(kept (el 1 ps));
      ACCEPT_TAC(kept (el 2 ps)); ACCEPT_TAC(kept (el 3 ps));
      stat_tac (el 0 qs); stat_tac (el 1 qs); stat_tac (el 2 qs)])))))))));;

(* ------------------------------------------------------------------------- *)
(* The last conjunct of s2n_int_heap: the owned blocks are apart from the    *)
(* configuration block. The block of the stored hello is the new one; the    *)
(* configuration block is a live block that is not the old hello (the old    *)
(* hello is apart from it).                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_CFG_NE_CDATA = prove
 (`!(live:H->(int64#num)list) (h:H) (config:int64) (cdata:int64) (n0:num).
     MEM (config,552) (live h) /\ S2N_HCP_OLD_ONLY live h cdata n0 /\
     (SND (s2n_fp_blk cdata n0) = 0 \/
      nonoverlapping (s2n_fp_blk cdata n0) (config,552))
     ==> ~(config = cdata)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCP_OLD_ONLY] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th)
    then MP_TAC(REWRITE_RULE[FST] (SPEC `(config:int64,552)` th))
    else failwith "no") THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) then MP_TAC th else failwith "no") THEN
  ASM_REWRITE_TAC[s2n_fp_blk; SND] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC
    (MP_TAC o MATCH_MP S2N_HCP_NOV_SAME)) THEN ARITH_TAC);;

let S2N_HCP_NOV_SYM_PAIR = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_HCP_BLK_CFG_APART = prove
 (`!(live:H->(int64#num)list) (h:H) (config:int64) (cdata:int64)
    (cdata1:int64) (n0:num) (m1:num).
     MEM (config,552) (live h) /\ S2N_HCP_OLD_ONLY live h cdata n0 /\
     (SND (s2n_fp_blk cdata n0) = 0 \/
      nonoverlapping (s2n_fp_blk cdata n0) (config,552)) /\
     (!b. MEM b (live h) /\ ~(FST b = cdata) ==> nonoverlapping b (cdata1,m1))
     ==> SND (s2n_fp_blk cdata1 m1) = 0 \/
         nonoverlapping (s2n_fp_blk cdata1 m1) (config,552)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let [hmem; hoo; hent; hfresh] = CONJUNCTS th in
    let ne = MP (SPECL [`live:H->(int64#num)list`; `h:H`; `config:int64`;
                        `cdata:int64`; `n0:num`] S2N_HCP_CFG_NE_CDATA)
                (CONJ hmem (CONJ hoo hent)) in
    let fr = MATCH_MP S2N_HCP_FRESH_BLK hfresh in
    let nov = MP (REWRITE_RULE[FST] (SPEC `(config:int64,552)` fr))
                 (CONJ hmem ne) in
    ASM_CASES_TAC `cdata1:int64 = word 0` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[s2n_fp_blk; SND];
      DISJ2_TAC THEN ACCEPT_TAC(PURE_ONCE_REWRITE_RULE[S2N_HCP_NOV_SYM_PAIR]
                                  nov)]));;

let S2N_HCP_HEAP_C8 =
  USE_THEN "ag" (fun ag ->
    REWRITE_TAC[s2n_hcp_agree_eq ag
      `read (memory :> bytes64 (word_add conn (word 8))) s1`]) THEN
  USE_THEN "split1" (fun split1 -> REWRITE_TAC[split1]) THEN
  USE_THEN "split0" (fun split0 -> USE_THEN "h8" (fun h8 ->
  USE_THEN "h4" (fun h4 -> USE_THEN "oo" (fun oo ->
  USE_THEN "fresh" (fun fresh ->
    let [hf0; hl0] = CONJUNCTS (REWRITE_RULE[split0; ALL_APPEND; ALL] h8) in
    let inst = SPECL [`live:H->(int64#num)list`; `h:H`;
        `read (memory :> bytes64 (word_add conn (word 8))) s0`; s2n_hcp_cd0;
        `read (memory :> bytes64 (word_add conn (word 2752))) s1`; s2n_hcp_n0;
        `LENGTH (body:byte list)`] S2N_HCP_BLK_CFG_APART in
    let apart = MP inst (end_itlist CONJ [h4; oo; hl0; fresh]) in
    REWRITE_TAC[ALL_APPEND; ALL] THEN
    CONJ_TAC THENL [ACCEPT_TAC hf0; ACCEPT_TAC apart])))));;

let S2N_HCP_INT_HEAP = prove
 (S2N_HCP_INT_HEAP_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_HCP_HEAP_PREFIX THEN
  S2N_HCP_HEAP_DERIVE THEN
  REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THENL
   [S2N_HCP_HEAP_C0; S2N_HCP_HEAP_C1; S2N_HCP_HEAP_C2; S2N_HCP_HEAP_C3;
    S2N_HCP_HEAP_C4; S2N_HCP_HEAP_C5; S2N_HCP_HEAP_C6; S2N_HCP_HEAP_C7;
    S2N_HCP_HEAP_C8]);;

(* ------------------------------------------------------------------------- *)
(* PART 0. S2N_HCP_SHAPE, abstract (no state of the machine code): the       *)
(* shape of the trace at a ClientHello. The machine of RFC 8446, A.2 is      *)
(* in S_START after the events of the trace, so they are a sequence of       *)
(* pairs (RecvClientHello, SendHelloRetryRequest) (apart from the            *)
(* client's change_cipher_spec records); the first records of a row of       *)
(* the table of a full handshake with the middlebox compatibility mode       *)
(* (12 of the 31 handshake types, a finite check) have at most one           *)
(* pair. The messages of such a trace are none, or a ClientHello and a       *)
(* HelloRetryRequest.                                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The events of the traces and the runs of the machine.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_EVENTS_APPEND = prove
 (`!a b. tls_server_handshake_events (APPEND a b) =
         APPEND (tls_server_handshake_events a)
                (tls_server_handshake_events b)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[tls_server_handshake_events; APPEND; MAP; ITLIST] THEN
  ASM_REWRITE_TAC[GSYM tls_server_handshake_events; APPEND_ASSOC]);;

let S2N_HCP_RUN_APPEND = prove
 (`!l1 l2 s s''. tls_server_run s (APPEND l1 l2) s'' <=>
                 ?s'. tls_server_run s l1 s' /\ tls_server_run s' l2 s''`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; TLS_SERVER_RUN_CLAUSES] THENL
   [MESON_TAC[]; ASM_MESON_TAC[]]);;

(* the event of a receive of a hello message *)

let S2N_HCP_EV_CH = prove
 (`tls_ev_event (EvMsg T (tls_handshake (word 1:byte,[]))) =
   SOME(HandshakeEvent RecvClientHello)`,
  REWRITE_TAC[tls_ev_event; tls_server_event_of] THEN
  SUBGOAL_THEN `tls_decode tls_get_handshake
                  (tls_handshake (word 1:byte,[])) = SOME(word 1:byte,[])`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
    REWRITE_TAC[tls_handshake_wf; tls_bounded; LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[tls_server_handshake_event; tls_msg_client_hello;
                tls_opt_map]]);;

let S2N_HCP_MAP_SOME_INJ = prove
 (`!(a:A list) b. MAP SOME a = MAP SOME b ==> a = b`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `b:A list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; option_INJ] THEN
  ASM_MESON_TAC[]);;

let S2N_HCP_STEP_RECVCH = prove
 (`!s s'. tls_server_step s RecvClientHello s' ==> s = S_START`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_EVENT_DISTINCT;
              TLS_SERVER_EVENT_INJECTIVE] THEN
  MESON_TAC[]);;

let S2N_HCP_EVENTS_SINGLE = prove
 (`!e. tls_server_handshake_events [HandshakeEvent e] = [e]`,
  REWRITE_TAC[tls_server_handshake_events; MAP; tls_server_record_handshake;
              ITLIST; APPEND_NIL]);;

let S2N_HCP_ORDER_NEXT = prove
 (`!tr st. tls_srv_order tr st /\
           tls_srv_next_event tr (HandshakeEvent RecvClientHello)
           ==> ?rs. MAP tls_ev_event tr = MAP SOME rs /\
                    tls_server_run S_START (tls_server_handshake_events rs)
                                   S_START`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `EvMsg T (tls_handshake (word 1:byte,[]))` o
              REWRITE_RULE[tls_srv_next_event]) THEN
  REWRITE_TAC[S2N_HCP_EV_CH] THEN
  DISCH_THEN(X_CHOOSE_THEN `st':tls_server_state` MP_TAC) THEN
  REWRITE_TAC[tls_srv_order] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs':tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `tls_srv_order tr st` THEN REWRITE_TAC[tls_srv_order] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rs:tls_server_record_event list` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rs' = APPEND rs [HandshakeEvent RecvClientHello]`
    SUBST_ALL_TAC THENL
   [MATCH_MP_TAC S2N_HCP_MAP_SOME_INJ THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAP_APPEND; MAP; S2N_HCP_EV_CH]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `MAP tls_ev_event (tr:tls_ev list) =
                   MAP SOME (rs:tls_server_record_event list)`]) THEN
    REWRITE_TAC[MAP_APPEND; MAP] THEN
    FIRST_X_ASSUM(fun th ->
      if (try rand(concl th) =
              `MAP SOME (rs':tls_server_record_event list)`
          with _ -> false)
      then ACCEPT_TAC(SYM th) else failwith "no");
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(rator(rator(rator(concl th))))) = "tls_server_run"
        with _ -> false) &&
       (try rand(concl th) = `st':tls_server_state` with _ -> false)
    then MP_TAC th else failwith "no") THEN
  REWRITE_TAC[S2N_HCP_EVENTS_APPEND; S2N_HCP_RUN_APPEND;
              S2N_HCP_EVENTS_SINGLE; TLS_SERVER_RUN_CLAUSES] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[S2N_HCP_STEP_RECVCH; TLS_SERVER_RUN_DETERMINISTIC]);;

(* ------------------------------------------------------------------------- *)
(* The events of the records without the client's change_cipher_spec         *)
(* records.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_EVENTS_CONS = prove
 (`!r rs. tls_server_handshake_events (CONS r rs) =
          APPEND (tls_server_record_handshake r)
                 (tls_server_handshake_events rs)`,
  REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST]);;

let S2N_HCP_EVENTS_FILTER = prove
 (`!rs. tls_server_handshake_events
          (FILTER (\r. ~(r = RecvChangeCipherSpec)) rs) =
        tls_server_handshake_events rs`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_server_record_event`
    (cases "tls_server_record_event")) THEN
  REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
  REWRITE_TAC[S2N_HCP_EVENTS_CONS; tls_server_record_handshake; APPEND] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCP_NO_RCCS_SOME = prove
 (`!rs. tls_no_rccs (MAP SOME rs) =
        MAP SOME (FILTER (\r. ~(r = RecvChangeCipherSpec)) rs)`,
  REWRITE_TAC[tls_no_rccs] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; FILTER; option_INJ] THEN
  ASM_CASES_TAC `h = RecvChangeCipherSpec` THEN
  ASM_REWRITE_TAC[MAP]);;

let S2N_HCP_RUN_FROM_REL = prove
 (`!tr rs L0.
     MAP tls_ev_event tr = MAP SOME rs /\
     tls_server_run S_START (tls_server_handshake_events rs) S_START /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME L0)
     ==> tls_server_run S_START (tls_server_handshake_events L0) S_START`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FILTER (\r. ~(r = RecvChangeCipherSpec)) rs =
                FILTER (\r. ~(r = RecvChangeCipherSpec)) L0`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCP_MAP_SOME_INJ THEN
    REWRITE_TAC[GSYM S2N_HCP_NO_RCCS_SOME] THEN
    UNDISCH_TAC `tls_no_rccs (MAP tls_ev_event tr) =
                 tls_no_rccs (MAP SOME L0)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_server_handshake_events L0 =
                tls_server_handshake_events rs`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(SPEC `rs:tls_server_record_event list` S2N_HCP_EVENTS_FILTER) THEN
  MP_TAC(SPEC `L0:tls_server_record_event list` S2N_HCP_EVENTS_FILTER) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The runs of the machine from S_START to S_START.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_STEP_NOT_START = prove
 (`!s e s'. tls_server_step s e s' /\ ~(s = S_START) /\ ~(s = S_RECVD_CH)
            ==> ~(s' = S_START) /\ ~(s' = S_RECVD_CH)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_STATE_DISTINCT;
              tls_server_finished; tls_server_flight2] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_MESON_TAC[TLS_SERVER_STATE_DISTINCT]);;

let S2N_HCP_RUN_NOBACK = prove
 (`!es s. ~(s = S_START) /\ ~(s = S_RECVD_CH)
          ==> ~tls_server_run s es S_START`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THENL
   [MESON_TAC[];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[S2N_HCP_STEP_NOT_START]]);;

let S2N_HCP_RUN_START_CONS = prove
 (`!e es. tls_server_run S_START (CONS e es) S_START <=>
          e = RecvClientHello /\ tls_server_run S_RECVD_CH es S_START`,
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM] THEN
  MESON_TAC[]);;

let S2N_HCP_RUN_RECVD_CONS = prove
 (`!es. tls_server_run S_RECVD_CH es S_START <=>
        ?es'. es = CONS SendHelloRetryRequest es' /\
              tls_server_run S_START es' S_START`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `es:tls_server_event list` list_CASES) THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM; NOT_CONS_NIL;
              CONS_11; TLS_SERVER_STATE_DISTINCT] THEN
  EQ_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[S2N_HCP_RUN_NOBACK; TLS_SERVER_STATE_DISTINCT]);;

let S2N_HCP_RUN_CYCLE = prove
 (`!hs. tls_server_run S_START hs S_START <=>
        hs = [] \/
        ?hs'. hs = CONS RecvClientHello (CONS SendHelloRetryRequest hs') /\
              tls_server_run S_START hs' S_START`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `hs:tls_server_event list` list_CASES) THEN
  REWRITE_TAC[S2N_HCP_RUN_START_CONS; S2N_HCP_RUN_RECVD_CONS;
              TLS_SERVER_RUN_CLAUSES; NOT_CONS_NIL; CONS_11] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite check over the rows of the 12 handshake types: the             *)
(* shape of the events of the first records of a row whose run ends in       *)
(* S_START; then the shape of a trace.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_EVENTS_NIL = prove
 (`tls_server_handshake_events [] = []`,
  REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST]);;

let s2n_hcp_shape_goal t0 =
  let n0 = s2n_hcp_len_of t0 in
  parse_term (Printf.sprintf
   "!(E:(tls_server_record_event option)list) mn.
      mn < %d
      ==> (tls_opt_all
       (\\L0. E = tls_no_rccs (MAP SOME L0) /\\
             tls_server_run S_START (tls_server_handshake_events L0) S_START)
       (tls13_rfc_records_of_gcc13_O2 %d 0
         (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 %d)))
      ==> E = [] \\/
          E = [SOME(HandshakeEvent RecvClientHello);
               SOME(HandshakeEvent SendHelloRetryRequest)] \\/
          E = [SOME(HandshakeEvent RecvClientHello);
               SOME(HandshakeEvent SendHelloRetryRequest);
               SOME SendChangeCipherSpec])" n0 t0 t0);;

let s2n_hcp_eval_rules =
  [tls_opt_all; tls_no_rccs; MAP; FILTER; CONS_11; NOT_CONS_NIL;
   S2N_HCP_TREC_DIST; S2N_HCP_TREC_INJ; option_DISTINCT; option_INJ; ARITH;
   LENGTH; S2N_HCP_EVENTS_NIL; S2N_HCP_EVENTS_CONS;
   tls_server_record_handshake; APPEND;
   TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STATE_DISTINCT;
   TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE; UNWIND_THM1;
   UNWIND_THM2; BETA_THM; FORALL_SIMP; EXISTS_SIMP; AND_CLAUSES; OR_CLAUSES;
   NOT_CLAUSES; IMP_CLAUSES];;

let s2n_hcp_shape_tac t0 =
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC (s2n_hcp_tab_of t0 @
               filter (fun th -> th <> TLS_SERVER_RUN_CLAUSES)
                      s2n_hcp_eval_rules) THEN
  REPEAT(CHANGED_TAC(ONCE_REWRITE_TAC[S2N_HCP_RUN_CYCLE]) THEN
         REWRITE_TAC(filter (fun th -> th <> TLS_SERVER_RUN_CLAUSES)
                            s2n_hcp_eval_rules)) THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STATE_DISTINCT] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[];;

let S2N_HCP_OPT_ALL_MONO = prove
 (`!(X:A option) (P:A->bool) (Q:A->bool).
     tls_opt_all P X /\ (!x. P x ==> Q x) ==> tls_opt_all Q X`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_opt_all] THEN MESON_TAC[]);;

let S2N_HCP_SHAPE_COMBINE = prove
 (`!X (tr:tls_ev list) (rs:tls_server_record_event list).
     MAP tls_ev_event tr = MAP SOME rs /\
     tls_server_run S_START (tls_server_handshake_events rs) S_START /\
     tls_opt_all
       (\L0. tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME L0)) X
     ==> tls_opt_all
           (\L0. tls_no_rccs (MAP tls_ev_event tr) =
                 tls_no_rccs (MAP SOME L0) /\
                 tls_server_run S_START (tls_server_handshake_events L0)
                                S_START) X`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCP_OPT_ALL_MONO THEN
  EXISTS_TAC `\L0:tls_server_record_event list.
                tls_no_rccs (MAP tls_ev_event (tr:tls_ev list)) =
                tls_no_rccs (MAP SOME L0)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCP_RUN_FROM_REL THEN
  EXISTS_TAC `tr:tls_ev list` THEN
  EXISTS_TAC `rs:tls_server_record_event list` THEN
  ASM_REWRITE_TAC[]);;

let s2n_hcp_shape_thms =
  map (fun t0 -> (t0, prove(s2n_hcp_shape_goal t0, s2n_hcp_shape_tac t0)))
      [35; 39; 47; 51; 55; 63; 163; 167; 175; 179; 183; 191];;

let S2N_HCP_SHAPE_TR = prove
 (`!t0 mn (tr:tls_ev list) st.
    ~(tls13_handshake_gcc13_O2 t0 = []) /\ ODD(t0 DIV FULL_HANDSHAKE) /\
    ODD(t0 DIV MIDDLEBOX_COMPAT) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t0) /\
    s2n_rel_progress 2 t0 mn tr /\ tls_srv_order tr st /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello)
    ==> S2N_HCP_TR_SHAPE tr`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let h1 = CONJUNCT1 th in
    let r1 = CONJUNCT2 th in
    let h2 = CONJUNCT1 r1 in
    let r2 = CONJUNCT2 r1 in
    let h3 = CONJUNCT1 r2 in
    let r3 = CONJUNCT2 r2 in
    let h4 = CONJUNCT1 r3 in
    let r4 = CONJUNCT2 r3 in
    let h5 = CONJUNCT1 r4 in
    let r5 = CONJUNCT2 r4 in
    let h6 = CONJUNCT1 r5 in
    let h7 = CONJUNCT2 r5 in
    MP_TAC(MATCH_MP S2N_HCP_T0_CASES (CONJ h1 (CONJ h2 h3))) THEN
    ASSUME_TAC(MATCH_MP S2N_HCP_ORDER_NEXT (CONJ h6 h7)) THEN
    ASSUME_TAC(REWRITE_RULE[s2n_rel_progress; COND_CLAUSES] h5) THEN
    ASSUME_TAC h4) THEN
  FIRST_X_ASSUM(fun th ->
    if is_exists(concl th) then
      X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC th
    else failwith "no") THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  ASSUM_LIST(fun asl ->
    let e_map = find (fun th ->
      is_eq(concl th) &&
      (try lhs(concl th) = `MAP tls_ev_event (tr:tls_ev list)`
       with _ -> false)) asl in
    let e_run = find (fun th ->
      try fst(dest_const(rator(rator(rator(concl th))))) = "tls_server_run"
      with _ -> false) asl in
    let hrel = find (fun th ->
      try fst(dest_const(rator(rator(concl th)))) = "tls_opt_all"
      with _ -> false) asl in
    let h4 = find (fun th ->
      try fst(dest_const(rator(rator(concl th)))) = "<" with _ -> false) asl in
    let comb = MATCH_MP S2N_HCP_SHAPE_COMBINE
                 (CONJ e_map (CONJ e_run hrel)) in
    FIRST(map (fun (t0,th) ->
      MP_TAC(SPECL [`tls_no_rccs (MAP tls_ev_event (tr:tls_ev list))`;
                    `mn:num`] th) THEN
      ANTS_TAC THENL
       [ACCEPT_TAC(REWRITE_RULE[s2n_hcp_len_th t0] h4); ALL_TAC] THEN
      DISCH_THEN(fun th2 -> MP_TAC(MP th2 comb)) THEN
      REWRITE_TAC[S2N_HCP_TR_SHAPE]) s2n_hcp_shape_thms)));;

(* ------------------------------------------------------------------------- *)
(* The messages of a trace of that shape: the events of the records          *)
(* without the client's change_cipher_spec records give the filtered         *)
(* trace with the same messages, and the events RecvClientHello,             *)
(* SendHelloRetryRequest and SendChangeCipherSpec are those of a             *)
(* ClientHello, a HelloRetryRequest and the server's record.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_EV_RCCS = prove
 (`!x. tls_ev_event x = SOME RecvChangeCipherSpec <=> x = EvCcs T`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[tls_ev_event; distinctness "tls_ev"] THEN
    STRUCT_CASES_TAC(ISPEC `tls_server_event_of a0 a1` (cases "option")) THEN
    REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT];
    STRUCT_CASES_TAC(ISPEC `a:bool` (cases "bool")) THEN
    REWRITE_TAC[tls_ev_event; injectivity "tls_ev"; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

let S2N_HCP_NO_RCCS_FILTER = prove
 (`!tr. tls_no_rccs (MAP tls_ev_event tr) =
        MAP tls_ev_event (FILTER (\x. ~(x = EvCcs T)) tr)`,
  REWRITE_TAC[tls_no_rccs] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; FILTER; S2N_HCP_EV_RCCS] THEN
  ASM_CASES_TAC `h = EvCcs T` THEN ASM_REWRITE_TAC[MAP]);;

let S2N_HCP_MSGS_FILTER = prove
 (`!tr. tls_ev_msgs (FILTER (\x. ~(x = EvCcs T)) tr) = tls_ev_msgs tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; tls_ev_msgs] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[injectivity "tls_ev"; distinctness "tls_ev"; tls_ev_msgs] THEN
  ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `a:bool` (cases "bool")) THEN
  REWRITE_TAC[tls_ev_msgs] THEN ASM_REWRITE_TAC[]);;

let S2N_HCP_CERT_EV_SHAPE = prove
 (`!x e. tls_server_certificate_event x = SOME e
         ==> ?c. e = RecvCertificate c`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:(byte list#(byte list#tls_exts)list)option`
                         (cases "option")) THEN
  REWRITE_TAC[tls_server_certificate_event; option_DISTINCT] THEN
  MP_TAC(ISPEC `a:byte list#(byte list#tls_exts)list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:byte list`
    (X_CHOOSE_THEN `cs:(byte list#tls_exts)list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[tls_server_certificate_event; option_INJ] THEN
  X_GEN_TAC `e:tls_server_event` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `cs = ([]:(byte list#tls_exts)list)` THEN REFL_TAC);;

let S2N_HCP_EE_EV_SHAPE = prove
 (`!x e. tls_server_ee_event x = SOME e
         ==> ?b. e = SendEncryptedExtensions b`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[tls_server_ee_event; option_DISTINCT; option_INJ] THEN
  X_GEN_TAC `e:tls_server_event` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `MEM tls_ext_early_data (MAP FST (a:tls_exts))` THEN REFL_TAC);;

let S2N_HCP_HELLO_EV_SHAPE = prove
 (`!x e. tls_server_hello_event x = SOME e
         ==> ?sh. x = SOME sh /\
                  (e = SendHelloRetryRequest
                   ==> tls_server_hello_random sh =
                       tls_hello_retry_request_random) /\
                  (e = SendHelloRetryRequest \/ e = SendServerHello)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_server_hello option` (cases "option")) THEN
  REWRITE_TAC[tls_server_hello_event; option_DISTINCT] THEN
  STRUCT_CASES_TAC(SPEC `a:tls_server_hello` (cases "tls_server_hello")) THEN
  REWRITE_TAC[tls_server_hello_event; option_INJ; tls_server_hello_random] THEN
  X_GEN_TAC `e:tls_server_event` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[UNWIND_THM1; tls_server_hello_random] THEN
  ASM_CASES_TAC `a1 = tls_hello_retry_request_random` THEN
  ASM_REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HCP_CERT_EV_NOT = prove
 (`!x. ~(tls_server_certificate_event x = SOME RecvClientHello) /\
       ~(tls_server_certificate_event x = SOME SendHelloRetryRequest)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:(byte list#(byte list#tls_exts)list)option`
                         (cases "option")) THEN
  REWRITE_TAC[tls_server_certificate_event; option_DISTINCT] THEN
  MP_TAC(ISPEC `a:byte list#(byte list#tls_exts)list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:byte list`
    (X_CHOOSE_THEN `cs:(byte list#tls_exts)list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[tls_server_certificate_event; option_INJ;
              TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HCP_EE_EV_NOT = prove
 (`!x. ~(tls_server_ee_event x = SOME RecvClientHello) /\
       ~(tls_server_ee_event x = SOME SendHelloRetryRequest)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[tls_server_ee_event; option_DISTINCT; option_INJ;
              TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HCP_HELLO_EV_NOT_CH = prove
 (`!x. ~(tls_server_hello_event x = SOME RecvClientHello)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_server_hello option` (cases "option")) THEN
  REWRITE_TAC[tls_server_hello_event; option_DISTINCT] THEN
  STRUCT_CASES_TAC(SPEC `a:tls_server_hello` (cases "tls_server_hello")) THEN
  REWRITE_TAC[tls_server_hello_event; option_INJ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HCP_HS_EVENT_CH = prove
 (`!r xo. tls_server_handshake_event r xo = SOME RecvClientHello
          ==> ?body. xo = SOME(tls_msg_client_hello,body)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_server_handshake_event;
              option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`t:byte`; `body:byte list`] THEN
  BOOL_CASES_TAC `r:bool` THEN REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ; EXISTS_REFL;
                  TLS_SERVER_EVENT_DISTINCT; S2N_HCP_CERT_EV_NOT;
                  S2N_HCP_EE_EV_NOT; S2N_HCP_HELLO_EV_NOT_CH] THEN
  EXISTS_TAC `body:byte list` THEN REFL_TAC);;

let S2N_HCP_HS_EVENT_HRR = prove
 (`!r xo. tls_server_handshake_event r xo = SOME SendHelloRetryRequest
          ==> ?body sh. xo = SOME(tls_msg_server_hello,body) /\
                        tls_decode tls_get_server_hello body = SOME sh /\
                        tls_server_hello_random sh =
                        tls_hello_retry_request_random`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_server_handshake_event;
              option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`t:byte`; `body:byte list`] THEN
  BOOL_CASES_TAC `r:bool` THEN REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ;
                  TLS_SERVER_EVENT_DISTINCT; S2N_HCP_CERT_EV_NOT;
                  S2N_HCP_EE_EV_NOT] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_HELLO_EV_SHAPE) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THEN
  REWRITE_TAC[TLS_DECODE_SERVER_HELLO] THEN
  MESON_TAC[]);;

let S2N_HCP_HS_DEC = MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE;;

let S2N_HCP_MSG_CH = prove
 (`!r m. tls_server_event_of r m = SOME RecvClientHello
         ==> ~(m = []) /\ HD m = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_HS_EVENT_CH) THEN
  DISCH_THEN(X_CHOOSE_THEN `body:byte list` MP_TAC) THEN
  REWRITE_TAC[S2N_HCP_HS_DEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC) THEN
  REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD]);;

let S2N_HCP_MSG_HRR = prove
 (`!r m. tls_server_event_of r m = SOME SendHelloRetryRequest
         ==> tls_hello_retry_request m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_server_event_of; TLS_HELLO_RETRY_REQUEST_DECODE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_HS_EVENT_HRR) THEN
  REWRITE_TAC[]);;

let S2N_HCP_HRR_NE = prove
 (`!m. tls_hello_retry_request m ==> ~(m = [])`,
  GEN_TAC THEN REWRITE_TAC[TLS_HELLO_RETRY_REQUEST_DECODE] THEN
  DISCH_THEN(X_CHOOSE_THEN `body:byte list`
    (X_CHOOSE_THEN `sh:tls_server_hello` (MP_TAC o CONJUNCT1))) THEN
  REWRITE_TAC[S2N_HCP_HS_DEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC) THEN
  REWRITE_TAC[tls_handshake; NOT_CONS_NIL]);;

let S2N_HCP_OPT_MAP_HS = prove
 (`!y a. tls_opt_map HandshakeEvent y = SOME (HandshakeEvent a)
         ==> y = SOME a`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_opt_map; option_DISTINCT; option_INJ;
              TLS_SERVER_RECORD_EVENT_INJECTIVE]);;

let S2N_HCP_ELEM_CH = prove
 (`!x. tls_ev_event x = SOME(HandshakeEvent RecvClientHello)
       ==> ?r m. x = EvMsg r m /\ ~(m = []) /\ HD m = tls_msg_client_hello`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[tls_ev_event; injectivity "tls_ev"] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_OPT_MAP_HS) THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_MSG_CH) THEN MESON_TAC[];
    STRUCT_CASES_TAC(ISPEC `a:bool` (cases "bool")) THEN
    REWRITE_TAC[tls_ev_event; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

let S2N_HCP_ELEM_HRR = prove
 (`!x. tls_ev_event x = SOME(HandshakeEvent SendHelloRetryRequest)
       ==> ?r m. x = EvMsg r m /\ tls_hello_retry_request m`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[tls_ev_event; injectivity "tls_ev"] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_OPT_MAP_HS) THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_MSG_HRR) THEN MESON_TAC[];
    STRUCT_CASES_TAC(ISPEC `a:bool` (cases "bool")) THEN
    REWRITE_TAC[tls_ev_event; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

let S2N_HCP_ELEM_SCCS = prove
 (`!x. tls_ev_event x = SOME SendChangeCipherSpec ==> x = EvCcs F`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[tls_ev_event] THEN
    STRUCT_CASES_TAC(ISPEC `tls_server_event_of a0 a1` (cases "option")) THEN
    REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT];
    STRUCT_CASES_TAC(ISPEC `a:bool` (cases "bool")) THEN
    REWRITE_TAC[tls_ev_event; injectivity "tls_ev"; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

let S2N_HCP_MAP_CONS = prove
 (`!(f:A->B) l a r. MAP f l = CONS a r
        ==> ?x l'. l = CONS x l' /\ f x = a /\ MAP f l' = r`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN MESON_TAC[]);;

let S2N_HCP_MAP_NIL = prove
 (`!(f:A->B) l. MAP f l = [] <=> l = []`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; NOT_CONS_NIL]);;

let S2N_HCP_MAP_2 = prove
 (`!(f:A->B) l a b. MAP f l = [a;b]
        ==> ?x1 x2. l = [x1;x2] /\ f x1 = a /\ f x2 = b`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_MAP_CONS) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `l1:A list`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HCP_MAP_CONS) THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `l2:A list`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `MAP (f:A->B) l2 = []` THEN REWRITE_TAC[S2N_HCP_MAP_NIL] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC [`x1:A`; `x2:A`] THEN ASM_REWRITE_TAC[]);;

let S2N_HCP_MAP_3 = prove
 (`!(f:A->B) l a b c. MAP f l = [a;b;c]
        ==> ?x1 x2 x3. l = [x1;x2;x3] /\ f x1 = a /\ f x2 = b /\ f x3 = c`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_HCP_MAP_CONS) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `l1:A list`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HCP_MAP_CONS) THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `l2:A list`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HCP_MAP_CONS) THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `l3:A list`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `MAP (f:A->B) l3 = []` THEN REWRITE_TAC[S2N_HCP_MAP_NIL] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC [`x1:A`; `x2:A`; `x3:A`] THEN ASM_REWRITE_TAC[]);;

let S2N_HCP_MS_ELEM2 = prove
 (`!x1 x2. tls_ev_event x1 = SOME(HandshakeEvent RecvClientHello) /\
           tls_ev_event x2 = SOME(HandshakeEvent SendHelloRetryRequest)
           ==> S2N_HCP_MS_SHAPE (tls_ev_msgs [x1;x2])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    X_CHOOSE_THEN `r1:bool` (X_CHOOSE_THEN `m1:byte list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))
      (MATCH_MP S2N_HCP_ELEM_CH (CONJUNCT1 th)) THEN
    X_CHOOSE_THEN `r2:bool` (X_CHOOSE_THEN `m2:byte list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
      (MATCH_MP S2N_HCP_ELEM_HRR (CONJUNCT2 th))) THEN
  REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN DISJ2_TAC THEN
  REWRITE_TAC[tls_ev_msgs] THEN
  MAP_EVERY EXISTS_TAC [`m1:byte list`; `m2:byte list`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCP_HRR_NE THEN ASM_REWRITE_TAC[]);;

let S2N_HCP_MS_ELEM3 = prove
 (`!x1 x2 x3. tls_ev_event x1 = SOME(HandshakeEvent RecvClientHello) /\
              tls_ev_event x2 = SOME(HandshakeEvent SendHelloRetryRequest) /\
              tls_ev_event x3 = SOME SendChangeCipherSpec
              ==> S2N_HCP_MS_SHAPE (tls_ev_msgs [x1;x2;x3])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    X_CHOOSE_THEN `r1:bool` (X_CHOOSE_THEN `m1:byte list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))
      (MATCH_MP S2N_HCP_ELEM_CH (CONJUNCT1 th)) THEN
    X_CHOOSE_THEN `r2:bool` (X_CHOOSE_THEN `m2:byte list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
      (MATCH_MP S2N_HCP_ELEM_HRR (CONJUNCT1(CONJUNCT2 th))) THEN
    SUBST_ALL_TAC(MATCH_MP S2N_HCP_ELEM_SCCS (CONJUNCT2(CONJUNCT2 th)))) THEN
  REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN DISJ2_TAC THEN
  REWRITE_TAC[tls_ev_msgs] THEN
  MAP_EVERY EXISTS_TAC [`m1:byte list`; `m2:byte list`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCP_HRR_NE THEN ASM_REWRITE_TAC[]);;

let S2N_HCP_MS_OF_FILTERED = prove
 (`!tr:tls_ev list.
     (MAP tls_ev_event tr = [] \/
      MAP tls_ev_event tr =
        [SOME(HandshakeEvent RecvClientHello);
         SOME(HandshakeEvent SendHelloRetryRequest)] \/
      MAP tls_ev_event tr =
        [SOME(HandshakeEvent RecvClientHello);
         SOME(HandshakeEvent SendHelloRetryRequest);
         SOME SendChangeCipherSpec])
     ==> S2N_HCP_MS_SHAPE (tls_ev_msgs tr)`,
  GEN_TAC THEN STRIP_TAC THENL
   [UNDISCH_TAC `MAP tls_ev_event tr = []` THEN
    REWRITE_TAC[S2N_HCP_MAP_NIL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[tls_ev_msgs; S2N_HCP_MS_SHAPE];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HCP_MAP_2) THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:tls_ev` (X_CHOOSE_THEN `x2:tls_ev`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCP_MS_ELEM2 THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HCP_MAP_3) THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:tls_ev` (X_CHOOSE_THEN `x2:tls_ev`
      (X_CHOOSE_THEN `x3:tls_ev` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCP_MS_ELEM3 THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCP_MS_OF_TR = prove
 (`!tr:tls_ev list. S2N_HCP_TR_SHAPE tr
                    ==> S2N_HCP_MS_SHAPE (tls_ev_msgs tr)`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_TR_SHAPE; S2N_HCP_NO_RCCS_FILTER] THEN
  MP_TAC(SPEC `FILTER (\x. ~(x = EvCcs T)) (tr:tls_ev list)`
              S2N_HCP_MS_OF_FILTERED) THEN
  REWRITE_TAC[S2N_HCP_MSGS_FILTER]);;

let S2N_HCP_MS_NOT_SENT_SH = prove
 (`!ms. S2N_HCP_MS_SHAPE ms ==> ~tls_sent_sh ms`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)))) THENL
   [REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; option_DISTINCT];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TLS_HELLO_RETRY_REQUEST_DECODE] o
                  check (fun th -> is_comb(concl th) &&
                          fst(dest_const(rator(concl th))) =
                          "tls_hello_retry_request")) THEN
    DISCH_THEN(X_CHOOSE_THEN `body:byte list` (X_CHOOSE_THEN
      `sh:tls_server_hello` STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; tls_orelse;
                tls_dec_typed] THEN
    ASM_REWRITE_TAC[tls_dec_typed_aux; tls_orelse; option_INJ; UNWIND_THM1;
                    tls_sh_is_hrr]]);;

let S2N_HCP_SHAPE = prove
 (S2N_HCP_SHAPE_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let t1 = MATCH_MP S2N_HCP_SHAPE_TR th in
    let t2 = MATCH_MP S2N_HCP_MS_OF_TR t1 in
    ACCEPT_TAC(CONJ t1 (CONJ t2 (MATCH_MP S2N_HCP_MS_NOT_SENT_SH t2)))));;

let S2N_HCP_SHAPE_FIELDS = prove
 (S2N_HCP_SHAPE_FIELDS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_srv_fields_in conn tr s0` THEN
  REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC
    `val (read (memory :> bytes32
        (word_add conn (word s2n_connection__handshake__state_machine))) s0) =
     2` THENL
   [POP_ASSUM(fun hc ->
      RULE_ASSUM_TAC(fun th -> try MP th hc with Failure _ -> th) THEN
      FIRST_X_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_rel_progress"
            with _ -> false)
        then ASSUME_TAC(REWRITE_RULE[hc] th) else failwith "no")) THEN
    FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) &&
         can (find_term (fun t -> t = `tls13_handshake_gcc13_O2`)) (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else failwith "no") THEN
    MP_TAC(SPECL
      [`val (read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__handshake_type))) s0)`;
       `val (read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__message_number))) s0)`;
       `tr:tls_ev list`; `st:tls_server_state`] S2N_HCP_SHAPE) THEN
    ASM_REWRITE_TAC[];
    POP_ASSUM(fun hc ->
      FIRST_X_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_rel_progress"
            with _ -> false)
        then ASSUME_TAC(REWRITE_RULE[s2n_rel_progress; EQF_INTRO hc;
                                     COND_CLAUSES] th)
        else failwith "no")) THEN
    FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) &&
         can (find_term (fun t -> t = `tr:tls_ev list`)) (concl th)
      then MP_TAC th else failwith "no") THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
    REWRITE_TAC[S2N_HCP_TR_SHAPE; S2N_HCP_MS_SHAPE; tls_ev_msgs; MAP;
                tls_no_rccs; FILTER; tls_sent_sh; tls_ms_sh; tls_last_dec;
                option_DISTINCT]]);;

(* ------------------------------------------------------------------------- *)
(* PART 9. s2n_int_suite. A static suite structure of the image, with a      *)
(* record algorithm that is NULL or static (the library state of the end:    *)
(* s2n_lib_init), has the extents and the encryption limit that the          *)
(* invariant states (the tables of s2n_lib_static_tab).                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_CONTAINED_PC = prove
 (`!(pc:num) a d n m. (0 < n ==> d <= a /\ a + n <= d + m)
     ==> contained (word(pc + a):int64,n) (word(pc + d):int64,m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word pc:int64`; `&a:int`; `&d:int`; `n:num`; `m:num`]
         CONTAINED_SIMPLE_64) THEN
  REWRITE_TAC[GSYM WORD_IWORD; WORD_ADD] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HCP_SUITES_RANGE = prove
 (`ALL (\t. libs2n_data <= FST t /\
            FST t + s2n_cipher_suite_size <= libs2n_data + libs2n_data_size)
       s2n_static_suites_gcc13_O2`,
  REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL; FST] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HCP_RAS_RANGE = prove
 (`ALL (\r. libs2n_data <= FST r /\
            FST r + s2n_record_algorithm_size <=
            libs2n_data + libs2n_data_size)
       s2n_static_ras_gcc13_O2`,
  REWRITE_TAC[s2n_static_ras_gcc13_O2; ALL; FST] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HCP_RAS_LIMIT = prove
 (`ALL (\r. ~(word(SND r):int64 = word 0)) s2n_static_ras_gcc13_O2`,
  REWRITE_TAC[s2n_static_ras_gcc13_O2; ALL; SND] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HCP_SUITE_CORE = prove
 (`!(pc:num) (s:armstate) (su:int64).
     s2n_lib_static_tab pc s /\ s2n_lib_init pc s /\
     EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2 /\
     ~(read (memory :> bytes64
          (word_add su (word s2n_cipher_suite__record_alg))) s = word 0)
     ==> contained (su,s2n_cipher_suite_size)
                   (word(pc + libs2n_data),libs2n_data_size) /\
         contained (read (memory :> bytes64
                     (word_add su (word s2n_cipher_suite__record_alg))) s,
                    s2n_record_algorithm_size)
                   (word(pc + libs2n_data),libs2n_data_size) /\
         ~(read (memory :> bytes64
             (word_add (read (memory :> bytes64
                 (word_add su (word s2n_cipher_suite__record_alg))) s)
               (word s2n_record_algorithm__encryption_limit))) s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_lib_static_tab; s2n_lib_init] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `EX (\t:num#num#num#num#num. (su:int64) = word(pc + FST t))
                  s2n_static_suites_gcc13_O2` THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num#num#num#num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = `su:int64` then SUBST_ALL_TAC th
    else failwith "no") THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_hcp_hd th = "ALL" &&
       s2n_hcp_has_c "s2n_static_ras_gcc13_O2" (concl th) &&
       s2n_hcp_has_c "s2n_static_suites_gcc13_O2" (concl th)
    then MP_TAC(MP (SPEC `t:num#num#num#num#num`
                     (REWRITE_RULE[GSYM ALL_MEM] th))
                   (ASSUME `MEM (t:num#num#num#num#num)
                                s2n_static_suites_gcc13_O2`))
    else failwith "no") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD; ADD_ASSOC]) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun d -> ASM_MESON_TAC[d])
    (MP_TAC o REWRITE_RULE[GSYM EX_MEM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num#num` STRIP_ASSUME_TAC) THEN
  (* the three facts *)
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCP_CONTAINED_PC THEN
    MP_TAC(MP (SPEC `t:num#num#num#num#num`
            (REWRITE_RULE[GSYM ALL_MEM] S2N_HCP_SUITES_RANGE))
          (ASSUME `MEM (t:num#num#num#num#num)
                       s2n_static_suites_gcc13_O2`)) THEN
    BETA_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCP_CONTAINED_PC THEN
    MP_TAC(MP (SPEC `r:num#num`
            (REWRITE_RULE[GSYM ALL_MEM] S2N_HCP_RAS_RANGE))
          (ASSUME `MEM (r:num#num) s2n_static_ras_gcc13_O2`)) THEN
    BETA_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `r:num#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num`
    (X_CHOOSE_THEN `lim:num` SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_hcp_hd th = "ALL" &&
       s2n_hcp_has_c "s2n_static_ras_gcc13_O2" (concl th) &&
       not(s2n_hcp_has_c "s2n_static_suites_gcc13_O2" (concl th)) &&
       s2n_hcp_has_c "GABS" (concl th) &&
       s2n_hcp_has_c "SND" (concl th) = false
    then MP_TAC(MP (SPEC `(a:num,lim:num)` (REWRITE_RULE[GSYM ALL_MEM] th))
                   (ASSUME `MEM (a:num,lim:num) s2n_static_ras_gcc13_O2`))
    else failwith "no") THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN
  MP_TAC(MP (SPEC `(a:num,lim:num)`
          (REWRITE_RULE[GSYM ALL_MEM] S2N_HCP_RAS_LIMIT))
        (ASSUME `MEM (a:num,lim:num) s2n_static_ras_gcc13_O2`)) THEN
  REWRITE_TAC[SND] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S2N_HCP_INT_SUITE: the suite stored at the end is the entry's (a static   *)
(* suite: the new conjunct of s2n_int_suite) or one of the closed policy     *)
(* (s2n_pol_closed of s2n_cfg_ok), hence static, and the core lemma gives    *)
(* the rest; the curves are a hypothesis.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_SUITE = prove
 (S2N_HCP_INT_SUITE_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hent = CONJUNCT1 th in
    let r1 = CONJUNCT2 th in
    let hag = CONJUNCT1 r1 in
    let r1b = CONJUNCT2 r1 in
    let hini = CONJUNCT1 r1b in
    let r1c = CONJUNCT2 r1b in
    let hinik = REWRITE_RULE[hini] (CONJUNCT1 r1c) in
    let r1d = CONJUNCT2 r1c in
    let hcfg = CONJUNCT1 r1d in
    let r2 = CONJUNCT2 r1d in
    let henv = CONJUNCT1 r2 in
    let r3 = CONJUNCT2 r2 in
    let hsu = REWRITE_RULE[LET_DEF; LET_END_DEF] (CONJUNCT1 r3) in
    let hcur = REWRITE_RULE[LET_DEF; LET_END_DEF] (CONJUNCT2 r3) in
    let hsu1 = CONJUNCT1 hsu and hrec = CONJUNCT2 hsu in
    let entc = CONJUNCTS(REWRITE_RULE[s2n_int_suite; LET_DEF;
                                      LET_END_DEF] hent) in
    let hex0 = el (length entc - 2) entc and hnull0 = last entc in
    let ag168 = s2n_hcp_agree_eq hag
      `read (memory :> bytes64 (word_add conn (word 168))) s1` in
    let blkeq = s2n_hcp_blk_eq hinik
      `read (memory :> bytes64 (word_add (read (memory :> bytes64
          (word_add conn (word 168))) s0) (word 0))) s1` in
    let cfg = CONJUNCTS(REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF]
                          hcfg) in
    let closed =
      find (fun c -> s2n_hcp_has_c "s2n_pol_closed" (concl c)) cfg in
    let closed1 = CONJUNCT1(REWRITE_RULE[s2n_pol_closed] closed) in
    let env = CONJUNCTS(REWRITE_RULE[s2n_srv_env] henv) in
    let ntab = length env in
    let stab = el (ntab - 2) env and linit = el (ntab - 1) env in
    let eq0 = lhand(concl hsu1) and mem1 = rand(concl hsu1) in
    let su1 = lhand eq0 in
    let case1 = REWRITE_RULE[SYM (ASSUME eq0)] hex0 in
    let case2 = BETA_RULE(MP (SPEC su1 (REWRITE_RULE[GSYM ALL_MEM] closed1))
                             (ASSUME mem1)) in
    let hex1 = DISJ_CASES hsu1 case1 case2 in
    let c = MP (SPECL [`pc:num`; `s1:armstate`; su1] S2N_HCP_SUITE_CORE)
               (CONJ stab (CONJ linit (CONJ hex1 hrec))) in
    MAP_EVERY ASSUME_TAC
      [CONJUNCT1 c; CONJUNCT1(CONJUNCT2 c); CONJUNCT2(CONJUNCT2 c); hcur;
       hex1; ag168; blkeq; hnull0]) THEN
  REWRITE_TAC[s2n_int_suite; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;
