(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_list_process_gen_spec.ml. As in     *)
(* s2n_extension_list_process_proof.ml (whose helpers are copied here with   *)
(* the prefix S2N_ELG_), the loop is a lemma by induction on the number of   *)
(* types left, from one iteration (S2N_ELG_ITER): the invariant at the head  *)
(* of the loop (s2n_elg_inv_gcc13_O2: contents of AWS-LC's region, bytes of  *)
(* the connection and state of the allocator in some state that the first i  *)
(* calls can leave, the constant data of the list as a predicate of the      *)
(* state that the frame of the loop preserves) becomes either the return of  *)
(* the function or the invariant for the next type. Each call of             *)
(* s2n_extension_process goes through the corollary S2N_ELPG_CALL of its     *)
(* generalized theorem (s2n_extension_process_gen_spec.ml), stated for the   *)
(* bytes of the connection and of the table, with the tactics of             *)
(* utils/alloc_call.ml (copied in s2n_extension_recv_gen_helpers.ml); the    *)
(* corollary merges the cases of the theorem into a success, which sets the  *)
(* processed flag of the entry of the table, or an error. The main proof     *)
(* does the error reports (a NULL parsed, a list type that is not below 10), *)
(* the call of s2n_extension_type_list_get, and either returns for a list    *)
(* with no types or enters the loop at the type 0.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ELG_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_list_process"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory: reads of parts of a region whose bytes    *)
(* are known, words read from bytes, and the bytes of s2n_elp_put_gcc13_O2.  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_ELG_READ_WORDS = prove
 (`(!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s. read (memory :> bytes32 a) s =
                  word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s. read (memory :> bytes16 a) s =
                  word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s. read (memory :> bytes8 a) s =
                  word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

let S2N_ELG_BYTES_BOUND = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 2 EXP (8 * l)`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_ELG_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_elp_bytes_gcc13_O2 y p (k + m) =
     s2n_elp_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_elp_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_ELG_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_elp_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1; MOD_LT]);;

let S2N_ELG_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_ELG_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_ELG_PUT_PARTS = prove
 (`!x k l v.
     s2n_elp_put_gcc13_O2 x k l v MOD 2 EXP (8 * k) = x MOD 2 EXP (8 * k) /\
     s2n_elp_put_gcc13_O2 x k l v DIV 2 EXP (8 * (k + l)) =
     x DIV 2 EXP (8 * (k + l)) /\
     s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) k l =
     v MOD 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `x MOD A < A /\ v MOD B < B` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  ABBREV_TAC `q = x DIV (A * B)` THEN ABBREV_TAC `r = x MOD A` THEN
  ABBREV_TAC `w = v MOD B` THEN
  SUBGOAL_THEN `r + A * w + (A * B) * q = r + A * (w + B * q)`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT];
    SUBGOAL_THEN `r + A * (w + B * q) = (r + A * w) + (A * B) * q`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; MULT_EQ_0] THEN
    REWRITE_TAC[ARITH_RULE `a + b = b <=> a = 0`] THEN
    MATCH_MP_TAC DIV_LT THEN
    MATCH_MP_TAC(ARITH_RULE
     `r < A /\ A * (w + 1) <= A * B ==> r + A * w < A * B`) THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT; ADD_CLAUSES] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT]]);;

let S2N_ELG_BYTES_PUT = prove
 (`(!x k l v p m.
      p + m <= k
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
          s2n_elp_bytes_gcc13_O2 x p m) /\
   (!x k l v p m.
      k + l <= p
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
          s2n_elp_bytes_gcc13_O2 x p m) /\
   (!x k l v.
      s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) k l =
      v MOD 2 EXP (8 * l))`,
  REWRITE_TAC[S2N_ELG_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_ELG_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_ELG_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_ELG_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_ELG_PUT_PARTS]]);;

let S2N_ELG_PUT_BOUND = prove
 (`!x k l v n.
     x < 2 EXP (8 * n) /\ k + l <= n
     ==> s2n_elp_put_gcc13_O2 x k l v < 2 EXP (8 * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 EXP (8 * n) = 2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l)))`
  (fun th -> SUBST1_TAC th THEN
             UNDISCH_TAC `x < 2 EXP (8 * n)` THEN SUBST1_TAC th) THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `x:num`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`2 EXP (8 * (k + l))`; `s2n_elp_put_gcc13_O2 x k l v`;
                `2 EXP (8 * (n - (k + l)))`] RDIV_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_ELG_PUT_PARTS] THEN
  MESON_TAC[]);;

let S2N_ELG_READ_SPLIT = prove
 (`!(a:int64) y p k m s.
     read (memory :> bytes(word_add a (word p),k)) s =
     s2n_elp_bytes_gcc13_O2 y p k /\
     read (memory :> bytes(word_add a (word(p + k)),m)) s =
     s2n_elp_bytes_gcc13_O2 y (p + k) m
     ==> read (memory :> bytes(word_add a (word p),k + m)) s =
         s2n_elp_bytes_gcc13_O2 y p (k + m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_ELG_BYTES_SPLIT]);;

let S2N_ELG_INDEX = prove
 (`!(t:int16) l.
     (s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l) /\
     (~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; CONJUNCT1 LT] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `t:int16 = h` THEN ASM_REWRITE_TAC[LT_0; LT_SUC; SUC_INJ]);;

let S2N_ELG_ID = prove
 (`(!t. s2n_extension_id_gcc13_O2 t < 21 <=>
        MEM t s2n_supported_extensions_gcc13_O2) /\
   (!t. ~MEM t s2n_supported_extensions_gcc13_O2
        ==> s2n_extension_id_gcc13_O2 t = 21)`,
  SUBGOAL_THEN `LENGTH s2n_supported_extensions_gcc13_O2 = 21` ASSUME_TAC
  THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
    CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  ASM_MESON_TAC[S2N_ELG_INDEX]);;

let (S2N_ELG_ARITH_TAC:tactic) =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="]
  and avoiders = ["read"; "write"; "word"; "EXP"; "val"] in
  let avoiderp tm =
    match tm with Const(n,_) -> mem n avoiders | _ -> false in
  let filtered tm =
    (is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm))) &&
    not(can (find_term avoiderp) tm) in
  W(fun (asl,w) ->
    let asl' = filter (fun (_,th) -> filtered(concl th)) asl in
    MAP_EVERY (MP_TAC o snd) asl' THEN CONV_TAC ARITH_RULE);;

(* The bytes of puts, with the side conditions proved by S2N_ELG_ARITH_TAC   *)

let S2N_ELG_BYTES_PUT_TAC =
  let c1,c23 = CONJ_PAIR S2N_ELG_BYTES_PUT in
  let c2,c3 = CONJ_PAIR c23 in
  let is_bp t =
    match t with
      Comb(Comb(Comb(Const("s2n_elp_bytes_gcc13_O2",_),x),_),_) ->
        (match x with
           Comb(Comb(Comb(Comb(Const("s2n_elp_put_gcc13_O2",_),_),_),_),_)
             -> true
         | _ -> false)
    | _ -> false in
  let step t =
    let xx,m = dest_comb t in let xx,p = dest_comb xx in
    let put = rand xx in
    let xx,v = dest_comb put in let xx,l = dest_comb xx in
    let xx,k = dest_comb xx in let x = rand xx in
    let try1 = SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
                               (mk_binop `(+):num->num->num` p m) k) MP_TAC
               THENL
                [S2N_ELG_ARITH_TAC;
                 DISCH_THEN(fun th ->
                   REWRITE_TAC[MATCH_MP (SPECL [x;k;l;v;p;m] c1) th])]
    and try2 = SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
                               (mk_binop `(+):num->num->num` k l) p) MP_TAC
               THENL
                [S2N_ELG_ARITH_TAC;
                 DISCH_THEN(fun th ->
                   REWRITE_TAC[MATCH_MP (SPECL [x;k;l;v;p;m] c2) th])]
    and try3 = if p = k && m = l then REWRITE_TAC[c3] else NO_TAC in
    FIRST [try3; try1; try2] in
  let rec tac (asl,w) =
    match find_terms is_bp w with
      [] -> ALL_TAC (asl,w)
    | t::_ -> (step t THEN tac) (asl,w) in
  tac;;

(* The split of a goal read (memory :> bytes(word_add a (word b0),E - b0)) s *)
(* = s2n_elp_bytes_gcc13_O2 y b0 (E - b0) into the goals for the parts       *)
(* (b_i,l_i) (the l_i bytes from b_i, the last one ending at E)              *)

let S2N_ELG_SPLIT_TAC =
  let rec tac pieces (asl,w) =
    match pieces with
      [] -> ALL_TAC (asl,w)
    | [b,l] ->
        let lt = lhand w in
        let comp = rand(rator lt) in
        let pr = rand(rand comp) in
        let len = rand pr in
        (SUBGOAL_THEN (mk_eq(len,l)) MP_TAC THENL
          [S2N_ELG_ARITH_TAC; DISCH_THEN SUBST1_TAC]) (asl,w)
    | (b,l)::(((b',_)::_) as rest) ->
        let lt = lhand w in
        let s = rand lt in
        let comp = rand(rator lt) in
        let pr = rand(rand comp) in
        let addr = lhand pr and len = rand pr in
        let a = lhand addr in
        let y = rand(rator(rator(rand w))) in
        let e = lhand len in
        let m = mk_binop `(-):num->num->num` e b' in
        let th = SPECL [a; y; b; l; m; s] S2N_ELG_READ_SPLIT in
        let eq1 = mk_eq(mk_binop `(+):num->num->num` l m, len)
        and eq2 = mk_eq(mk_binop `(+):num->num->num` b l, b') in
        let arith_then tm k =
          if lhs tm = rhs tm then k []
          else SUBGOAL_THEN tm MP_TAC THENL
                [S2N_ELG_ARITH_TAC; DISCH_THEN(fun th -> k [th])] in
        (arith_then eq1 (fun e1 ->
          arith_then eq2 (fun e2 ->
            MATCH_MP_TAC (REWRITE_RULE(e1 @ e2) th) THEN
            CONJ_TAC THENL [ALL_TAC; tac rest]))) (asl,w) in
  tac;;

let S2N_ELG_PUT_SAME = prove
 (`!x k l. s2n_elp_put_gcc13_O2 x k l (s2n_elp_bytes_gcc13_O2 x k l) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_elp_bytes_gcc13_O2; MOD_MOD_REFL] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; GSYM DIV_DIV] THEN
  MP_TAC(SPECL [`x DIV 2 EXP (8 * k)`; `2 EXP (8 * l)`] DIVISION) THEN
  MP_TAC(SPECL [`x:num`; `2 EXP (8 * k)`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  ABBREV_TAC `y = x DIV A` THEN ABBREV_TAC `r = x MOD A` THEN
  ABBREV_TAC `q = y DIV B` THEN ABBREV_TAC `m = y MOD B` THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  CONV_TAC NUM_RING);;

let S2N_ELG_READ_BOUND = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v ==> v < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

let S2N_ELG_PIECE_TAC y =
  EXPAND_TAC y THEN S2N_ELG_BYTES_PUT_TAC THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  W(fun (asl,w) ->
    let bnds = mapfilter (fun (_,th) -> MATCH_MP S2N_ELG_READ_BOUND th) asl in
    ASM_SIMP_TAC(MOD_LT :: bnds));;

let S2N_ELG_BYTES8_TO_1 = prove
 (`!(a:int64) w s. read (memory :> bytes8 a) s = w
                   ==> read (memory :> bytes(a,1)) s = val w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_ELG_READ_WORDS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_ELG_OR1 = prove
 (`!p:byte. bit 0 p ==> word_or p (word 1) = p`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; DIMINDEX_8] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_ELG_MARK_FIELDS = prove
 (`!x e' e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_mark_gcc13_O2 x e') e =
     s2n_elp_pdata_gcc13_O2 x e /\
     s2n_elp_psize_gcc13_O2 (s2n_elp_mark_gcc13_O2 x e') e =
     s2n_elp_psize_gcc13_O2 x e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_mark_gcc13_O2 x e') e =
     s2n_elp_ptype_gcc13_O2 x e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_mark_gcc13_O2; s2n_elp_pdata_gcc13_O2;
              s2n_elp_psize_gcc13_O2; s2n_elp_ptype_gcc13_O2] THEN
  ABBREV_TAC
   `v = val(word_or (s2n_elp_pproc_gcc13_O2 x e') (word 1):byte)` THEN
  DISJ_CASES_TAC(ARITH_RULE `e <= e' \/ e' < e:num`) THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
  FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELG_BYTES_PUT)) THEN
         ASM_ARITH_TAC;
         MATCH_MP_TAC(el 1 (CONJUNCTS S2N_ELG_BYTES_PUT)) THEN
         ASM_ARITH_TAC]);;

let S2N_ELG_TABLE_FIELDS = prove
 (`!iana pt i e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_pdata_gcc13_O2 pt e /\
     s2n_elp_psize_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_psize_gcc13_O2 pt e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_ptype_gcc13_O2 pt e`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_elp_table_gcc13_O2; S2N_ELG_MARK_FIELDS]);;

(* ------------------------------------------------------------------------- *)
(* The parts of the table of the parsed extensions (704 bytes) and of the    *)
(* connection: separation facts for a part from those of the whole region,   *)
(* and the facts of the callee about the bytes at s0.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_PARSED_CONT = prove
 (`!(parsed:int64) k n.
     k + n <= 704
     ==> contained (word_add parsed (word k),n) (parsed,704)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`parsed:int64`; `k:num`; `0`; `n:num`; `704`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_ELG_PARSED_SUB = prove
 (`!(parsed:int64) k n (x:int64#num).
     k + n <= 704 /\ nonoverlapping x (parsed,704)
     ==> nonoverlapping (word_add parsed (word k),n) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(parsed:int64,704)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_ELG_PARSED_CONT THEN ASM_REWRITE_TAC[]);;

let S2N_ELG_PARSED_SUB0 = prove
 (`!(parsed:int64) n (x:int64#num).
     n <= 704 /\ nonoverlapping x (parsed,704)
     ==> nonoverlapping (parsed,n) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`parsed:int64`; `0`; `n:num`; `x:int64#num`]
    S2N_ELG_PARSED_SUB) THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES]; REWRITE_TAC[]]);;

(* The part (k,n) of the table (the assumption k + n <= 704 is given as a    *)
(* theorem): its separation from everything that the whole table is          *)
(* separate from, in both orientations, and from the regions of the          *)
(* allocator                                                                 *)

let S2N_ELG_PART_FACTS_TAC (side:thm) k n =
  let part = mk_pair(mk_comb(`word_add (parsed:int64)`,
                             mk_comb(`word:num->int64`,k)),n) in
  let tab = `parsed:int64,704` in
  W(fun (asl,w) ->
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),x),y) ->
          let th' =
            if y = tab && x <> tab then th
            else if x = tab && y <> tab
            then CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) th
            else failwith "no" in
          MATCH_MP S2N_ELG_PARSED_SUB (CONJ side th')
      | _ -> failwith "no") asl in
    let facts = facts @
      map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) facts in
    MAP_EVERY ASSUME_TAC facts THEN
    SUBGOAL_THEN
     (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,part)),
        `regions:(int64#num)list`)) ASSUME_TAC THENL
     [S2N_ERGA_ALLC_TAC `parsed:int64` `704` THEN CONJ_TAC THENL
       [MATCH_MP_TAC S2N_ELG_PARSED_CONT THEN ACCEPT_TAC side;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* The part (parsed,n) of the table, from its first byte                     *)

let S2N_ELG_PART0_FACTS_TAC (side:thm) n =
  let part = mk_pair(`parsed:int64`,n) in
  let tab = `parsed:int64,704` in
  W(fun (asl,w) ->
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),x),y) ->
          let th' =
            if y = tab && x <> tab then th
            else if x = tab && y <> tab
            then CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) th
            else failwith "no" in
          MATCH_MP S2N_ELG_PARSED_SUB0 (CONJ side th')
      | _ -> failwith "no") asl in
    let facts = facts @
      map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) facts in
    MAP_EVERY ASSUME_TAC facts THEN
    SUBGOAL_THEN
     (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,part)),
        `regions:(int64#num)list`)) ASSUME_TAC THENL
     [S2N_ERGA_ALLC_TAC `parsed:int64` `704` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`parsed:int64`; `0`; n] S2N_ELG_PARSED_CONT) THEN
        REWRITE_TAC[WORD_ADD_0] THEN
        ANTS_TAC THENL [REWRITE_TAC[ADD_CLAUSES] THEN ACCEPT_TAC side;
                        REWRITE_TAC[]];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* A part of the connection, inside its 4280 bytes                           *)

let S2N_ELG_CONN_CONT = prove
 (`!(conn:int64) k n. k + n <= 4280
     ==> contained (word_add conn (word k),n) (conn,4280)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `k:num`; `0`; `n:num`; `4280`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_ELG_CONN_PIECES = prove
 (`!(conn:int64) (x:int64#num).
     nonoverlapping x (conn,4280)
     ==> nonoverlapping x (conn,80) /\
         nonoverlapping x (word_add conn (word 83),2725) /\
         nonoverlapping x (word_add conn (word 3512),768)`,
  REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN
  S2N_ERGA_FLIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[] THEN
  FIRST [MATCH_MP_TAC S2N_ERGA_CONTAINED_SAME THEN ARITH_TAC;
         MATCH_MP_TAC S2N_ELG_CONN_CONT THEN ARITH_TAC]);;

let S2N_ELG_PART_PIECES_INS = prove
 (`!(conn:int64) k n.
     k + n <= 704
     ==> nonoverlapping (word_add (word_add conn (word 2808)) (word k),n)
                        (conn,80) /\
         nonoverlapping (word_add (word_add conn (word 2808)) (word k),n)
                        (word_add conn (word 83),2725) /\
         nonoverlapping (word_add (word_add conn (word 2808)) (word k),n)
                        (word_add conn (word 3512),768)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_add (conn:int64) (word 2808))
                          (word k) = word_add conn (word(2808 + k))`]
  THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let S2N_ELG_TP = prove
 (`!(ins:bool) (parsed:int64) (conn:int64) k n.
     k + n <= 704 /\
     (if ins then parsed = word_add conn (word 2808)
      else nonoverlapping (parsed,704) (conn,4280))
     ==> nonoverlapping (word_add parsed (word k),n) (conn,80) /\
         nonoverlapping (word_add parsed (word k),n)
                        (word_add conn (word 83),2725) /\
         nonoverlapping (word_add parsed (word k),n)
                        (word_add conn (word 3512),768)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_ELG_PART_PIECES_INS THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_ELG_CONN_PIECES THEN
    MATCH_MP_TAC S2N_ELG_PARSED_SUB THEN ASM_REWRITE_TAC[] THEN
    S2N_ERGA_FLIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_ELG_READ_BYTES_ALT = prove
 (`!(a:int64) n X s.
     read (memory :> bytes(a,n)) s = X
     ==> (!k m. k + m <= n
                ==> read (memory :> bytes(word_add a (word k),m)) s =
                    s2n_elp_bytes_gcc13_O2 X k m) /\
         (!m. m <= n
              ==> read (memory :> bytes(a,m)) s =
                  s2n_elp_bytes_gcc13_O2 X 0 m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC S2N_ELG_READ_BYTES THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`a:int64`; `n:num`; `X:num`; `0`; `m:num`; `s:armstate`]
      S2N_ELG_READ_BYTES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0]]);;

let S2N_ELG_PIECE_FACT_TAC =
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP S2N_ELG_READ_BYTES_ALT th in
    FIRST [MATCH_MP_TAC (CONJUNCT1 th'); MATCH_MP_TAC (CONJUNCT2 th')]) THEN
  S2N_ELG_ARITH_TAC;;

let s2n_elg_fits_gcc13_O2 = new_definition
 `s2n_elg_fits_gcc13_O2 (x:num) (n:num) <=> x < 2 EXP (8 * n)`;;

let S2N_ELG_READ_FITS = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v
                     ==> s2n_elg_fits_gcc13_O2 v n`,
  REWRITE_TAC[s2n_elg_fits_gcc13_O2; S2N_ELG_READ_BOUND]);;

let S2N_ELG_TP_TAC (side:thm) k n =
  FIRST_ASSUM(fun ifth ->
    if is_cond(concl ifth) then
      MP_TAC(SPECL [`ins:bool`; `parsed:int64`; `conn:int64`; k; n]
                   S2N_ELG_TP) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [ACCEPT_TAC side; ACCEPT_TAC ifth];
                      ALL_TAC] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC
          (l @ map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) l))
    else NO_TAC);;

let S2N_ELG_TP0_TAC (side:thm) n =
  FIRST_ASSUM(fun ifth ->
    if is_cond(concl ifth) then
      MP_TAC(REWRITE_RULE[WORD_ADD_0]
        (SPECL [`ins:bool`; `parsed:int64`; `conn:int64`; `0`; n]
               S2N_ELG_TP)) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC[ADD_CLAUSES] THEN
                                      ACCEPT_TAC side; ACCEPT_TAC ifth];
                      ALL_TAC] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC
          (l @ map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) l))
    else NO_TAC);;

let S2N_ELG_GHOST_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(hd(conjuncts w))) in
    let hths = filter (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl in
    (match hths with
       (_,hth)::_ ->
         let hv = rand(rator(concl hth)) in
         SUBGOAL_THEN (subst [s,`s:armstate`]
           `?h'. (heap_repr:H->armstate->bool) h' (s:armstate) /\
                 (!b. MEM b (blocks:(int64#num)list) ==>
                      MEM b ((live:H->(int64#num)list) h'))`)
         ASSUME_TAC THENL
          [EXISTS_TAC hv THEN ASM_REWRITE_TAC[] THEN
           TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN REWRITE_TAC[];
           ALL_TAC]
     | [] -> ALL_TAC)) THEN
  TRY S2N_ERGA_GHOST_M_TAC THEN
  ASM_REWRITE_TAC[];;

let S2N_ELG_ADDR = prove
 (`!(p:int64) n k. word_add (word_add p (word n)) (word k) =
                   word_add p (word(n + k))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The call for one type, as a step of the list: the state at the entry of   *)
(* s2n_extension_process with the bytes c of the connection, t of the table  *)
(* and m of AWS-LC's region, and the contracts of the callbacks for c. The   *)
(* table after a success has the processed flag of the entry set             *)
(* (s2n_elp_mark_gcc13_O2).                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELPG_CALL_STMT =
 `!ext conn parsed ins iana resp minv recvf mfn wo wl d
   (R:num->num->num->bool) (E:num->num->num->bool) mb mw' merr c t m
   h blocks cont pc returnaddress stackpointer tga mmf msf tlsb ea el ev
   xa xl xv dv ka kl (ko:num->K) regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65696 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     MEM iana s2n_supported_extensions_gcc13_O2 /\
     (~(s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = word 0)
      ==> s2n_extension_recv_recv_gcontract_gcc13_O2 recvf 65536 pc tga mmf
           msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live conn
           c d R E) /\
     (s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = word 0
      ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 mfn 256 pc
           tga mmf msf tlsb ea el ev xa xl xv dv conn c
           (word_add conn (word wo)) wl (s2n_elp_bytes_gcc13_O2 c wo wl) mb
           mw' merr) /\
     ~(ext = word 0) /\ ~(recvf = word 0) /\ ~(mfn = word 0) /\
     ~(conn = word 0) /\ ~(parsed = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     wo + wl <= s2n_connection_size /\
     (wo + wl <= 80 \/ 89 <= wo) /\ (wo + wl <= 2808 \/ 3512 <= wo) /\
     (if ins then parsed = word_add conn (word 2808)
      else nonoverlapping (parsed,s2n_parsed_extensions_list_size)
            (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65696),65696; ext,40;
       conn,s2n_connection_size; parsed,s2n_parsed_extensions_list_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65696),65696))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; ext,40; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       ext,40; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40] /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40] /\
     (s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) = word 0
      ==> val(s2n_elp_psize_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana)) =
          0) /\
     val(s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana)) +
     val(s2n_elp_psize_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana)) <
     2 EXP 64 /\
     ALL (nonoverlapping
           (s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana),
            val(s2n_elp_psize_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana))))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word 65696),65696; tlsb,libs2n_tls_size;
       ea,el; xa,xl; ka,kl; ext,40; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping
           (s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana),
            val(s2n_elp_psize_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana))))
      regions
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = parsed /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__recv))) s = recvf /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__if_missing))) s = mfn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = c /\
               read (memory :> bytes(parsed,s2n_parsed_extensions_list_size))
                    s = t /\
               read (memory :> bytelist
                      (s2n_elp_pdata_gcc13_O2 t
                        (s2n_extension_id_gcc13_O2 iana),
                       val(s2n_elp_psize_gcc13_O2 t
                            (s2n_extension_id_gcc13_O2 iana)))) s = d /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko m /\
                     (read X0 s = word 0 /\
                      (?c1. s2n_elg_stept_gcc13_O2 ins iana resp minv wo wl
                             mw' mb R t m c m' c1 /\
                            read (memory :> bytes(conn,s2n_connection_size))
                                 s = c1) /\
                      read (memory :> bytes
                             (parsed,s2n_parsed_extensions_list_size)) s =
                      s2n_elp_mark_gcc13_O2 t
                       (s2n_extension_id_gcc13_O2 iana) \/
                      read X0 s = word 0xffffffff /\
                      (?e. read (memory :> bytes32
                                 (word_add tlsb (word tls_s2n_errno))) s =
                           word e /\
                           s2n_elg_errort_gcc13_O2 iana resp minv merr mb E
                            t m c m' e))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65696),
                                      65696);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The proof of the corollary: the facts of the precondition of              *)
(* s2n_extension_process from the bytes c of the connection and t of the     *)
(* table at s0, the parts of the table around the processed byte, the call,  *)
(* and the table after the call from them.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_CALL_SETUP_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_ELG_ID]; ALL_TAC] THEN
  ABBREV_TAC `e = s2n_extension_id_gcc13_O2 iana` THEN
  ABBREV_TAC `pdata = s2n_elp_pdata_gcc13_O2 t e` THEN
  ABBREV_TAC `psize = s2n_elp_psize_gcc13_O2 t e` THEN
  ABBREV_TAC `ptype = s2n_elp_ptype_gcc13_O2 t e` THEN
  ABBREV_TAC `pproc = s2n_elp_pproc_gcc13_O2 t e` THEN
  ABBREV_TAC `av = s2n_elp_av_gcc13_O2 c` THEN
  ABBREV_TAC `snt = s2n_elp_bytes_gcc13_O2 c 80 3` THEN
  ABBREV_TAC `rcv = s2n_elp_bytes_gcc13_O2 c 83 3` THEN
  ABBREV_TAC `rsp = s2n_elp_bytes_gcc13_O2 c 86 3` THEN
  ABBREV_TAC `cw = s2n_elp_bytes_gcc13_O2 c wo wl`;;

let S2N_ELG_CALL_FACTS_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_ERGA_SNAP0_TAC THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = v &&
       can (find_term ((=) `memory`)) (concl th)
    then ASSUME_TAC(MATCH_MP S2N_ELG_READ_FITS th) else NO_TAC))
   [`c:num`; `t:num`] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8(word_add conn (word 163))) s0 = av /\
    read (memory :> bytes(word_add conn (word 80),3)) s0 = snt /\
    read (memory :> bytes(word_add conn (word 83),3)) s0 = rcv /\
    read (memory :> bytes(word_add conn (word 86),3)) s0 = rsp /\
    read (memory :> bytes64(word_add parsed (word(32 * e)))) s0 = pdata /\
    read (memory :> bytes32(word_add (word_add parsed (word(32 * e)))
                             (word 8))) s0 = psize /\
    read (memory :> bytes16(word_add (word_add parsed (word(32 * e)))
                             (word 24))) s0 = ptype /\
    read (memory :> bytes8(word_add (word_add parsed (word(32 * e)))
                            (word 28))) s0 = pproc`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC
     ["av"; "snt"; "rcv"; "rsp"; "pdata"; "psize"; "ptype"; "pproc"] THEN
    REWRITE_TAC[s2n_elp_av_gcc13_O2; s2n_elp_pdata_gcc13_O2;
                s2n_elp_psize_gcc13_O2; s2n_elp_ptype_gcc13_O2;
                s2n_elp_pproc_gcc13_O2] THEN
    REWRITE_TAC[S2N_ELG_READ_WORDS; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN TRY AP_TERM_TAC THEN S2N_ELG_PIECE_FACT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(parsed,32 * e + 28)) s0 =
    s2n_elp_bytes_gcc13_O2 t 0 (32 * e + 28) /\
    read (memory :> bytes(word_add parsed (word((32 * e + 28) + 1)),
                          704 - ((32 * e + 28) + 1))) s0 =
    s2n_elp_bytes_gcc13_O2 t ((32 * e + 28) + 1) (704 - ((32 * e + 28) + 1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN S2N_ELG_PIECE_FACT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `32 * e + 32 <= 704` ASSUME_TAC THENL
   [UNDISCH_TAC `e < 21` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `32 * e + 28 <= 704` ASSUME_TAC THENL
   [UNDISCH_TAC `e < 21` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((32 * e + 28) + 1) + (704 - ((32 * e + 28) + 1)) <= 704`
  ASSUME_TAC THENL [UNDISCH_TAC `e < 21` THEN ARITH_TAC; ALL_TAC] THEN
  S2N_ELG_PART_FACTS_TAC (ASSUME `32 * e + 32 <= 704`) `32 * e` `32` THEN
  S2N_ELG_TP_TAC (ASSUME `32 * e + 32 <= 704`) `32 * e` `32` THEN
  S2N_ELG_PART0_FACTS_TAC (ASSUME `32 * e + 28 <= 704`) `32 * e + 28` THEN
  S2N_ELG_TP0_TAC (ASSUME `32 * e + 28 <= 704`) `32 * e + 28` THEN
  S2N_ELG_PART_FACTS_TAC
   (ASSUME `((32 * e + 28) + 1) + (704 - ((32 * e + 28) + 1)) <= 704`)
   `(32 * e + 28) + 1` `704 - ((32 * e + 28) + 1)` THEN
  S2N_ELG_TP_TAC
   (ASSUME `((32 * e + 28) + 1) + (704 - ((32 * e + 28) + 1)) <= 704`)
   `(32 * e + 28) + 1` `704 - ((32 * e + 28) + 1)` THEN
  SUBGOAL_THEN `pdata:int64 = word 0 ==> psize:int32 = word 0` ASSUME_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `pdata:int64 = word 0` &&
      can (find_term ((=) `val:int32->num`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && can (find_term (fun t -> t = `s0:armstate`)) c &&
       can (find_term (fun t -> match t with
         Comb(Comb(Const("word_add",_),
                   Comb(Comb(Const("word_add",_),_),_)),_) -> true
       | _ -> false)) c
    then REWRITE_RULE[S2N_ELG_ADDR] th else th);;

let S2N_ELG_CALL_CALL_TAC =
  S2N_ERGA_SUB_TAC
   (S2N_ELG_EXEC,S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  [`ext:int64`; `conn:int64`; `parsed:int64`; `ins:bool`; `iana:int16`;
   `resp:byte`; `minv:int16`; `recvf:int64`; `mfn:int64`; `c:num`; `av:byte`;
   `snt:num`; `rcv:num`; `rsp:num`; `wo:num`; `wl:num`; `pdata:int64`;
   `psize:int32`; `ptype:int16`; `pproc:byte`; `d:byte list`;
   `R:num->num->num->bool`; `E:num->num->num->bool`; `mb:bool`; `mw':num`;
   `merr:num`; `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`;
   `m:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
   `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`;
   `ko:num->K`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`] 1;;

(* The success: the table after the call is that of s2n_elp_mark_gcc13_O2    *)

let S2N_ELG_CALL_OK_TAC =
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),c),_) ->
            c = `memory :> bytes8 (word_add parsed (word (32 * e + 28)))`
        | _ -> false)
     then (let th1 = MATCH_MP S2N_ELG_BYTES8_TO_1 th in
           ASSUME_TAC th1 THEN ASSUME_TAC(MATCH_MP S2N_ELG_READ_BOUND th1))
     else NO_TAC) THEN
  SUBGOAL_THEN `read (memory :> bytes(parsed,704)) s1 =
                s2n_elp_mark_gcc13_O2 t e` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elp_mark_gcc13_O2] THEN
    FIRST_ASSUM(fun th -> if concl th = `s2n_elp_pproc_gcc13_O2 t e = pproc`
                          then REWRITE_TAC[th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_ERGA_SPLICE THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM s2n_elg_fits_gcc13_O2];
      S2N_ELG_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_ELG_GHOST_POST_TAC THEN
  DISJ1_TAC THEN EXISTS_TAC `c1:num` THEN
  REWRITE_TAC[s2n_elg_stept_gcc13_O2] THEN ASM_REWRITE_TAC[];;

let S2N_ELG_CALL_ERR_TAC =
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_ELG_GHOST_POST_TAC THEN
  DISJ2_TAC THEN EXISTS_TAC `e':num` THEN
  REWRITE_TAC[s2n_elg_errort_gcc13_O2] THEN ASM_REWRITE_TAC[];;

let S2N_ELPG_CALL = prove
 (S2N_ELPG_CALL_STMT,
  S2N_ELG_CALL_SETUP_TAC THEN S2N_ELG_CALL_FACTS_TAC THEN
  S2N_ELG_CALL_CALL_TAC THENL
   [S2N_ELG_CALL_OK_TAC; S2N_ELG_CALL_ERR_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The loop, from the load of the array for the type i (at 0x44ae0) to the   *)
(* return. The constant data (the entry of the list at L with the array arr  *)
(* and the number n, the table of the ids, the array, the types and the data *)
(* of their entries) are the predicate s2n_elg_data_gcc13_O2 of the state,   *)
(* which the frame of the loop preserves.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_elg_frame_gcc13_O2 = new_definition
 `s2n_elg_frame_gcc13_O2 (stackpointer:int64) (conn:int64) (parsed:int64)
    (ka:int64) (kl:num) (tlsb:int64) (regions:(int64#num)list) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65760),65760);
              memory :> bytes(conn,s2n_connection_size);
              memory :> bytes(parsed,s2n_parsed_extensions_list_size);
              memory :> bytes(ka,kl);
              memory :> bytes(tlsb,libs2n_tls_size)] ,,
   MAYCHANGE (MAP (\r. memory :> bytes r) regions)`;;

let s2n_elg_data_gcc13_O2 = new_definition
 `s2n_elg_data_gcc13_O2 (pc:num) (L:int64) (arr:int64) (n:num)
     (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
     (recvf:num->int64) (mfn:num->int64) (pt:num) (d:num->byte list)
     (s:armstate) <=>
    read (memory :> bytes64 L) s = arr /\
    read (memory :> bytes8(word_add L (word 8))) s = word n /\
    (!i. i < 60
         ==> read (memory :> bytes8
                    (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i))) /\
    (!j. j < n
         ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
             tys j /\
             read (memory :> bytes16(tys j)) s = iana j /\
             read (memory :> bytes8(word_add (tys j)
                    (word s2n_extension_type__is_response))) s = resp j /\
             read (memory :> bytes16(word_add (tys j)
                    (word s2n_extension_type__minimum_version))) s =
             minv j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__recv))) s = recvf j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__if_missing))) s = mfn j /\
             read (memory :> bytelist
                    (s2n_elp_pdata_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2(iana j)),
                     val(s2n_elp_psize_gcc13_O2 pt
                          (s2n_extension_id_gcc13_O2(iana j))))) s = d j)`;;


(* ------------------------------------------------------------------------- *)
(* The invariant at the head of the loop (0x44ae0) for the type i, with the  *)
(* contents m of AWS-LC's region and the bytes c of the connection that the  *)
(* first i calls can leave, and the allocator's state h; and the end of the  *)
(* function: the return to the caller with the result of the list.           *)
(* ------------------------------------------------------------------------- *)

let s2n_elg_inv_gcc13_O2 = new_definition
 `s2n_elg_inv_gcc13_O2 (pc:num) (stackpointer:int64) (L:int64) (arr:int64)
    (n:num) (tys:num->int64) (iana:num->int16) (resp:num->byte)
    (minv:num->int16) (recvf:num->int64) (mfn:num->int64) (pt:num)
    (d:num->byte list) (ins:bool) (wo:num->num) (wl:num->num)
    (mw':num->num->num) (mb:num->num->bool)
    (R:num->num->num->num->num->bool) (cc:num) (ma:num) (conn:int64)
    (parsed:int64) (tga:int64) (mmf:int64) (msf:int64) (dv:num) (ea:int64)
    (el:num) (ev:num) (xa:int64) (xl:num) (xv:num) (ka:int64) (kl:num)
    (ko:num->K) (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (blocks:(int64#num)list) (cont:int64#num->num) (ra:int64) (x19:int64)
    (x20:int64) (x21:int64) (x29:int64) (i:num) (m:num) (c:num) (h:H) =
   \s. i < n /\
       s2n_elg_reach_gcc13_O2 ins iana resp minv wo wl mw' mb R pt cc ma i m
        c /\
       ko m = ko ma /\ (!b. MEM b blocks ==> MEM b (live h)) /\
       aligned_bytes_loaded s (word pc)
         s2n_tls_libs2n_gcc13_O2_mc /\
       read PC s = word(pc + 0x44ae0) /\
       read SP s = word_sub stackpointer (word 64) /\
       read X0 s = L /\ read X19 s = word i /\
       read X20 s = parsed /\ read X21 s = conn /\
       read (memory :> bytes64(word_sub stackpointer (word 64)))
            s = x29 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 64)) (word 8))) s = ra /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 64)) (word 16))) s =
       x19 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 64)) (word 24))) s =
       x20 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 64)) (word 32))) s =
       x21 /\
       read (memory :> bytes64(word_add
         (word_sub stackpointer (word 64)) (word 56))) s = L /\
       s2n_elg_data_gcc13_O2 pc L arr n tys iana resp minv recvf
        mfn pt d s /\
       read (memory :> bytes(conn,s2n_connection_size)) s = c /\
       read (memory :> bytes(parsed,
                             s2n_parsed_extensions_list_size))
            s = s2n_elp_table_gcc13_O2 iana pt i /\
       read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
       tga /\
       read (memory :> bytes64(word(pc + got_memmove))) s =
       mmf /\
       read (memory :> bytes64(word(pc + got_memset))) s =
       msf /\
       read (memory :> bytes8
              (word(pc + data_s_s2n_stack_traces_enabled))) s =
       word 0 /\
       read (memory :> bytes(word(pc + libs2n_data),
                             libs2n_data_size)) s = dv /\
       read (memory :> bytes(ea,el)) s = ev /\
       read (memory :> bytes(xa,xl)) s = xv /\
       read (memory :> bytes(ka,kl)) s = m /\
       heap_repr h s /\
       ALL (\blk. read (memory :> bytes blk) s = cont blk)
        blocks`;;

let s2n_elg_final_gcc13_O2 = new_definition
 `s2n_elg_final_gcc13_O2 (stackpointer:int64) (n:num) (iana:num->int16)
    (resp:num->byte) (minv:num->int16) (ins:bool) (wo:num->num)
    (wl:num->num) (mw':num->num->num) (mb:num->num->bool)
    (R:num->num->num->num->num->bool) (E:num->num->num->num->num->bool)
    (merr:num->num->num) (pt:num) (cc:num) (ma:num) (conn:int64)
    (parsed:int64) (tlsb:int64) (ka:int64) (kl:num) (ko:num->K)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (blocks:(int64#num)list) (cont:int64#num->num) (ra:int64) (x19:int64)
    (x20:int64) (x21:int64) (x29:int64) =
   \s. read PC s = ra /\ read SP s = stackpointer /\
       read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
       read X29 s = x29 /\ read X30 s = ra /\
       ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
       (?h'. heap_repr h' s /\ (!b. MEM b blocks ==> MEM b (live h'))) /\
       (?m'. read (memory :> bytes(ka,kl)) s = m' /\ ko m' = ko ma /\
             (read X0 s = word 0xffffffff /\
              (?j m1 c1 e.
                 j < n /\
                 s2n_elg_reach_gcc13_O2 ins iana resp minv wo wl mw' mb R pt
                  cc ma j m1 c1 /\
                 read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                      s = word e /\
                 s2n_elg_error_gcc13_O2 iana resp minv merr mb E pt j m1 c1
                  m' e) \/
              read X0 s = word 0 /\
              (?c2. s2n_elg_reach_gcc13_O2 ins iana resp minv wo wl mw' mb R
                     pt cc ma n m' c2 /\
                    read (memory :> bytes(conn,s2n_connection_size)) s = c2) /\
              read (memory :> bytes(parsed,s2n_parsed_extensions_list_size))
                   s = s2n_elp_table_gcc13_O2 iana pt n))`;;

(* ------------------------------------------------------------------------- *)
(* The statements: one iteration, and the loop from the type i, by           *)
(* induction on the number k of the types after i.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_LOOP_HYPS_STMT =
 `!n conn parsed ins L arr tys iana resp minv recvf mfn wo wl d
   (R:num->num->num->num->num->bool) (E:num->num->num->num->num->bool)
   (mb:num->num->bool) (mw':num->num->num) (merr:num->num->num) cc pt ma
   (blocks:(int64#num)list) (cont:int64#num->num) pc stackpointer tga mmf msf
   tlsb ea el ev xa xl xv dv ka kl
   (ko:num->K) regions align (heap_repr:H->armstate->bool) live alloc free
   (ra:int64) (x19:int64) (x20:int64) (x21:int64) (x29:int64).

     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65760 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!i m c. i < n /\
              s2n_elg_reach_gcc13_O2 ins iana resp minv wo wl mw' mb R pt cc
               ma i m c
              ==> (~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
                      (s2n_extension_id_gcc13_O2(iana i)) = word 0)
                   ==> s2n_extension_recv_recv_gcontract_gcc13_O2 (recvf i)
                        65536 pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl
                        ko regions heap_repr live conn c (d i) (R i c)
                        (E i c)) /\
                  (s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
                    (s2n_extension_id_gcc13_O2(iana i)) = word 0
                   ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
                        (mfn i) 256 pc tga mmf msf tlsb ea el ev xa xl xv dv
                        conn c (word_add conn (word(wo i))) (wl i)
                        (s2n_elp_bytes_gcc13_O2 c (wo i) (wl i))
                        (mb i c) (mw' i c) (merr i c))) /\
     ~(conn = word 0) /\ ~(parsed = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     (if ins
      then parsed =
           word_add conn (word s2n_connection__client_hello__extensions)
      else nonoverlapping (parsed,s2n_parsed_extensions_list_size)
            (conn,s2n_connection_size)) /\
     (!s s'. s2n_elg_data_gcc13_O2 pc L arr n tys iana resp minv recvf mfn pt
              d s /\
             s2n_elg_frame_gcc13_O2 stackpointer conn parsed ka kl tlsb
              regions s s'
             ==> s2n_elg_data_gcc13_O2 pc L arr n tys iana resp minv recvf mfn
                  pt d s') /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word 65760),65760;
       conn,s2n_connection_size; parsed,s2n_parsed_extensions_list_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size; parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     (!j. j < n
          ==> ~(tys j = word 0) /\ ~(recvf j = word 0) /\ ~(mfn j = word 0) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 65760),65760;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                parsed,s2n_parsed_extensions_list_size] /\
              ALL (nonoverlapping (tys j,40)) regions /\
              wo j + wl j <= s2n_connection_size /\
              (wo j + wl j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo j) /\
              (wo j + wl j <= s2n_connection__client_hello__extensions \/
               s2n_connection__client_hello__extensions +
               s2n_parsed_extensions_list_size <= wo j) /\
              (s2n_elp_pdata_gcc13_O2 pt
                (s2n_extension_id_gcc13_O2(iana j)) = word 0
               ==> val(s2n_elp_psize_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2(iana j))) = 0) /\
              val(s2n_elp_pdata_gcc13_O2 pt
                   (s2n_extension_id_gcc13_O2(iana j))) +
              val(s2n_elp_psize_gcc13_O2 pt
                   (s2n_extension_id_gcc13_O2(iana j))) < 2 EXP 64 /\
              ALL (nonoverlapping
                    (s2n_elp_pdata_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2(iana j)),
                     val(s2n_elp_psize_gcc13_O2 pt
                          (s2n_extension_id_gcc13_O2(iana j)))))
               [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                word_sub stackpointer (word 65760),65760;
                tlsb,libs2n_tls_size; ea,el; xa,xl; ka,kl;
                conn,s2n_connection_size;
                parsed,s2n_parsed_extensions_list_size; tys j,40] /\
              ALL (nonoverlapping
                    (s2n_elp_pdata_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2(iana j)),
                     val(s2n_elp_psize_gcc13_O2 pt
                          (s2n_extension_id_gcc13_O2(iana j)))))
               regions)
     ==> T`;;

let S2N_ELG_LOOP_VARS, S2N_ELG_LOOP_HYPS =
  let vs,b = strip_forall S2N_ELG_LOOP_HYPS_STMT in vs,lhand b;;

let S2N_ELG_INV_TM =
 `s2n_elg_inv_gcc13_O2 pc stackpointer L arr n tys iana resp minv recvf mfn
   pt d ins wo wl mw' mb R cc ma conn parsed tga mmf msf dv ea el ev xa xl xv
   ka kl (ko:num->K) (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
   blocks cont ra x19 x20 x21 x29`;;

let S2N_ELG_FINAL_TM =
 `s2n_elg_final_gcc13_O2 stackpointer n iana resp minv ins wo wl mw' mb R E
   merr pt cc ma conn parsed tlsb ka kl (ko:num->K)
   (heap_repr:H->armstate->bool) (live:H->(int64#num)list) blocks cont ra x19
   x20 x21 x29`;;

let S2N_ELG_FRAME_TM =
 `s2n_elg_frame_gcc13_O2 stackpointer conn parsed ka kl tlsb regions`;;

let S2N_ELG_ITER_STMT =
  let inv = S2N_ELG_INV_TM and fin = S2N_ELG_FINAL_TM
  and fr = S2N_ELG_FRAME_TM in
  let mk_inv i m c h = list_mk_comb(inv,[i;m;c;h]) in
  let s = `s:armstate` in
  let post = mk_abs(s,mk_disj(mk_comb(fin,s),
    list_mk_exists([`m':num`;`c':num`;`h':H`],
      mk_comb(mk_inv `SUC i` `m':num` `c':num` `h':H`,s)))) in
  let concl = list_mk_icomb "ensures"
    [`arm`; mk_inv `i:num` `m:num` `c:num` `h:H`; post; fr] in
  let vs = [`i:num`;`m:num`;`c:num`;`h:H`] in
  list_mk_forall(S2N_ELG_LOOP_VARS @ vs,mk_imp(S2N_ELG_LOOP_HYPS,concl));;

let S2N_ELG_LOOP_STMT =
  let inv = S2N_ELG_INV_TM and fin = S2N_ELG_FINAL_TM
  and fr = S2N_ELG_FRAME_TM in
  let mk_inv i m c h = list_mk_comb(inv,[i;m;c;h]) in
  let concl = list_mk_icomb "ensures"
    [`arm`; mk_inv `i:num` `m:num` `c:num` `h:H`; fin; fr] in
  let inner = list_mk_forall([`k:num`;`i:num`;`m:num`;`c:num`;`h:H`],
                mk_imp(`i + k + 1 = n`,concl)) in
  list_mk_forall(S2N_ELG_LOOP_VARS,mk_imp(S2N_ELG_LOOP_HYPS,inner));;

let S2N_ELG_INT3 = prove
 (`!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`,
  INT_ARITH_TAC);;

let S2N_ELG_GT = prove
 (`!m n:int32.
     (~(val(word_sub m n) = 0) /\
      (ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival n < ival m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM IVAL_EQ] THEN
  MP_TAC(ISPECL [`m:int32`; `n:int32`] ICONG_WORD_SUB) THEN
  MP_TAC(ISPEC `m:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `n:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `word_sub m n:int32` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  SPEC_TAC(`ival(word_sub m n:int32)`,`d:int`) THEN
  SPEC_TAC(`ival(m:int32)`,`x:int`) THEN SPEC_TAC(`ival(n:int32)`,`y:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `-- &2 < k /\ k:int < &2` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ELG_INT3) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

let S2N_ELG_IVAL_WORD = prove
 (`!n. n < 2 EXP 31 ==> ival(word n:int32) = &n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_IWORD] THEN
  MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let S2N_ELG_ZX_COUNT = prove
 (`!n. n < 256
       ==> word_zx(word_zx(word_zx(word n:byte):int32):int64):int32 =
           word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_ELG_ZX_NEXT = prove
 (`!i. word_zx(word_add (word i) (word 1):int64):int32 = word(i + 1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ELG_LE = prove
 (`!n i.
     n < 256 /\ i < 256
     ==> (~(~(val(word_sub
                (word_zx(word_zx(word_zx(word n:byte):int32):int64):int32)
                (word_zx(word_add (word i) (word 1):int64):int32)) = 0) /\
            (ival(word_sub
               (word_zx(word_zx(word_zx(word n:byte):int32):int64):int32)
               (word_zx(word_add (word i) (word 1):int64):int32)) < &0 <=>
             ~(ival(word_zx(word_zx(word_zx(word n:byte):int32):int64)
                    :int32) -
               ival(word_zx(word_add (word i) (word 1):int64):int32) =
               ival(word_sub
                 (word_zx(word_zx(word_zx(word n:byte):int32):int64):int32)
                 (word_zx(word_add (word i) (word 1):int64):int32))))) <=>
          n <= i + 1)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S2N_ELG_ZX_COUNT; S2N_ELG_ZX_NEXT; S2N_ELG_GT] THEN
  SUBGOAL_THEN `ival(word n:int32) = &n /\ ival(word(i + 1):int32) = &(i + 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_ELG_IVAL_WORD THEN ASM_ARITH_TAC;
    REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC]);;

let S2N_ELG_CBZ = prove
 (`!n. n < 256
       ==> (val(word_zx(word_zx(word_zx(word n:byte):int32):int64):int32) =
            0 <=> n = 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_ELG_ZX_COUNT] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_ELG_SLOT_NONZERO = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 64)) (word 56) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_sub sp (word 64)) (word 56):int64 = word_sub sp (word 8)`;
   WORD_SUB_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The constant data are preserved by the frame of the loop.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

(* Reads over the owned regions                                              *)

let S2N_ELG_MAP_READ = prove
 (`(!a regions s s'.
      ALL (nonoverlapping (a,1)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
   (!a regions s s'.
      ALL (nonoverlapping (a,2)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s) /\
   (!a regions s s'.
      ALL (nonoverlapping (a,8)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s) /\
   (!a n regions s s'.
      ALL (nonoverlapping (a,n)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytelist(a,n)) s' =
          read (memory :> bytelist(a,n)) s)`,
  REWRITE_TAC[bytes8; bytes16; bytes64] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[MAYCHANGE_REGIONS_PRESERVES];
    MESON_TAC[MAYCHANGE_REGIONS_PRESERVES];
    MESON_TAC[MAYCHANGE_REGIONS_PRESERVES];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:int64`; `n:num`; `regions:(int64#num)list`;
                  `s:armstate`; `s':armstate`]
      (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* A frame a ,, (b ,, ... ,, z) as ((a ,, b) ,, ...) ,, z                    *)

let S2N_ELG_LEFT_ASSOC_CONV =
  REPEATC(GEN_REWRITE_CONV I [SEQ_ASSOC]);;

let S2N_ELG_DATA_PRESERVED = prove
 (`!pc L arr n tys iana resp minv recvf mfn pt d stackpointer conn parsed ka
    kl tlsb regions.
     ALL (nonoverlapping (L,16))
         [word_sub stackpointer (word 65760),65760; conn,s2n_connection_size;
          parsed,s2n_parsed_extensions_list_size; ka,kl;
          tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (L,16)) regions /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 65760),65760; conn,s2n_connection_size;
          parsed,s2n_parsed_extensions_list_size; ka,kl;
          tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         regions /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 65760),65760; conn,s2n_connection_size;
          parsed,s2n_parsed_extensions_list_size; ka,kl;
          tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n)) regions /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 65760),65760;
                conn,s2n_connection_size;
                parsed,s2n_parsed_extensions_list_size; ka,kl;
                tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping (tys j,40)) regions /\
              ALL (nonoverlapping
                    (s2n_elp_pdata_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2(iana j)),
                     val(s2n_elp_psize_gcc13_O2 pt
                          (s2n_extension_id_gcc13_O2(iana j)))))
               [word_sub stackpointer (word 65760),65760;
                conn,s2n_connection_size;
                parsed,s2n_parsed_extensions_list_size; ka,kl;
                tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping
                    (s2n_elp_pdata_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2(iana j)),
                     val(s2n_elp_psize_gcc13_O2 pt
                          (s2n_extension_id_gcc13_O2(iana j)))))
               regions)
     ==> !s s'.
           s2n_elg_data_gcc13_O2 pc L arr n tys iana resp minv recvf mfn pt d
            s /\
           s2n_elg_frame_gcc13_O2 stackpointer conn parsed ka kl tlsb
            regions s s'
           ==> s2n_elg_data_gcc13_O2 pc L arr n tys iana resp minv recvf mfn
                pt d s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elg_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  CONV_TAC(LAND_CONV(RATOR_CONV(RATOR_CONV S2N_ELG_LEFT_ASSOC_CONV))) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV) [seq] THEN
  BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `s1:armstate`
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_elg_data_gcc13_O2")) (concl th))) THEN
  REWRITE_TAC[s2n_elg_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes64 L) s1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(el 2 (CONJUNCTS S2N_ELG_MAP_READ)) THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      ALL_NONOVERLAPPING_TAC;
      EXPAND_TAC "s1" THEN S2N_ELG_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes8(word_add L (word 8))) s1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELG_MAP_READ)) THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      ALL_NONOVERLAPPING_TAC;
      EXPAND_TAC "s1" THEN S2N_ELG_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes8
                 (word(pc + data_s2n_extension_ianas_to_ids + i))) s1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELG_MAP_READ)) THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      ALL_NONOVERLAPPING_TAC;
      EXPAND_TAC "s1" THEN S2N_ELG_READ_FRAME_TAC THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `recvf:num->int64`))
       (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (tys:num->int64) j` THEN
    ABBREV_TAC `pd = s2n_elp_pdata_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2((iana:num->int16) j))` THEN
    ABBREV_TAC `ps = s2n_elp_psize_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2((iana:num->int16) j))` THEN
    REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC (subst [`s1:armstate`,`s':armstate`] (lhand w))) THEN
    CONJ_TAC THEN
    TRY(FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELG_MAP_READ));
               MATCH_MP_TAC(el 1 (CONJUNCTS S2N_ELG_MAP_READ));
               MATCH_MP_TAC(el 2 (CONJUNCTS S2N_ELG_MAP_READ));
               MATCH_MP_TAC(el 3 (CONJUNCTS S2N_ELG_MAP_READ))] THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
        ALL_NONOVERLAPPING_TAC THEN NO_TAC) THEN
    EXPAND_TAC "s1" THEN S2N_ELG_READ_FRAME_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The window of the stack of a callee below the frame of the function: the  *)
(* region (stackpointer - 65760,65760) of the loop and its part of 65696     *)
(* bytes, and the facts about a region inside a region of the assumptions:   *)
(* its separation from what the larger region is separate from, in both      *)
(* orientations.                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_STK_CONT = prove
 (`!sp:int64. contained (word_sub sp (word 65760),65696)
                        (word_sub sp (word 65760),65760)`,
  GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARITH_TAC);;

(* The facts about a region contained in a region big of the assumptions:    *)
(* its separation from what big is separate from, in both orientations       *)

let S2N_ELG_SHRINK_FACTS_TAC big (cth:thm) =
  let sub1,sub2 = CONJ_PAIR S2N_ERGA_SUB_NONOV in
  let sym = CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) in
  W(fun (asl,w) ->
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),x),y) when x = big ->
          let th1 = MATCH_MP sub1 (CONJ cth th) in [th1; sym th1]
      | Comb(Comb(Const("nonoverlapping",_),x),y) when y = big ->
          let th1 = MATCH_MP sub1 (CONJ cth (sym th)) in [th1; sym th1]
      | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),x)),l)
          when x = big ->
          [MATCH_MP sub2 (CONJ cth th)]
      | _ -> failwith "no") asl in
    MAP_EVERY ASSUME_TAC (List.concat facts));;

let S2N_ELG_STK_FACTS_TAC =
  S2N_ELG_SHRINK_FACTS_TAC `word_sub (stackpointer:int64) (word 65760),65760`
    (SPEC `stackpointer:int64` S2N_ELG_STK_CONT);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the iteration: the constant data at a state from those at an  *)
(* earlier one and the frame since (which the frame of the loop subsumes),   *)
(* its facts at a state, and a call (with the tactics of                     *)
(* utils/alloc_call.ml) that carries the data across.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_IS_DATA_PRES th =
  is_forall(concl th) &&
  can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elg_data_gcc13_O2")) (concl th) &&
  can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elg_frame_gcc13_O2")) (concl th);;

let S2N_ELG_IS_DATA th =
  match fst(strip_comb(concl th)) with
    Const("s2n_elg_data_gcc13_O2",_) -> true | _ -> false;;

(* A goal F sb sv for a frame F with the owned regions, from the assumption  *)
(* between the same states, whose frame it subsumes                          *)

let S2N_ELG_FRAME_FROM_TAC sb sv =
  let pth = prove
   (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  W(fun (asl,w) ->
    let f = rator(rator w) in
    let idem_th = S2N_ERGA_FRAME_IDEMPOT_RULE f in
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP pth o
                check (is_frame_between sb sv)) THEN
    REWRITE_TAC[ETA_AX] THEN
    S2N_ERGA_ALLOC_SUBSUMED_TAC idem_th);;

let S2N_ELG_DATA_FRAME_TAC sb sv =
  FIRST_ASSUM(MATCH_MP_TAC o check S2N_ELG_IS_DATA_PRES) THEN
  EXISTS_TAC sb THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[s2n_elg_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_ELG_FRAME_FROM_TAC sb sv];;

let S2N_ELG_DATA_NOW_TAC sv =
  W(fun (asl,w) ->
    let sbs = mapfilter (fun (_,th) ->
      if S2N_ELG_IS_DATA th then rand(concl th) else failwith "") asl in
    if mem sv sbs then ALL_TAC else
    let sb = find (fun sb -> exists (fun (_,th) ->
                      is_frame_between sb sv th) asl) sbs in
    let dth = snd(find (fun (_,th) -> S2N_ELG_IS_DATA th) asl) in
    SUBGOAL_THEN (mk_comb(rator(concl dth),sv)) ASSUME_TAC THENL
     [S2N_ELG_DATA_FRAME_TAC sb sv; ALL_TAC]);;

(* The facts of the data at the state s (the quantified ones, specialised    *)
(* at i, are carried by the caller)                                          *)

let S2N_ELG_DATA_FACTS_TAC s =
  FIRST_ASSUM(fun th ->
    if S2N_ELG_IS_DATA th && rand(concl th) = s
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_elg_data_gcc13_O2] th)
    else NO_TAC);;

let S2N_ELG_TYPE_FACTS_TAC sv =
  S2N_ELG_DATA_FACTS_TAC sv THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
     can (find_term ((=) `tys:num->int64`)) (concl th) &&
     vfree_in sv (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* The call of the theorem subth at the state s(n-1) (as S2N_ERGA_SUB_TAC),  *)
(* with the data carried to s(n) by the frame of the call, and the entry     *)
(* fields of the table at the call, s2n_elp_table_gcc13_O2 iana pt i, those  *)
(* of pt                                                                     *)

let S2N_ELG_SUBSUB = prove
 (`!x:int64 a b. word_sub (word_sub x (word a)) (word b) =
                 word_sub x (word(a + b))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_ELG_SUB_DATA_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (REWRITE_RULE[S2N_ELG_TABLE_FIELDS; S2N_ELG_SUBSUB]
        (SPECL ilist subth)) in
    S2N_ELG_DATA_NOW_TAC sv THEN
    S2N_ERGA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ERGA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ERGA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_DATA_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    W(fun (asl,w) ->
      let dth = snd(find (fun (_,th) -> S2N_ELG_IS_DATA th) asl) in
      SUBGOAL_THEN (mk_comb(rator(concl dth),sv')) ASSUME_TAC THENL
       [S2N_ELG_DATA_FRAME_TAC sv sv'; ALL_TAC]) THEN
    S2N_ERGA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ERGA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* One iteration: from the invariant for the type i, either the end of the   *)
(* function or the invariant for the type i + 1, for some contents of        *)
(* AWS-LC's region, bytes of the connection and allocator's state.           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_SPEC_I_TAC =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_extension_recv_recv_gcontract_gcc13_O2"))
          (concl th)
    then MP_TAC(SPECL [`i:num`; `m:num`; `c:num`] th) else NO_TAC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MAP_EVERY (ASSUME_TAC o REWRITE_RULE[S2N_ELG_TABLE_FIELDS]) o
               CONJUNCTS)] THEN
  RULE_ASSUM_TAC(fun th ->
    if is_disj(concl th) && can (find_term ((=) `wo:num->num`)) (concl th)
    then CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th else th) THEN
  SUBGOAL_THEN `i < 256` ASSUME_TAC THENL
   [UNDISCH_TAC `i < n` THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `65696 <= val(word_sub stackpointer (word 64):int64)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `65760 <= val(stackpointer:int64)` THEN
    COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_ELG_STK_FACTS_TAC;;

let S2N_ELG_ITER_SETUP_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_elg_inv_gcc13_O2; s2n_elg_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[ENSURES_CONSTANT_PRECONDITION_CONJUNCTS] THEN
  REPEAT DISCH_TAC THEN S2N_ELG_SPEC_I_TAC;;

(* From the invariant to the call of s2n_extension_process for the type i    *)

let S2N_ELG_BODY_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_ERGA_SNAP0_TAC THEN
  S2N_ELG_TYPE_FACTS_TAC `s0:armstate` THEN
  ABBREV_TAC `ty = (tys:num->int64) i` THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add arr
                  (word (8 * val (word i:int64))))) s0 = ty`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word i:int64) = i` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 256` THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ARM_STEPS_TAC S2N_ELG_EXEC (1--6) THEN
  S2N_ELG_DATA_NOW_TAC `s6:armstate` THEN
  S2N_ELG_TYPE_FACTS_TAC `s6:armstate`;;

let S2N_ELG_LOOP_CALL_TAC =
  S2N_ELG_SUB_DATA_TAC (S2N_ELG_EXEC, S2N_ELPG_CALL)
   [`ty:int64`; `conn:int64`; `parsed:int64`; `ins:bool`;
    `(iana:num->int16) i`; `(resp:num->byte) i`; `(minv:num->int16) i`;
    `(recvf:num->int64) i`; `(mfn:num->int64) i`; `(wo:num->num) i`;
    `(wl:num->num) i`; `(d:num->byte list) i`;
    `(R:num->num->num->num->num->bool) i c`;
    `(E:num->num->num->num->num->bool) i c`;
    `(mb:num->num->bool) i c`; `(mw':num->num->num) i c`;
    `(merr:num->num->num) i c`; `c:num`;
    `s2n_elp_table_gcc13_O2 iana pt i`; `m:num`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `pc:num`;
    `word(pc + 281336):int64`; `word_sub stackpointer (word 64):int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`;
    `kl:num`; `ko:num->K`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] 7;;

(* The test of the loop after a call that succeeded                          *)

let S2N_ELG_PCREW_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(REWRITE_RULE ths th) else NO_TAC));;

let S2N_ELG_LE_TAC =
  FIRST_ASSUM(fun th -> if concl th = `n < 256` then
    FIRST_ASSUM(fun th2 -> if concl th2 = `i < 256` then
      S2N_ELG_PCREW_TAC[MATCH_MP S2N_ELG_LE (CONJ th th2)] else NO_TAC)
    else NO_TAC);;

(* The call succeeded and the list ends: the return with the result 0        *)

let S2N_ELG_EXIT_TAC =
  S2N_PC_TAC [] THEN S2N_RUN_TAC (S2N_ELG_EXEC, []) THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  DISJ1_TAC THEN REWRITE_TAC[s2n_elg_final_gcc13_O2] THEN
  S2N_ELG_GHOST_POST_TAC THEN
  SUBGOAL_THEN `n = SUC i` SUBST1_TAC THENL
   [UNDISCH_TAC `n <= i + 1` THEN UNDISCH_TAC `i < n` THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `c1:num` THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `c:num`] THEN
      ASM_REWRITE_TAC[s2n_elg_step_gcc13_O2];
      REFL_TAC];
    REWRITE_TAC[s2n_elp_table_gcc13_O2]];;

(* The call succeeded and the list goes on: the invariant for i + 1          *)

let S2N_ELG_CONT_TAC =
  S2N_PC_TAC [] THEN S2N_ELG_DATA_NOW_TAC `s12:armstate` THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`m':num`; `c1:num`; `h':H`] THEN
  REWRITE_TAC[s2n_elg_inv_gcc13_O2] THEN BETA_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [UNDISCH_TAC `~(n <= i + 1)` THEN ARITH_TAC;
    REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `c:num`] THEN
    ASM_REWRITE_TAC[s2n_elg_step_gcc13_O2];
    ASM_REWRITE_TAC[ADD1; WORD_ADD];
    REWRITE_TAC[s2n_elp_table_gcc13_O2] THEN ASM_REWRITE_TAC[]];;

let S2N_ELG_OK_TAC =
  ARM_STEPS_TAC S2N_ELG_EXEC [8] THEN S2N_ELG_DATA_NOW_TAC `s8:armstate` THEN
  S2N_ELG_DATA_FACTS_TAC `s8:armstate` THEN
  ARM_STEPS_TAC S2N_ELG_EXEC (9--12) THEN
  S2N_ELG_LE_TAC THEN ASM_CASES_TAC `n <= i + 1` THENL
   [S2N_ELG_EXIT_TAC; S2N_ELG_CONT_TAC];;

(* The call failed: the return with the result -1                            *)

let S2N_ELG_ERR_TAC =
  S2N_RUN_TAC (S2N_ELG_EXEC, []) THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  DISJ1_TAC THEN REWRITE_TAC[s2n_elg_final_gcc13_O2] THEN
  S2N_ELG_GHOST_POST_TAC THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`; `m:num`; `c:num`; `e:num`] THEN
  ASM_REWRITE_TAC[s2n_elg_error_gcc13_O2];;

let S2N_ELG_ITER = prove
 (S2N_ELG_ITER_STMT,
  S2N_ELG_ITER_SETUP_TAC THEN S2N_ELG_BODY_TAC THEN S2N_ELG_LOOP_CALL_TAC THENL
   [S2N_ELG_OK_TAC; S2N_ELG_ERR_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The loop lemma, by induction on the number k of types after i, from the   *)
(* iteration lemma: the end of the function, or the invariant for i + 1 for  *)
(* some contents of AWS-LC's region, bytes of the connection and allocator's *)
(* state, from which the induction hypothesis goes on.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_ENSURES_CASES = prove
 (`!(step:A->A->bool) (P:B->C->D->A->bool) Q R.
     (=) subsumed R /\ (!a b c. ensures step (P a b c) Q R)
     ==> ensures step (\s. Q s \/ (?a b c. P a b c s)) Q R`,
  REWRITE_TAC[ensures; subsumed] THEN REPEAT STRIP_TAC THENL
   [ONCE_REWRITE_TAC[eventually_CASES] THEN DISJ1_TAC THEN
    BETA_TAC THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let S2N_ELG_FRAME_IDEMPOT = prove
 (`!stackpointer conn parsed ka kl tlsb regions.
     s2n_elg_frame_gcc13_O2 stackpointer conn parsed ka kl tlsb regions ,,
     s2n_elg_frame_gcc13_O2 stackpointer conn parsed ka kl tlsb regions =
     s2n_elg_frame_gcc13_O2 stackpointer conn parsed ka kl tlsb regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elg_frame_gcc13_O2] THEN
  W(fun (asl,w) -> ACCEPT_TAC(S2N_ERGA_FRAME_IDEMPOT_RULE(rand w))));;

let S2N_ELG_FRAME_ID = prove
 (`!stackpointer conn parsed ka kl tlsb regions.
     (=) subsumed
     s2n_elg_frame_gcc13_O2 stackpointer conn parsed ka kl tlsb regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elg_frame_gcc13_O2] THEN
  CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN ALLOC_SUBSUMED_ID_TAC);;

let S2N_ELG_LOOP = prove
 (S2N_ELG_LOOP_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_ELG_ITER) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THENL
   [MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th))) THEN
      CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]) THEN
    GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elg_inv_gcc13_O2")) (concl th))) THEN
    REWRITE_TAC[s2n_elg_inv_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `i + 0 + 1 = n` THEN REWRITE_TAC[IMP_IMP] THEN
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN ARITH_TAC;
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th))) THEN
      REWRITE_TAC[th; S2N_ELG_FRAME_IDEMPOT]) THEN
    MATCH_MP_TAC S2N_ELG_ENSURES_CASES THEN
    REWRITE_TAC[S2N_ELG_FRAME_ID] THEN REPEAT GEN_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `i + SUC k + 1 = n` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The loop from the type 0, with the invariant for the type 0 and the end   *)
(* written out.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_LOOP0 =
  let inv0 = list_mk_comb(S2N_ELG_INV_TM,
    [`0`; `ma:num`; `cc:num`; `h:H`]) in
  let cncl = list_mk_icomb "ensures"
    [`arm`; inv0; S2N_ELG_FINAL_TM; S2N_ELG_FRAME_TM] in
  let body = mk_imp(mk_conj(S2N_ELG_LOOP_HYPS,`~(n = 0)`),cncl) in
  let body' = mk_forall(`h:H`,body) in
  let stmt = list_mk_forall(sort (<) (frees body'),body') in
  let th = prove
   (stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_ELG_LOOP) THEN
    DISCH_THEN(fun th ->
      let vs = fst(strip_forall(concl th)) in
      let inst v = match fst(dest_var v) with
          "k" -> `n - 1` | "i" -> `0` | "m" -> `ma:num` | "c" -> `cc:num`
        | _ -> v in
      MP_TAC(SPECL (map inst vs) th)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; REWRITE_TAC[]]) in
  REWRITE_RULE[s2n_elg_inv_gcc13_O2; s2n_elg_final_gcc13_O2;
               s2n_elg_frame_gcc13_O2; ARITH_RULE `0 < n <=> ~(n = 0)`;
               CONJUNCT1 s2n_elg_reach_gcc13_O2;
               CONJUNCT1 s2n_elp_table_gcc13_O2] th;;

(* ------------------------------------------------------------------------- *)
(* Regions of the writable data of the library: the entry of the list type   *)
(* and the table of the ids are inside the region (pc + libs2n_data,         *)
(* libs2n_data_size), whose separation from the regions that the calls       *)
(* write the statement gives.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_CONT_DATA = prove
 (`!pc x n. 1016080 <= x /\ (x - 1016080) + n <= 205832
            ==> contained (word(pc + x):int64,n)
                          (word(pc + 1016080):int64,205832)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word pc:int64`; `x:num`; `1016080`; `n:num`; `205832`]
    S2N_ERGA_CONTAINED_ADD) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD]]);;

let S2N_ELG_CONT_L = prove
 (`!pc v. v < 10
          ==> contained (word(pc + data_extension_lists +
                              s2n_extension_type_list_size * v):int64,16)
                        (word(pc + libs2n_data):int64,libs2n_data_size)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_ELG_CONT_DATA THEN ASM_ARITH_TAC);;

let S2N_ELG_CONT_IANAS = prove
 (`!pc. contained (word(pc + data_s2n_extension_ianas_to_ids):int64,60)
                  (word(pc + libs2n_data):int64,libs2n_data_size)`,
  GEN_TAC THEN MATCH_MP_TAC S2N_ELG_CONT_DATA THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the callee-saved registers, the NULL parsed and the       *)
(* list type error (error reports through S2N_RUN_TAC), the data at s0, the  *)
(* call of s2n_extension_type_list_get, the count, and the exit for an empty *)
(* list or the loop lemma from the type 0.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ELG_APRESERVE_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21`;;

let S2N_ELG_MAIN_SETUP_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_ELG_SLOT_NONZERO o
    check (fun th -> concl th = `aligned 16 (stackpointer:int64)`));;

let S2N_ELG_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ELG_EXEC, th);;

let S2N_ELG_LIST_GET_TAC k =
  S2N_ELG_SIM S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`list_type:int32`;
    `word_add (word_sub stackpointer (word 64)) (word 56):int64`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_ELG_RUN_TAC =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_ELG_EXEC in
  S2N_RUN_TAC (S2N_ELG_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_extension_type_list_get", S2N_ELG_LIST_GET_TAC]);;

(* The paths that return an error of the function itself or of               *)
(* s2n_extension_type_list_get: the contents of AWS-LC's region are those    *)
(* at the call                                                               *)

let S2N_ELG_ERROR_TAC =
  S2N_ELG_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ERGA_SNAP0_TAC THEN
  S2N_ELG_RUN_TAC THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_ELG_GHOST_POST_TAC THEN CONV_TAC WORD_RULE;;

let S2N_ELG_L =
  `word(pc + data_extension_lists +
        s2n_extension_type_list_size * val(list_type:int32)):int64`;;

let S2N_ELG_DATA_TM =
  `s2n_elg_data_gcc13_O2 pc
    (word(pc + data_extension_lists +
          s2n_extension_type_list_size * val(list_type:int32)))
    arr n tys iana resp minv recvf mfn pt d`;;

(* The facts of the constant data at s0 and the preservation of the data by  *)
(* the frame of the loop                                                     *)

let S2N_ELG_DATA0_TAC =
  SUBGOAL_THEN (mk_comb(S2N_ELG_DATA_TM,`s0:armstate`)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elg_data_gcc13_O2] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `val(list_type:int32) < 10`)) THEN
    ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN
     `word_add (word(pc + 1048888 + 16 * val(list_type:int32))) (word 8)
      :int64 = word(pc + 1048888 + 16 * val list_type + 8)`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_ELG_TYS_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "nonoverlapping")) (concl th) &&
       can (find_term ((=) `tys:num->int64`)) (concl th)
    then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < n`)) else NO_TAC) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];;

let S2N_ELG_PRESERVED_TAC =
  SUBGOAL_THEN `val(list_type:int32) < 10` ASSUME_TAC THENL
   [UNDISCH_TAC `~(10 <= val(list_type:int32))` THEN ARITH_TAC; ALL_TAC] THEN
  S2N_ELG_SHRINK_FACTS_TAC
   `word(pc + libs2n_data):int64,libs2n_data_size`
   (MP (SPECL [`pc:num`; `val(list_type:int32)`] S2N_ELG_CONT_L)
       (ASSUME `val(list_type:int32) < 10`)) THEN
  S2N_ELG_SHRINK_FACTS_TAC
   `word(pc + libs2n_data):int64,libs2n_data_size`
   (SPEC `pc:num` S2N_ELG_CONT_IANAS) THEN
  MP_TAC(SPECL [`pc:num`; S2N_ELG_L; `arr:int64`; `n:num`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `recvf:num->int64`; `mfn:num->int64`; `pt:num`;
    `d:num->byte list`; `stackpointer:int64`; `conn:int64`; `parsed:int64`;
    `ka:int64`; `kl:num`; `tlsb:int64`; `regions:(int64#num)list`]
    S2N_ELG_DATA_PRESERVED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ELG_TYS_TAC];
    DISCH_TAC];;

(* The list without types: the return with the result 0 and the state at     *)
(* the call                                                                  *)

let S2N_ELG_EXIT0_TAC =
  S2N_PC_TAC [] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 0`)) THEN
  S2N_ELG_RUN_TAC THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_ELG_GHOST_POST_TAC THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC `cc:num` THEN REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN
      BETA_TAC THEN REWRITE_TAC[];
      REWRITE_TAC[s2n_elp_table_gcc13_O2]];
    CONV_TAC WORD_RULE];;

(* A list with types: the loop lemma from the type 0, with the preservation  *)
(* of the constant data in the form of the callee's precondition             *)

let S2N_ELG_LOOP0_ARGS =
  let tbl = ["L",S2N_ELG_L;
             "ra",`returnaddress:int64`; "x19",`x19_init:int64`;
             "x20",`x20_init:int64`; "x21",`x21_init:int64`;
             "x29",`x29_init:int64`] in
  map (fun v -> try assoc (fst(dest_var v)) tbl with Failure _ -> v)
      (fst(strip_forall(concl S2N_ELG_LOOP0)));;

let S2N_ELG_LOOP_ENTRY_TAC =
  S2N_PC_TAC [] THEN
  FIRST_ASSUM(fun th -> if S2N_ELG_IS_DATA_PRES th then
    ASSUME_TAC(REWRITE_RULE[s2n_elg_frame_gcc13_O2; C_ARGUMENTS; C_RETURN;
      SOME_FLAGS; ALLPAIRS; ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
      MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS] th)
    else NO_TAC) THEN
  S2N_ELG_DATA_NOW_TAC `s16:armstate` THEN
  S2N_ERGA_SUB_TAC (S2N_ELG_EXEC, S2N_ELG_LOOP0) S2N_ELG_LOOP0_ARGS 17 THENL
   [W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
    S2N_ELG_GHOST_POST_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `m1:num`; `c1:num`; `e:num`] THEN
    ASM_REWRITE_TAC[];
    W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
    S2N_ELG_GHOST_POST_TAC THEN
    DISJ2_TAC THEN EXISTS_TAC `c2:num` THEN ASM_REWRITE_TAC[]];;

(* The path of a list type below 10 and a parsed that is not NULL            *)

let S2N_ELG_MAIN_PATH_TAC =
  S2N_ELG_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ERGA_SNAP0_TAC THEN
  S2N_ELG_DATA0_TAC THEN S2N_ELG_PRESERVED_TAC THEN
  ARM_STEPS_TAC S2N_ELG_EXEC (1--10) THEN S2N_ELG_LIST_GET_TAC 11 THEN
  ARM_STEPS_TAC S2N_ELG_EXEC (12--14) THEN
  S2N_ELG_DATA_NOW_TAC `s14:armstate` THEN
  S2N_ELG_DATA_FACTS_TAC `s14:armstate` THEN
  ARM_STEPS_TAC S2N_ELG_EXEC (15--16) THEN
  FIRST_ASSUM(fun th -> if concl th = `n < 256` then
    S2N_PC_TAC[MATCH_MP S2N_ELG_CBZ th] else NO_TAC) THEN
  ASM_CASES_TAC `n = 0` THENL
   [S2N_ELG_EXIT0_TAC; S2N_ELG_LOOP_ENTRY_TAC];;

let S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_ELG_MAIN_SETUP_TAC THEN
  ASM_CASES_TAC `parsed:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELG_ERROR_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) = `~(parsed:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `~(val(parsed:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `S2N_EXTENSION_LIST_IDS_COUNT <= val(list_type:int32)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_ELG_ERROR_TAC; S2N_ELG_MAIN_PATH_TAC]);;
