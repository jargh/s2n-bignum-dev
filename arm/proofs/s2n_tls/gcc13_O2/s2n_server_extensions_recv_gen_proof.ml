(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_extensions_recv_gen_spec.ml. The       *)
(* function is s2n_extension_list_recv, whose proof is that of               *)
(* s2n_extension_list_recv_gen_proof.ml, with the call for the               *)
(* supported_versions extension and the choice of the                        *)
(* list between the parse and the processing, so the proof follows it: the   *)
(* lemmas about the decoded extensions, the table that                       *)
(* s2n_extension_list_parse makes, the constant data of a list (a predicate  *)
(* of the state that the frame preserves) and the theorem of                 *)
(* s2n_extension_list_process_gen_spec.ml for that table (S2N_SGR_PROCESS,   *)
(* generalized to the types processed before the list) are copied, with the  *)
(* corollary of the theorem of s2n_extension_process_gen_spec.ml for one     *)
(* call (S2N_SGRP_CALL, from s2n_extension_list_process_gen_proof.ml) and    *)
(* its use for the supported_versions extension (S2N_SGR_SVCALL, for the     *)
(* table that the parse makes).                                              *)
(*                                                                           *)
(* The paths: a NULL stuffer and bytes that are not decoded end after the    *)
(* parse. For decoded extensions es: the error of the supported_versions     *)
(* extension ends after its call; otherwise the handshake fields that        *)
(* s2n_is_hello_retry_message reads are those of the bytes c1 of the         *)
(* connection after the call, the paths split on the message type and, for a *)
(* ServerHello, on the byte of the server protocol version (the B.HI after   *)
(* CMP #33), and the list (1, 3 or 2) is processed, with the result by its   *)
(* sign. The constant data of the three lists are carried over the calls     *)
(* that allocate (S2N_SGR_SUB_DATA_TAC).                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SGR_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_extensions_recv"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory: reads of parts of a region whose bytes    *)
(* are known, words read from bytes, and the bytes of s2n_elp_put_gcc13_O2.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SGRG_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SGRG_READ_WORDS = prove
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

let S2N_SGRG_BYTES_BOUND = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 2 EXP (8 * l)`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_SGRG_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_elp_bytes_gcc13_O2 y p (k + m) =
     s2n_elp_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_elp_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_SGRG_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_elp_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1; MOD_LT]);;

let S2N_SGRG_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_SGRG_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_SGRG_PUT_PARTS = prove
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

let S2N_SGRG_BYTES_PUT = prove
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
  REWRITE_TAC[S2N_SGRG_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_SGRG_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_SGRG_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_SGRG_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_SGRG_PUT_PARTS]]);;

let S2N_SGRG_PUT_BOUND = prove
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
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_SGRG_PUT_PARTS] THEN
  MESON_TAC[]);;

let S2N_SGRG_READ_SPLIT = prove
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
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_SGRG_BYTES_SPLIT]);;

let S2N_SGRG_INDEX = prove
 (`!(t:int16) l.
     (s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l) /\
     (~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; CONJUNCT1 LT] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `t:int16 = h` THEN ASM_REWRITE_TAC[LT_0; LT_SUC; SUC_INJ]);;

let S2N_SGRG_ID = prove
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
  ASM_MESON_TAC[S2N_SGRG_INDEX]);;

let (S2N_SGRG_ARITH_TAC:tactic) =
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

(* The bytes of puts, with the side conditions proved by S2N_SGRG_ARITH_TAC  *)

let S2N_SGRG_BYTES_PUT_TAC =
  let c1,c23 = CONJ_PAIR S2N_SGRG_BYTES_PUT in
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
                [S2N_SGRG_ARITH_TAC;
                 DISCH_THEN(fun th ->
                   REWRITE_TAC[MATCH_MP (SPECL [x;k;l;v;p;m] c1) th])]
    and try2 = SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
                               (mk_binop `(+):num->num->num` k l) p) MP_TAC
               THENL
                [S2N_SGRG_ARITH_TAC;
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

let S2N_SGRG_SPLIT_TAC =
  let rec tac pieces (asl,w) =
    match pieces with
      [] -> ALL_TAC (asl,w)
    | [b,l] ->
        let lt = lhand w in
        let comp = rand(rator lt) in
        let pr = rand(rand comp) in
        let len = rand pr in
        (SUBGOAL_THEN (mk_eq(len,l)) MP_TAC THENL
          [S2N_SGRG_ARITH_TAC; DISCH_THEN SUBST1_TAC]) (asl,w)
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
        let th = SPECL [a; y; b; l; m; s] S2N_SGRG_READ_SPLIT in
        let eq1 = mk_eq(mk_binop `(+):num->num->num` l m, len)
        and eq2 = mk_eq(mk_binop `(+):num->num->num` b l, b') in
        let arith_then tm k =
          if lhs tm = rhs tm then k []
          else SUBGOAL_THEN tm MP_TAC THENL
                [S2N_SGRG_ARITH_TAC; DISCH_THEN(fun th -> k [th])] in
        (arith_then eq1 (fun e1 ->
          arith_then eq2 (fun e2 ->
            MATCH_MP_TAC (REWRITE_RULE(e1 @ e2) th) THEN
            CONJ_TAC THENL [ALL_TAC; tac rest]))) (asl,w) in
  tac;;

let S2N_SGRG_PUT_SAME = prove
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

let S2N_SGRG_READ_BOUND = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v ==> v < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

let S2N_SGRG_PIECE_TAC y =
  EXPAND_TAC y THEN S2N_SGRG_BYTES_PUT_TAC THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  W(fun (asl,w) ->
    let bnds = mapfilter (fun (_,th) -> MATCH_MP S2N_SGRG_READ_BOUND th) asl in
    ASM_SIMP_TAC(MOD_LT :: bnds));;

let S2N_SGRG_BYTES8_TO_1 = prove
 (`!(a:int64) w s. read (memory :> bytes8 a) s = w
                   ==> read (memory :> bytes(a,1)) s = val w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SGRG_READ_WORDS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_SGRG_OR1 = prove
 (`!p:byte. bit 0 p ==> word_or p (word 1) = p`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; DIMINDEX_8] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_SGRG_MARK_FIELDS = prove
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
  FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SGRG_BYTES_PUT)) THEN
         ASM_ARITH_TAC;
         MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SGRG_BYTES_PUT)) THEN
         ASM_ARITH_TAC]);;

let S2N_SGRG_TABLE_FIELDS = prove
 (`!iana pt i e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_pdata_gcc13_O2 pt e /\
     s2n_elp_psize_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_psize_gcc13_O2 pt e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_ptype_gcc13_O2 pt e`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_elp_table_gcc13_O2; S2N_SGRG_MARK_FIELDS]);;

(* ------------------------------------------------------------------------- *)
(* The parts of the table of the parsed extensions (704 bytes) and of the    *)
(* connection: separation facts for a part from those of the whole region,   *)
(* and the facts of the callee about the bytes at s0.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SGRG_PARSED_CONT = prove
 (`!(parsed:int64) k n.
     k + n <= 704
     ==> contained (word_add parsed (word k),n) (parsed,704)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`parsed:int64`; `k:num`; `0`; `n:num`; `704`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_SGRG_PARSED_SUB = prove
 (`!(parsed:int64) k n (x:int64#num).
     k + n <= 704 /\ nonoverlapping x (parsed,704)
     ==> nonoverlapping (word_add parsed (word k),n) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(parsed:int64,704)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_SGRG_PARSED_CONT THEN ASM_REWRITE_TAC[]);;

let S2N_SGRG_PARSED_SUB0 = prove
 (`!(parsed:int64) n (x:int64#num).
     n <= 704 /\ nonoverlapping x (parsed,704)
     ==> nonoverlapping (parsed,n) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`parsed:int64`; `0`; `n:num`; `x:int64#num`]
    S2N_SGRG_PARSED_SUB) THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES]; REWRITE_TAC[]]);;

(* The part (k,n) of the table (the assumption k + n <= 704 is given as a    *)
(* theorem): its separation from everything that the whole table is          *)
(* separate from, in both orientations, and from the regions of the          *)
(* allocator                                                                 *)

let S2N_SGRG_PART_FACTS_TAC (side:thm) k n =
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
          MATCH_MP S2N_SGRG_PARSED_SUB (CONJ side th')
      | _ -> failwith "no") asl in
    let facts = facts @
      map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) facts in
    MAP_EVERY ASSUME_TAC facts THEN
    SUBGOAL_THEN
     (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,part)),
        `regions:(int64#num)list`)) ASSUME_TAC THENL
     [S2N_ERGA_ALLC_TAC `parsed:int64` `704` THEN CONJ_TAC THENL
       [MATCH_MP_TAC S2N_SGRG_PARSED_CONT THEN ACCEPT_TAC side;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* The part (parsed,n) of the table, from its first byte                     *)

let S2N_SGRG_PART0_FACTS_TAC (side:thm) n =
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
          MATCH_MP S2N_SGRG_PARSED_SUB0 (CONJ side th')
      | _ -> failwith "no") asl in
    let facts = facts @
      map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) facts in
    MAP_EVERY ASSUME_TAC facts THEN
    SUBGOAL_THEN
     (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,part)),
        `regions:(int64#num)list`)) ASSUME_TAC THENL
     [S2N_ERGA_ALLC_TAC `parsed:int64` `704` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`parsed:int64`; `0`; n] S2N_SGRG_PARSED_CONT) THEN
        REWRITE_TAC[WORD_ADD_0] THEN
        ANTS_TAC THENL [REWRITE_TAC[ADD_CLAUSES] THEN ACCEPT_TAC side;
                        REWRITE_TAC[]];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* A part of the connection, inside its 4280 bytes                           *)

let S2N_SGRG_CONN_CONT = prove
 (`!(conn:int64) k n. k + n <= 4280
     ==> contained (word_add conn (word k),n) (conn,4280)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `k:num`; `0`; `n:num`; `4280`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_SGRG_CONN_PIECES = prove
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
         MATCH_MP_TAC S2N_SGRG_CONN_CONT THEN ARITH_TAC]);;

let S2N_SGRG_PART_PIECES_INS = prove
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

let S2N_SGRG_TP = prove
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
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_SGRG_PART_PIECES_INS THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_SGRG_CONN_PIECES THEN
    MATCH_MP_TAC S2N_SGRG_PARSED_SUB THEN ASM_REWRITE_TAC[] THEN
    S2N_ERGA_FLIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_SGRG_READ_BYTES_ALT = prove
 (`!(a:int64) n X s.
     read (memory :> bytes(a,n)) s = X
     ==> (!k m. k + m <= n
                ==> read (memory :> bytes(word_add a (word k),m)) s =
                    s2n_elp_bytes_gcc13_O2 X k m) /\
         (!m. m <= n
              ==> read (memory :> bytes(a,m)) s =
                  s2n_elp_bytes_gcc13_O2 X 0 m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC S2N_SGRG_READ_BYTES THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`a:int64`; `n:num`; `X:num`; `0`; `m:num`; `s:armstate`]
      S2N_SGRG_READ_BYTES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0]]);;

let S2N_SGRG_PIECE_FACT_TAC =
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP S2N_SGRG_READ_BYTES_ALT th in
    FIRST [MATCH_MP_TAC (CONJUNCT1 th'); MATCH_MP_TAC (CONJUNCT2 th')]) THEN
  S2N_SGRG_ARITH_TAC;;

let s2n_sgrg_fits_gcc13_O2 = new_definition
 `s2n_sgrg_fits_gcc13_O2 (x:num) (n:num) <=> x < 2 EXP (8 * n)`;;

let S2N_SGRG_READ_FITS = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v
                     ==> s2n_sgrg_fits_gcc13_O2 v n`,
  REWRITE_TAC[s2n_sgrg_fits_gcc13_O2; S2N_SGRG_READ_BOUND]);;

let S2N_SGRG_TP_TAC (side:thm) k n =
  FIRST_ASSUM(fun ifth ->
    if is_cond(concl ifth) then
      MP_TAC(SPECL [`ins:bool`; `parsed:int64`; `conn:int64`; k; n]
                   S2N_SGRG_TP) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [ACCEPT_TAC side; ACCEPT_TAC ifth];
                      ALL_TAC] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC
          (l @ map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) l))
    else NO_TAC);;

let S2N_SGRG_TP0_TAC (side:thm) n =
  FIRST_ASSUM(fun ifth ->
    if is_cond(concl ifth) then
      MP_TAC(REWRITE_RULE[WORD_ADD_0]
        (SPECL [`ins:bool`; `parsed:int64`; `conn:int64`; `0`; n]
               S2N_SGRG_TP)) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC[ADD_CLAUSES] THEN
                                      ACCEPT_TAC side; ACCEPT_TAC ifth];
                      ALL_TAC] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC
          (l @ map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) l))
    else NO_TAC);;

let S2N_SGRG_GHOST_POST_TAC =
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

let S2N_SGRG_ADDR = prove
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

let S2N_SGRP_CALL_STMT =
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

let S2N_SGRG_CALL_SETUP_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_SGRG_ID]; ALL_TAC] THEN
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

let S2N_SGRG_CALL_FACTS_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_ERGA_SNAP0_TAC THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = v &&
       can (find_term ((=) `memory`)) (concl th)
    then ASSUME_TAC(MATCH_MP S2N_SGRG_READ_FITS th) else NO_TAC))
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
    REWRITE_TAC[S2N_SGRG_READ_WORDS; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN TRY AP_TERM_TAC THEN S2N_SGRG_PIECE_FACT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(parsed,32 * e + 28)) s0 =
    s2n_elp_bytes_gcc13_O2 t 0 (32 * e + 28) /\
    read (memory :> bytes(word_add parsed (word((32 * e + 28) + 1)),
                          704 - ((32 * e + 28) + 1))) s0 =
    s2n_elp_bytes_gcc13_O2 t ((32 * e + 28) + 1) (704 - ((32 * e + 28) + 1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN S2N_SGRG_PIECE_FACT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `32 * e + 32 <= 704` ASSUME_TAC THENL
   [UNDISCH_TAC `e < 21` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `32 * e + 28 <= 704` ASSUME_TAC THENL
   [UNDISCH_TAC `e < 21` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((32 * e + 28) + 1) + (704 - ((32 * e + 28) + 1)) <= 704`
  ASSUME_TAC THENL [UNDISCH_TAC `e < 21` THEN ARITH_TAC; ALL_TAC] THEN
  S2N_SGRG_PART_FACTS_TAC (ASSUME `32 * e + 32 <= 704`) `32 * e` `32` THEN
  S2N_SGRG_TP_TAC (ASSUME `32 * e + 32 <= 704`) `32 * e` `32` THEN
  S2N_SGRG_PART0_FACTS_TAC (ASSUME `32 * e + 28 <= 704`) `32 * e + 28` THEN
  S2N_SGRG_TP0_TAC (ASSUME `32 * e + 28 <= 704`) `32 * e + 28` THEN
  S2N_SGRG_PART_FACTS_TAC
   (ASSUME `((32 * e + 28) + 1) + (704 - ((32 * e + 28) + 1)) <= 704`)
   `(32 * e + 28) + 1` `704 - ((32 * e + 28) + 1)` THEN
  S2N_SGRG_TP_TAC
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
    then REWRITE_RULE[S2N_SGRG_ADDR] th else th);;

let S2N_SGRG_CALL_CALL_TAC =
  S2N_ERGA_SUB_TAC
   (S2N_SGR_EXEC,S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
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

let S2N_SGRG_CALL_OK_TAC =
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),c),_) ->
            c = `memory :> bytes8 (word_add parsed (word (32 * e + 28)))`
        | _ -> false)
     then (let th1 = MATCH_MP S2N_SGRG_BYTES8_TO_1 th in
           ASSUME_TAC th1 THEN ASSUME_TAC(MATCH_MP S2N_SGRG_READ_BOUND th1))
     else NO_TAC) THEN
  SUBGOAL_THEN `read (memory :> bytes(parsed,704)) s1 =
                s2n_elp_mark_gcc13_O2 t e` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elp_mark_gcc13_O2] THEN
    FIRST_ASSUM(fun th -> if concl th = `s2n_elp_pproc_gcc13_O2 t e = pproc`
                          then REWRITE_TAC[th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_ERGA_SPLICE THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM s2n_sgrg_fits_gcc13_O2];
      S2N_SGRG_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_SGRG_GHOST_POST_TAC THEN
  DISJ1_TAC THEN EXISTS_TAC `c1:num` THEN
  REWRITE_TAC[s2n_elg_stept_gcc13_O2] THEN ASM_REWRITE_TAC[];;

let S2N_SGRG_CALL_ERR_TAC =
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_SGRG_GHOST_POST_TAC THEN
  DISJ2_TAC THEN EXISTS_TAC `e':num` THEN
  REWRITE_TAC[s2n_elg_errort_gcc13_O2] THEN ASM_REWRITE_TAC[];;

let S2N_SGRP_CALL = prove
 (S2N_SGRP_CALL_STMT,
  S2N_SGRG_CALL_SETUP_TAC THEN S2N_SGRG_CALL_FACTS_TAC THEN
  S2N_SGRG_CALL_CALL_TAC THENL
   [S2N_SGRG_CALL_OK_TAC; S2N_SGRG_CALL_ERR_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory (as in                                     *)
(* s2n_extension_list_process_proof.ml): the reads of parts of a region and  *)
(* the bytes of s2n_elp_put_gcc13_O2, the ids of the supported types, and    *)
(* the fields of the entries of the table after the first i calls.           *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SGR_READ_WORDS = prove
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

let S2N_SGR_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_SGR_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_SGR_PUT_PARTS = prove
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

let S2N_SGR_BYTES_PUT = prove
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
  REWRITE_TAC[S2N_SGR_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_SGR_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_SGR_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_SGR_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_SGR_PUT_PARTS]]);;

let S2N_SGR_INDEX = prove
 (`!(t:int16) l.
     (s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l) /\
     (MEM t l ==> EL (s2n_extension_index_gcc13_O2 t l) l = t) /\
     (~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l) /\
     (!k. PAIRWISE (\x y. ~(x = y)) l /\ k < LENGTH l /\ EL k l = t
          ==> s2n_extension_index_gcc13_O2 t l = k)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; CONJUNCT1 LT] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `t:int16 = h` THEN ASM_REWRITE_TAC[LT_0; EL; HD; LT_SUC] THEN
  REWRITE_TAC[TL; SUC_INJ] THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; PAIRWISE; LT_SUC; NOT_SUC] THEN
  ASM_MESON_TAC[ALL_MEM; MEM_EL]);;

let S2N_SGR_SUPPORTED_DISTINCT = prove
 (`PAIRWISE (\x y. ~(x = y)) s2n_supported_extensions_gcc13_O2`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_SGR_LENGTH_SUPPORTED = prove
 (`LENGTH s2n_supported_extensions_gcc13_O2 = 21`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let S2N_SGR_ID = prove
 (`(!t. s2n_extension_id_gcc13_O2 t < 21 <=>
        MEM t s2n_supported_extensions_gcc13_O2) /\
   (!t. s2n_extension_id_gcc13_O2 t <= 21) /\
   (!t. MEM t s2n_supported_extensions_gcc13_O2
        ==> EL (s2n_extension_id_gcc13_O2 t)
               s2n_supported_extensions_gcc13_O2 = t) /\
   (!t. ~MEM t s2n_supported_extensions_gcc13_O2
        ==> s2n_extension_id_gcc13_O2 t = 21) /\
   (!k t. k < 21 /\ EL k s2n_supported_extensions_gcc13_O2 = t
          ==> s2n_extension_id_gcc13_O2 t = k) /\
   (!t t'. MEM t s2n_supported_extensions_gcc13_O2
           ==> (s2n_extension_id_gcc13_O2 t' = s2n_extension_id_gcc13_O2 t <=>
                t' = t))`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(GEN `t:int16` (SPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_SGR_INDEX)) THEN
  REWRITE_TAC[S2N_SGR_LENGTH_SUPPORTED; S2N_SGR_SUPPORTED_DISTINCT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!t. s2n_extension_index_gcc13_O2 t
                     s2n_supported_extensions_gcc13_O2 <= 21`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_CASES_TAC `MEM (t:int16) s2n_supported_extensions_gcc13_O2` THEN
    ASM_MESON_TAC[LT_IMP_LE; LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(DISCH_TAC) THEN TRY(EQ_TAC) THEN ASM_MESON_TAC[LT_REFL]);;

let S2N_SGR_BIT0_OR1 = prove
 (`!x:byte. bit 0 (word_or x (word 1))`,
  REWRITE_TAC[BIT_WORD_OR; DIMINDEX_8; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let S2N_SGR_MARK_FIELDS = prove
 (`!t e e'.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e') e =
     s2n_elp_pdata_gcc13_O2 t e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e') e =
     s2n_elp_ptype_gcc13_O2 t e /\
     s2n_elp_pproc_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e') e =
     (if e = e' then word_or (s2n_elp_pproc_gcc13_O2 t e) (word 1)
      else s2n_elp_pproc_gcc13_O2 t e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_mark_gcc13_O2] THEN
  ABBREV_TAC
   `v = val(word_or (s2n_elp_pproc_gcc13_O2 t e') (word 1):byte)` THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2; s2n_elp_ptype_gcc13_O2] THEN
  CONJ_TAC THENL
   [DISJ_CASES_TAC(ARITH_RULE `e <= e' \/ e' < e:num`) THEN AP_TERM_TAC THEN
    FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SGR_BYTES_PUT)) THEN
           ASM_ARITH_TAC;
           MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SGR_BYTES_PUT)) THEN
           ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISJ_CASES_TAC(ARITH_RULE `e <= e' \/ e' < e:num`) THEN AP_TERM_TAC THEN
    FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SGR_BYTES_PUT)) THEN
           ASM_ARITH_TAC;
           MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SGR_BYTES_PUT)) THEN
           ASM_ARITH_TAC];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [s2n_elp_pproc_gcc13_O2] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_SGR_BYTES_PUT)] THEN
    EXPAND_TAC "v" THEN REWRITE_TAC[ARITH_RULE `8 * 1 = 8`] THEN
    SIMP_TAC[MOD_LT; REWRITE_RULE[DIMINDEX_8] (ISPEC `x:byte` VAL_BOUND);
             WORD_VAL];
    REWRITE_TAC[s2n_elp_pproc_gcc13_O2] THEN AP_TERM_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `e < e' \/ e' < e \/ e = e':num`) THENL
     [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SGR_BYTES_PUT)) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
     [MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SGR_BYTES_PUT)) THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[]]]);;

let S2N_SGR_TABLE_FIELDS = prove
 (`!iana pt i e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_pdata_gcc13_O2 pt e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_ptype_gcc13_O2 pt e /\
     (bit 0 (s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e) <=>
      bit 0 (s2n_elp_pproc_gcc13_O2 pt e) \/
      (?j. j < i /\ s2n_extension_id_gcc13_O2 (iana j) = e))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_elp_table_gcc13_O2; S2N_SGR_MARK_FIELDS; CONJUNCT1 LT]
  THEN X_GEN_TAC `e:num` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[S2N_SGR_BIT0_OR1] THENL
   [MESON_TAC[LT]; ASM_MESON_TAC[LT]]);;

(* ------------------------------------------------------------------------- *)
(* The decoded extensions: lists (as in s2n_extension_list_parse_proof.ml),  *)
(* the data of the extension j at 2 + 4 bytes after the encodings of those   *)
(* before it in the bytes l, the distinct supported types, and the data of   *)
(* a type (s2n_elr_data_gcc13_O2).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) xs ys.
     tls_list e (APPEND xs ys) = APPEND (tls_list e xs) (tls_list e ys)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_SGR_SUB_LIST_SNOC = prove
 (`!(l:A list) i.
     i < LENGTH l ==> SUB_LIST(0,i + 1) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_1]);;

let S2N_SGR_TLS_LIST_EL = prove
 (`!es j.
     j < LENGTH es
     ==> tls_list tls_extension es =
         APPEND (tls_list tls_extension (SUB_LIST(0,j) es))
          (APPEND (tls_extension (EL j es))
            (tls_list tls_extension
              (SUB_LIST(j + 1,LENGTH es - (j + 1)) es)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(ISPECL [`es:tls_exts`; `j + 1`] SUB_LIST_TOPSPLIT)] THEN
  ASM_SIMP_TAC[S2N_SGR_SUB_LIST_SNOC] THEN
  REWRITE_TAC[S2N_SGR_TLS_LIST_APPEND; TLS_LIST_CLAUSES;
              APPEND_NIL; GSYM APPEND_ASSOC]);;

let S2N_SGR_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_SGR_SUB_LIST_MID = prove
 (`!(p:A list) x q k m.
     LENGTH p = k /\ LENGTH x = m
     ==> SUB_LIST(k,m) (APPEND p (APPEND x q)) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A list`; `APPEND x (q:A list)`; `0`; `m:num`]
    S2N_SGR_SUB_LIST_APPEND_RIGHT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]);;

let S2N_SGR_EXTENSION = prove
 (`!e. tls_extension e =
       APPEND (tls_u16 (FST e))
        (APPEND (tls_uint 2 (LENGTH(SND e))) (SND e))`,
  REWRITE_TAC[FORALL_PAIR_THM; tls_extension; tls_vector]);;

let S2N_SGR_DECODE = prove
 (`!l es r.
     s2n_get_extension_list_gcc13_O2 l = SOME(es,r)
     ==> s2n_extensions_distinct_gcc13_O2 es /\
         (LENGTH l < 2 ==> es = []) /\
         (!j. j < LENGTH es
              ==> 2 + LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4 +
                  LENGTH(SND(EL j es)) <= LENGTH l /\
                  SUB_LIST(2 + LENGTH(tls_list tls_extension
                                       (SUB_LIST(0,j) es)) + 4,
                           LENGTH(SND(EL j es))) l =
                  SND(EL j es))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_get_extension_list_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      rand(concl th) = `es:tls_exts`)) THEN
    REWRITE_TAC[LENGTH; CONJUNCT1 LT; s2n_extensions_distinct_gcc13_O2;
                MAP; FILTER; PAIRWISE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TLS_BIND_EQ_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:tls_exts` (X_CHOOSE_THEN `r0:byte list`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`0`; `l:byte list`; `es:tls_exts`; `r:byte list`]
   (REWRITE_RULE[tls_decodes]
     (MATCH_MP TLS_DECODES_GET_EXTENSIONS
       (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tls_extensions; tls_vector] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
   (BINOP_CONV o ONCE_DEPTH_CONV o RAND_CONV o RAND_CONV)
   [MATCH_MP S2N_SGR_TLS_LIST_EL th]) THEN
  REWRITE_TAC[S2N_SGR_EXTENSION; GSYM APPEND_ASSOC] THEN
  ABBREV_TAC `P = tls_list tls_extension (SUB_LIST(0,j) es)` THEN
  ABBREV_TAC `U = tls_uint 2 (LENGTH(tls_list tls_extension es))` THEN
  ABBREV_TAC `T2 = tls_u16 (FST(EL j es:tls_ext))` THEN
  ABBREV_TAC `L2 = tls_uint 2 (LENGTH(SND(EL j es:tls_ext)))` THEN
  ABBREV_TAC `d = SND(EL j es:tls_ext)` THEN
  ABBREV_TAC `Q = tls_list tls_extension
    (SUB_LIST(j + 1,LENGTH es - (j + 1)) es)` THEN
  SUBGOAL_THEN `LENGTH(U:byte list) = 2 /\ LENGTH(T2:byte list) = 2 /\
                LENGTH(L2:byte list) = 2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "T2"; "L2"] THEN
    REWRITE_TAC[LENGTH_TLS_UINT; LENGTH_TLS_U16];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `APPEND (U:byte list) (APPEND P (APPEND T2 (APPEND L2 (APPEND d
      (APPEND Q r))))) =
    APPEND (APPEND U (APPEND P (APPEND T2 L2))) (APPEND d (APPEND Q r))`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM APPEND_ASSOC]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_SGR_SUB_LIST_MID THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC]);;

let S2N_SGR_DISTINCT_EL = prove
 (`!es j k.
     s2n_extensions_distinct_gcc13_O2 es /\ k < j /\ j < LENGTH es /\
     MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2
     ==> ~(FST(EL k es) = FST(EL j es))`,
  REWRITE_TAC[s2n_extensions_distinct_gcc13_O2] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC; MAP; FILTER] THENL
   [COND_CASES_TAC THENL
     [REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN
      STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `FST(EL j (t:tls_exts))` o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[MEM_FILTER; MEM_MAP] THEN
      EXISTS_TAC `EL j (t:tls_exts)` THEN ASM_SIMP_TAC[MEM_EL];
      ASM_MESON_TAC[]];
    COND_CASES_TAC THEN REWRITE_TAC[PAIRWISE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `k:num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_SGR_DATA_NONE = prove
 (`!t es. ~MEM t (MAP FST es) ==> s2n_elr_data_gcc13_O2 t es = []`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_elr_data_gcc13_O2; MAP; MEM] THEN
  ASM_MESON_TAC[]);;

let S2N_SGR_DATA_EL = prove
 (`!es j. j < LENGTH es /\ (!k. k < j ==> ~(FST(EL k es) = FST(EL j es)))
          ==> s2n_elr_data_gcc13_O2 (FST(EL j es)) es = SND(EL j es)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; s2n_elr_data_gcc13_O2; LT_SUC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; EL; HD] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN
  ASM_REWRITE_TAC[LT_SUC; EL; TL]);;

(* ------------------------------------------------------------------------- *)
(* The entries of the table that s2n_extension_list_parse makes, from its    *)
(* statement.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_PT_FIELDS = prove
 (`!(list:int64) pt s e.
     read (memory :> bytes(list,704)) s = pt /\ e < 21
     ==> s2n_elp_pdata_gcc13_O2 pt e =
         read (memory :> bytes64(word_add list (word(32 * e)))) s /\
         s2n_elp_psize_gcc13_O2 pt e =
         read (memory :> bytes32
                (word_add (word_add list (word(32 * e))) (word 8))) s /\
         s2n_elp_ptype_gcc13_O2 pt e =
         read (memory :> bytes16
                (word_add (word_add list (word(32 * e))) (word 24))) s /\
         s2n_elp_pproc_gcc13_O2 pt e =
         read (memory :> bytes8
                (word_add (word_add list (word(32 * e))) (word 28))) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2; s2n_elp_psize_gcc13_O2;
              s2n_elp_ptype_gcc13_O2; s2n_elp_pproc_gcc13_O2;
              S2N_SGR_READ_WORDS; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_SGR_READ_BYTES THEN EXISTS_TAC `704` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_SGR_ZERO_BYTES = prove
 (`!(list:int64) pt s e k m.
     read (memory :> bytes(list,704)) s = pt /\ e < 21 /\ k + m <= 32 /\
     read (memory :> bytes(word_add list (word(32 * e)),32)) s = 0
     ==> s2n_elp_bytes_gcc13_O2 pt (32 * e + k) m = 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add list (word(32 * e + k)),m)) s =
    s2n_elp_bytes_gcc13_O2 pt (32 * e + k) m`
   (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC S2N_SGR_READ_BYTES THEN EXISTS_TAC `704` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN
  MP_TAC(SPECL [`word_add list (word(32 * e)):int64`; `32`; `0`; `k:num`;
                `m:num`; `s:armstate`] S2N_SGR_READ_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_0; MOD_0]);;

let S2N_SGR_ZERO_ENTRY = prove
 (`!(list:int64) pt s e.
     read (memory :> bytes(list,704)) s = pt /\ e < 21 /\
     read (memory :> bytes(word_add list (word(32 * e)),32)) s = 0
     ==> s2n_elp_pdata_gcc13_O2 pt e = word 0 /\
         s2n_elp_psize_gcc13_O2 pt e = word 0 /\
         s2n_elp_pproc_gcc13_O2 pt e = word 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2; s2n_elp_psize_gcc13_O2;
              s2n_elp_pproc_gcc13_O2] THEN
  MP_TAC(SPECL [`list:int64`; `pt:num`; `s:armstate`; `e:num`]
    S2N_SGR_ZERO_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun (k,m) -> MP_TAC(SPECL [k;m] th))
    [`0`,`8`; `8`,`4`; `28`,`1`]) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SGR_PARSED_EXTENSION = prove
 (`!p data e w s.
     s2n_parsed_extension_gcc13_O2 p data e w s <=>
     read (memory :> bytes64 p) s = data /\
     read (memory :> bytes32(word_add p (word 8))) s = word(LENGTH(SND e)) /\
     read (memory :> bytes32(word_add p (word 12))) s = word 0 /\
     ~bit 0 (read (memory :> bytes8(word_add p (word 16))) s) /\
     read (memory :> bytes16(word_add p (word 24))) s = FST e /\
     read (memory :> bytes16(word_add p (word 26))) s = word w /\
     read (memory :> bytes8(word_add p (word 28))) s = word 0`,
  REWRITE_TAC[FORALL_PAIR_THM; s2n_parsed_extension_gcc13_O2]);;

let S2N_SGR_VAL_PTR = prove
 (`!(bdata:int64) (rc:int32) k m n.
     val bdata + n < 2 EXP 64 /\ val rc + k + m <= n
     ==> val(word_add (word_add bdata (word(val rc))) (word k)) =
         val bdata + val rc + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(val(rc:int32) + k) MOD 2 EXP 64 = val rc + k` SUBST1_TAC
  THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_ASSOC] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SGR_FIELDS = prove
 (`!list bdata bsize rc wc l es r pt s.
     s2n_get_extension_list_gcc13_O2 l = SOME(es,r) /\
     ~(bdata = word 0) /\ val(rc:int32) <= val(wc:int32) /\
     val wc <= val(bsize:int32) /\
     val bdata + val bsize < 2 EXP 64 /\ LENGTH l = val wc - val rc /\
     s2n_parsed_extensions_list_gcc13_O2 list
      (word_add bdata (word(val rc + (if LENGTH l < 2 then 0 else 2))))
      es s /\
     read (memory :> bytes(list,704)) s = pt
     ==> !t. MEM t s2n_supported_extensions_gcc13_O2
             ==> ~bit 0 (s2n_elp_pproc_gcc13_O2 pt
                          (s2n_extension_id_gcc13_O2 t)) /\
                 (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
                  word 0 <=> ~MEM t (MAP FST es)) /\
                 (MEM t (MAP FST es)
                  ==> s2n_elp_ptype_gcc13_O2 pt
                       (s2n_extension_id_gcc13_O2 t) = t /\
                      ?k. s2n_elp_pdata_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2 t) =
                          word_add (word_add bdata (word(val rc))) (word k) /\
                          val(s2n_elp_psize_gcc13_O2 pt
                               (s2n_extension_id_gcc13_O2 t)) =
                          LENGTH(s2n_elr_data_gcc13_O2 t es) /\
                          k + LENGTH(s2n_elr_data_gcc13_O2 t es) <= LENGTH l /\
                          SUB_LIST(k,LENGTH(s2n_elr_data_gcc13_O2 t es)) l =
                          s2n_elr_data_gcc13_O2 t es) /\
                 (~MEM t (MAP FST es)
                  ==> val(s2n_elp_psize_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2 t)) = 0 /\
                      s2n_elr_data_gcc13_O2 t es = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:int16` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SGR_DECODE) THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 t < 21` ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_SGR_ID]; ALL_TAC] THEN
  MP_TAC(SPECL [`list:int64`; `pt:num`; `s:armstate`;
                `s2n_extension_id_gcc13_O2 t`] S2N_SGR_PT_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    REWRITE_RULE[s2n_parsed_extensions_list_gcc13_O2] o
    check (fun th -> can (find_term (fun u -> is_const u &&
      fst(dest_const u) = "s2n_parsed_extensions_list_gcc13_O2"))
      (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rcvd")
    (CONJUNCTS_THEN2 (LABEL_TAC "zero") (K ALL_TAC))) THEN
  ASM_CASES_TAC `MEM (t:int16) (MAP FST (es:tls_exts))` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Received: the extension j of es *)
    FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[MEM_MAP; ISPEC `es:tls_exts` MEM_EXISTS_EL] o
      check (fun th -> concl th = `MEM (t:int16) (MAP FST (es:tls_exts))`))
    THEN
    DISCH_THEN(X_CHOOSE_THEN `x:tls_ext` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `x:tls_ext = EL j es`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `t:int16 = FST(EL j (es:tls_exts))`)) THEN
    SUBGOAL_THEN `~(LENGTH(l:byte list) < 2)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `j < LENGTH(es:tls_exts)` THEN ASM_SIMP_TAC[LENGTH] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "rcvd" (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[S2N_SGR_PARSED_EXTENSION] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[BIT_WORD_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `SUB_LIST:num#num->byte list->byte list`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `s2n_elr_data_gcc13_O2 (FST(EL j es)) es = SND(EL j (es:tls_exts))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_SGR_DATA_EL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC S2N_SGR_DISTINCT_EL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `k = 2 + LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4` THEN
    ABBREV_TAC `d = SND(EL j (es:tls_exts))` THEN
    SUBGOAL_THEN
     `word_add (word_add bdata (word(val(rc:int32) + 2)))
       (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4)) =
      word_add (word_add bdata (word(val rc))) (word k):int64`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_ASSOC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `LENGTH(d:byte list) < 2 EXP 32` ASSUME_TAC THENL
     [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN
      MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `k:num`;
                    `LENGTH(d:byte list)`; `val(bsize:int32)`]
        S2N_SGR_VAL_PTR) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
      REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC;
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    (* Not received: the entry of the id is zeros *)
    REMOVE_THEN "zero" (MP_TAC o SPEC `s2n_extension_id_gcc13_O2 t`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`t:int16`; `FST(EL j (es:tls_exts))`]
        (last(CONJUNCTS S2N_SGR_ID))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~MEM (t:int16) (MAP FST (es:tls_exts))` THEN
      REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `EL j (es:tls_exts)` THEN
      ASM_SIMP_TAC[MEM_EL];
      DISCH_TAC] THEN
    MP_TAC(SPECL [`list:int64`; `pt:num`; `s:armstate`;
                  `s2n_extension_id_gcc13_O2 t`] S2N_SGR_ZERO_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[S2N_SGR_DATA_NONE; BIT_WORD_0; VAL_WORD_0]]);;

(* ------------------------------------------------------------------------- *)
(* Byte lists and regions inside the bytes of the stuffer.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist;
              READ_MEMORY_BYTES_TRIVIAL]);;

let S2N_SGR_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SGR_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_SGR_SPLIT3 = prove
 (`!(l:A list) k m.
     k + m <= LENGTH l
     ==> l = APPEND (SUB_LIST(0,k) l)
                    (APPEND (SUB_LIST(k,m) l)
                            (SUB_LIST(k + m,LENGTH l - (k + m)) l))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUB_LIST_LENGTH] THEN
  SUBGOAL_THEN `LENGTH(l:A list) = k + (m + (LENGTH l - (k + m)))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES]);;

let S2N_SGR_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SGR_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_SGR_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l1 = SUB_LIST(0,k) (l:byte list)` THEN
  ABBREV_TAC `l2 = SUB_LIST(k,m) (l:byte list)` THEN
  ABBREV_TAC `l3 = SUB_LIST(k + m,n - (k + m)) (l:byte list)` THEN
  SUBGOAL_THEN
   `LENGTH(l1:byte list) = k /\ LENGTH(l2:byte list) = m /\
    LENGTH(l3:byte list) = n - (k + m)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "l2"; "l3"] THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (a,n)) s = (l:byte list)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `n = LENGTH(l1:byte list) + LENGTH(APPEND l2 (l3:byte list))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_SGR_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_SGR_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_SGR_NONOVERLAPPING_SUB = prove
 (`!(a:int64) n k p b m.
     nonoverlapping (a,n) (b,m) /\ k + p <= n
     ==> nonoverlapping (word_add a (word k),p) (b,m)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k + i:num`; `j:num`] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_SGR_NONOVERLAPPING_0 = prove
 (`!(a:int64) b m. nonoverlapping (a,0) (b,m)`,
  REWRITE_TAC[NONOVERLAPPING; CONJUNCT1 LT]);;

let S2N_SGR_DATA_REGION = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32) (wc:int32) (X:int64) m.
     nonoverlapping (bdata,val bsize) (X,m) /\
     val rc <= val wc /\ val wc <= val bsize
     ==> nonoverlapping (word_add bdata (word(val rc)),val wc - val rc) (X,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_SGR_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `val(bsize:int32)` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Reads over the owned regions, and the frame as a sequence of writes.      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The constant data are preserved by the frame of the loop.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

(* Reads over the owned regions                                              *)

let S2N_SGR_MAP_READ = prove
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

let S2N_SGR_LEFT_ASSOC_CONV =
  REPEATC(GEN_REWRITE_CONV I [SEQ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The call for one type in terms of the state of its entry, and the list:   *)
(* for a table whose entries of the supported types are processed for the    *)
(* types pre, and have data and their type for the types of es, the          *)
(* relations of s2n_extension_list_process_gen_spec.ml (for a table outside  *)
(* the connection) are those of s2n_extension_list_recv_gen_spec.ml.         *)
(* ------------------------------------------------------------------------- *)

let s2n_sgr_table_ok_gcc13_O2 = new_definition
 `s2n_sgr_table_ok_gcc13_O2 (pre:int16 list) (es:tls_exts) (pt:num) <=>
    !t. MEM t s2n_supported_extensions_gcc13_O2
        ==> ((bit 0 (s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t))
              <=> MEM t pre) /\
             (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
              word 0 <=> ~MEM t (MAP FST es)) /\
             (MEM t (MAP FST es)
              ==> s2n_elp_ptype_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
                  t))`;;

let S2N_SGR_BIT0_IF = prove
 (`!b. bit 0 (if b then word 1:byte else word 0) <=> b`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let S2N_SGR_OK_CONG = prove
 (`!iana resp minv av snt rcv rsp (p1:byte) (p2:byte) wo wl mw' mb R
    recd tyok m m' c c1.
     (bit 0 p1 <=> bit 0 p2) /\ (recd ==> tyok)
     ==> (s2n_epg_ok_gcc13_O2 F iana resp minv av snt rcv rsp p1 wo wl mw' mb
           R recd tyok m m' c c1 <=>
          s2n_epg_ok_gcc13_O2 F iana resp minv av snt rcv rsp p2 wo wl mw' mb
           R recd T m m' c c1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_epg_ok_gcc13_O2; s2n_epg_flag_gcc13_O2] THEN
  ASM_CASES_TAC `bit 0 (p2:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `recd:bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_SGR_ERR_CONG = prove
 (`!iana resp minv av snt (p1:byte) (p2:byte) merr mb E recd tyok m m' e.
     (bit 0 p1 <=> bit 0 p2) /\ (recd ==> tyok)
     ==> (s2n_epg_err_gcc13_O2 iana resp minv av snt p1 merr mb E recd tyok
           m m' e <=>
          s2n_epg_err_gcc13_O2 iana resp minv av snt p2 merr mb E recd T
           m m' e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_epg_err_gcc13_O2] THEN
  ASM_CASES_TAC `bit 0 (p2:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `recd:bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* The facts of the entry of the type i in the table after the first i calls *)

let S2N_SGR_ENTRY = prove
 (`!pre es iana pt i.
     s2n_sgr_table_ok_gcc13_O2 pre es pt /\
     MEM (iana i) s2n_supported_extensions_gcc13_O2
     ==> (bit 0 (s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
                  (s2n_extension_id_gcc13_O2 (iana i))) <=>
          s2n_elrg_proc_gcc13_O2 pre iana i) /\
         (~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
             (s2n_extension_id_gcc13_O2 (iana i)) = word 0) <=>
          MEM (iana i) (MAP FST es)) /\
         (MEM (iana i) (MAP FST es)
          ==> s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
               (s2n_extension_id_gcc13_O2 (iana i)) = iana i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_sgr_table_ok_gcc13_O2; s2n_elrg_proc_gcc13_O2;
              S2N_SGR_TABLE_FIELDS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `(iana:num->int16) i`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. s2n_extension_id_gcc13_O2 ((iana:num->int16) j) =
        s2n_extension_id_gcc13_O2 (iana i) <=> iana j = iana i`
   (fun th -> REWRITE_TAC[th]) THEN ASM_MESON_TAC[S2N_SGR_ID]);;

let S2N_SGR_STEP = prove
 (`!pre es iana resp minv wo wl mw' mb R pt i m c m' c1.
     s2n_sgr_table_ok_gcc13_O2 pre es pt /\
     MEM (iana i) s2n_supported_extensions_gcc13_O2
     ==> (s2n_elg_step_gcc13_O2 F iana resp minv wo wl mw' mb R pt i
           m c m' c1 <=>
          s2n_elrg_step_gcc13_O2 pre es iana resp minv wo wl mw' mb R i
           m c m' c1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN MP_TAC(MATCH_MP S2N_SGR_ENTRY th)) THEN
  REWRITE_TAC[s2n_elg_step_gcc13_O2; s2n_elg_stept_gcc13_O2;
              s2n_elrg_step_gcc13_O2] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`(iana:num->int16) i`; `(resp:num->byte) i`; `(minv:num->int16) i`;
    `s2n_elp_av_gcc13_O2 c`;
    `s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_sent 3`;
    `s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_received 3`;
    `s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_responses_received 3`;
    `s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
      (s2n_extension_id_gcc13_O2 ((iana:num->int16) i))`;
    `if s2n_elrg_proc_gcc13_O2 pre iana i then word 1 else word 0:byte`;
    `(wo:num->num) i`; `(wl:num->num) i`; `(mw':num->num->num) i c`;
    `(mb:num->num->bool) i c`;
    `(R:num->num->num->num->num->bool) i c`;
    `MEM ((iana:num->int16) i) (MAP FST (es:tls_exts))`;
    `s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
      (s2n_extension_id_gcc13_O2 ((iana:num->int16) i)) = iana i`;
    `m:num`; `m':num`; `c:num`; `c1:num`] S2N_SGR_OK_CONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_SGR_BIT0_IF];
    ASM_REWRITE_TAC[]]);;

let S2N_SGR_ERR = prove
 (`!pre es iana resp minv merr mb E pt i m c m' e.
     s2n_sgr_table_ok_gcc13_O2 pre es pt /\
     MEM (iana i) s2n_supported_extensions_gcc13_O2
     ==> (s2n_elg_error_gcc13_O2 iana resp minv merr mb E pt i m c m' e <=>
          s2n_elrg_error_gcc13_O2 pre es iana resp minv merr mb E i
           m c m' e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN MP_TAC(MATCH_MP S2N_SGR_ENTRY th)) THEN
  REWRITE_TAC[s2n_elg_error_gcc13_O2; s2n_elg_errort_gcc13_O2;
              s2n_elrg_error_gcc13_O2] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`(iana:num->int16) i`; `(resp:num->byte) i`; `(minv:num->int16) i`;
    `s2n_elp_av_gcc13_O2 c`;
    `s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_sent 3`;
    `s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
      (s2n_extension_id_gcc13_O2 ((iana:num->int16) i))`;
    `if s2n_elrg_proc_gcc13_O2 pre iana i then word 1 else word 0:byte`;
    `(merr:num->num->num) i c`; `(mb:num->num->bool) i c`;
    `(E:num->num->num->num->num->bool) i c`;
    `MEM ((iana:num->int16) i) (MAP FST (es:tls_exts))`;
    `s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
      (s2n_extension_id_gcc13_O2 ((iana:num->int16) i)) = iana i`;
    `m:num`; `m':num`; `e:num`] S2N_SGR_ERR_CONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_SGR_BIT0_IF];
    ASM_REWRITE_TAC[]]);;

let S2N_SGR_REACH = prove
 (`!pre es iana resp minv wo wl mw' mb R pt cc ma.
     s2n_sgr_table_ok_gcc13_O2 pre es pt
     ==> !k. (!j. j < k ==> MEM (iana j) s2n_supported_extensions_gcc13_O2)
             ==> !m c. s2n_elg_reach_gcc13_O2 F iana resp minv wo wl mw' mb
                        R pt cc ma k m c <=>
                       s2n_elrg_reach_gcc13_O2 pre es iana resp minv wo wl mw'
                        mb R cc ma k m c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_elg_reach_gcc13_O2; s2n_elrg_reach_gcc13_O2];
    DISCH_TAC THEN
    SUBGOAL_THEN `!j. j < k ==> MEM ((iana:num->int16) j)
                                    s2n_supported_extensions_gcc13_O2`
     (fun th -> ASSUME_TAC(MATCH_MP (ASSUME
       `(!j. j < k ==> MEM ((iana:num->int16) j)
                                    s2n_supported_extensions_gcc13_O2)
        ==> !m c. s2n_elg_reach_gcc13_O2 F iana resp minv wo wl mw' mb
                        R pt cc ma k m c <=>
                       s2n_elrg_reach_gcc13_O2 pre es iana resp minv wo wl mw'
                        mb R cc ma k m c`) th)) THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `MEM ((iana:num->int16) k) s2n_supported_extensions_gcc13_O2`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2; s2n_elrg_reach_gcc13_O2] THEN
    BETA_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`pre:int16 list`; `es:tls_exts`; `iana:num->int16`;
      `resp:num->byte`; `minv:num->int16`; `wo:num->num`; `wl:num->num`;
      `mw':num->num->num`; `mb:num->num->bool`;
      `R:num->num->num->num->num->bool`; `pt:num`; `k:num`] S2N_SGR_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The constant data that s2n_extension_list_process reads (the entry of the *)
(* list at L, the table of the ids and the types), as a predicate of the     *)
(* state that the frame of the function preserves (as in                     *)
(* s2n_extension_list_process_gen_proof.ml), so that they are carried over   *)
(* the calls of memset and s2n_extension_list_parse.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_sgr_cdata_gcc13_O2 = new_definition
 `s2n_sgr_cdata_gcc13_O2 (pc:num) (list_type:int32) (L:int64) (arr:int64)
     (n:num) (tys:num->int64) (iana:num->int16) (resp:num->byte)
     (minv:num->int16) (recvf:num->int64) (mfn:num->int64) (s:armstate) <=>
    (val list_type < S2N_EXTENSION_LIST_IDS_COUNT
     ==> read (memory :> bytes64 L) s = arr /\
         read (memory :> bytes8(word_add L (word 8))) s = word n) /\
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
                    (word s2n_extension_type__if_missing))) s = mfn j)`;;

let s2n_sgr_frame_gcc13_O2 = new_definition
 `s2n_sgr_frame_gcc13_O2 (stackpointer:int64) (stuffer:int64) (conn:int64)
    (ka:int64) (kl:num) (tlsb:int64) (regions:(int64#num)list) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 66512),66512);
              memory :> bytes(word_add stuffer (word 24),4);
              memory :> bytes(word_add stuffer (word 36),1);
              memory :> bytes(conn,s2n_connection_size);
              memory :> bytes(ka,kl);
              memory :> bytes(tlsb,libs2n_tls_size)] ,,
   MAYCHANGE (MAP (\r. memory :> bytes r) regions)`;;

let S2N_SGR_CDATA_PRESERVED = prove
 (`!pc list_type L arr n tys iana resp minv recvf mfn stackpointer stuffer
    conn ka kl tlsb regions.
     (val list_type < S2N_EXTENSION_LIST_IDS_COUNT
      ==> ALL (nonoverlapping (L,16))
           [word_sub stackpointer (word 66512),66512; stuffer,40;
            conn,s2n_connection_size; ka,kl; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (L,16)) regions) /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 66512),66512; stuffer,40;
          conn,s2n_connection_size; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         regions /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 66512),66512; stuffer,40;
          conn,s2n_connection_size; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n)) regions /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 66512),66512; stuffer,40;
                conn,s2n_connection_size; ka,kl; tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping (tys j,40)) regions)
     ==> !s s'.
           s2n_sgr_cdata_gcc13_O2 pc list_type L arr n tys iana resp minv
            recvf mfn s /\
           s2n_sgr_frame_gcc13_O2 stackpointer stuffer conn ka kl tlsb
            regions s s'
           ==> s2n_sgr_cdata_gcc13_O2 pc list_type L arr n tys iana resp
                minv recvf mfn s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_sgr_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  CONV_TAC(LAND_CONV(RATOR_CONV(RATOR_CONV S2N_SGR_LEFT_ASSOC_CONV))) THEN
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
      fst(dest_const t) = "s2n_sgr_cdata_gcc13_O2")) (concl th))) THEN
  REWRITE_TAC[s2n_sgr_cdata_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `16`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `arr:int64`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `read (memory :> bytes64 L) s1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(el 2 (CONJUNCTS S2N_SGR_MAP_READ)) THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
        ALL_NONOVERLAPPING_TAC;
        EXPAND_TAC "s1" THEN S2N_SGR_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `read (memory :> bytes8(word_add L (word 8))) s1` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SGR_MAP_READ)) THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
        ALL_NONOVERLAPPING_TAC;
        EXPAND_TAC "s1" THEN S2N_SGR_READ_FRAME_TAC THEN
        ASM_REWRITE_TAC[]]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes8
                 (word(pc + data_s2n_extension_ianas_to_ids + i))) s1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SGR_MAP_READ)) THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      ALL_NONOVERLAPPING_TAC;
      EXPAND_TAC "s1" THEN S2N_SGR_READ_FRAME_TAC THEN ASM_SIMP_TAC[]];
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
    ABBREV_TAC `ty = (tys:num->int64) j` THEN
    REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC (subst [`s1:armstate`,`s':armstate`] (lhand w))) THEN
    CONJ_TAC THEN
    TRY(FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SGR_MAP_READ));
               MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SGR_MAP_READ));
               MATCH_MP_TAC(el 2 (CONJUNCTS S2N_SGR_MAP_READ))] THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
        ALL_NONOVERLAPPING_TAC THEN NO_TAC) THEN
    EXPAND_TAC "s1" THEN S2N_SGR_READ_FRAME_TAC THEN ASM_SIMP_TAC[]]);;

let S2N_SGR_GHOST_POST_TAC =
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

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_extension_list_process for the table that              *)
(* s2n_extension_list_parse makes (outside the connection), with the         *)
(* processing in terms of the extensions es, as the statement of             *)
(* s2n_extension_list_recv_gen_spec.ml gives it. The entries of the table    *)
(* are those of the decoding of the bytes l of the stuffer (the fields of    *)
(* S2N_SGR_FIELDS), whose data lie in the region (bdata + rc,wc - rc).       *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_PROCESS_STMT =
 `!pre list_type conn parsed n arr tys iana resp minv recvf mfn wo wl
   (R:num->num->num->num->num->bool) (E:num->num->num->num->num->bool)
   (mb:num->num->bool) (mw':num->num->num) (merr:num->num->num) cc
   bdata rc wc l es pt
   (h:H) (blocks:(int64#num)list) (cont:int64#num->num) ma pc returnaddress
   stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K)
   regions align (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65760 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!i m c. i < n /\
              s2n_elrg_reach_gcc13_O2 pre es iana resp minv wo wl mw' mb R cc
               ma i m c
              ==> (MEM (iana i) (MAP FST es)
                   ==> s2n_extension_recv_recv_gcontract_gcc13_O2 (recvf i)
                        65536 pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl
                        ko regions heap_repr live conn c
                        (s2n_elr_data_gcc13_O2 (iana i) es) (R i c) (E i c)) /\
                  (~(MEM (iana i) (MAP FST es))
                   ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
                        (mfn i) 256 pc tga mmf msf tlsb ea el ev xa xl xv dv
                        conn c (word_add conn (word(wo i))) (wl i)
                        (s2n_elp_bytes_gcc13_O2 c (wo i) (wl i))
                        (mb i c) (mw' i c) (merr i c))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word 65760),65760;
       conn,s2n_connection_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ~(parsed = word 0) /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     nonoverlapping (parsed,s2n_parsed_extensions_list_size)
      (conn,s2n_connection_size) /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size)) regions /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word 65760),65760; tlsb,libs2n_tls_size;
       ea,el; xa,xl; ka,kl] /\
     ALL (nonoverlapping (arr,8 * n))
      [word_sub stackpointer (word 65760),65760; tlsb,libs2n_tls_size;
       ka,kl; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (arr,8 * n)) regions /\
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
              nonoverlapping (tys j,40)
               (word_add bdata (word(val rc)),val wc - val rc)) /\
     ~(bdata = word 0) /\ val bdata + val(wc:int32) < 2 EXP 64 /\
     val(rc:int32) <= val wc /\ LENGTH l = val wc - val rc /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word 65760),65760; tlsb,libs2n_tls_size;
       ea,el; xa,xl; ka,kl; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
      regions /\
     (!t. MEM t s2n_supported_extensions_gcc13_O2
          ==> (bit 0 (s2n_elp_pproc_gcc13_O2 pt
                       (s2n_extension_id_gcc13_O2 t)) <=> MEM t pre) /\
              (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
               word 0 <=> ~MEM t (MAP FST es)) /\
              (MEM t (MAP FST es)
               ==> s2n_elp_ptype_gcc13_O2 pt
                    (s2n_extension_id_gcc13_O2 t) = t /\
                   ?k. s2n_elp_pdata_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2 t) =
                       word_add (word_add bdata (word(val rc))) (word k) /\
                       val(s2n_elp_psize_gcc13_O2 pt
                            (s2n_extension_id_gcc13_O2 t)) =
                       LENGTH(s2n_elr_data_gcc13_O2 t es) /\
                       k + LENGTH(s2n_elr_data_gcc13_O2 t es) <=
                       LENGTH l /\
                       SUB_LIST(k,LENGTH(s2n_elr_data_gcc13_O2 t es)) l =
                       s2n_elr_data_gcc13_O2 t es) /\
              (~MEM t (MAP FST es)
               ==> val(s2n_elp_psize_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2 t)) = 0 /\
                   s2n_elr_data_gcc13_O2 t es = []))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = list_type /\ read X1 s = conn /\
               read X2 s = parsed /\
               s2n_sgr_cdata_gcc13_O2 pc list_type
                (word(pc + data_extension_lists +
                      s2n_extension_type_list_size * val list_type))
                arr n tys iana resp minv recvf mfn s /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(parsed,s2n_parsed_extensions_list_size))
                    s = pt /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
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
               read (memory :> bytes(ka,kl)) s = ma /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko ma /\
                     (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type
                      then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_SAFETY /\ m' = ma
                      else
                        (read X0 s = word 0xffffffff /\
                         (?i m c e.
                            i < n /\
                            s2n_elrg_reach_gcc13_O2 pre es iana resp minv wo
                             wl mw' mb R cc ma i m c /\
                            read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                            word e /\
                            s2n_elrg_error_gcc13_O2 pre es iana resp minv
                             merr mb E i m c m' e) \/
                         read X0 s = word 0 /\
                         (?c1. s2n_elrg_reach_gcc13_O2 pre es iana resp minv
                                wo wl mw' mb R cc ma n m' c1 /\
                               read (memory :> bytes(conn,
                                                     s2n_connection_size))
                                    s = c1)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65760),
                                      65760);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The proof of the corollary: the fields of the table give the contracts    *)
(* and the regions of the data for the table that the theorem of             *)
(* s2n_extension_list_process_gen_spec.ml takes (the processing for the      *)
(* table and for es being the same by S2N_SGR_REACH and S2N_SGR_ERR), and    *)
(* the facts of the data at the state are those of the predicate cdata and   *)
(* of the bytes of the stuffer.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_CONT_SUB = prove
 (`!(a:int64) k p m. k + p <= m
                     ==> contained (word_add a (word k),p) (a,m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `0`; `p:num`; `m:num`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_SGR_ALL_0 = prove
 (`!(a:int64) l. ALL (nonoverlapping (a,0)) l`,
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; S2N_SGR_NONOVERLAPPING_0]);;

let S2N_SGR_FIELDS_TAC =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
     type_of(fst(dest_forall(concl th))) = `:int16`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `(iana:num->int16) j` th)
      (ASSUME `MEM ((iana:num->int16) j) s2n_supported_extensions_gcc13_O2`)))
    else NO_TAC);;

(* The regions of the data of the entry of the type j, inside the bytes of   *)
(* the stuffer (or none)                                                     *)

let S2N_SGR_PERJ_TAC =
  ASM_CASES_TAC `MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `val(word_add (word_add bdata (word(val(rc:int32)))) (word k):int64) =
        val bdata + val rc + k` SUBST1_TAC THENL
       [MATCH_MP_TAC S2N_SGR_VAL_PTR THEN
        MAP_EVERY EXISTS_TAC
         [`LENGTH(s2n_elr_data_gcc13_O2 ((iana:num->int16) j) es)`;
          `val(wc:int32)`] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      REPEAT CONJ_TAC THEN
      FIRST
       [MATCH_MP_TAC S2N_SGR_NONOVERLAPPING_SUB THEN
        EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
        MAP_EVERY EXISTS_TAC [`word_add bdata (word(val(rc:int32))):int64`;
                              `val(wc:int32) - val(rc:int32)`] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC S2N_SGR_CONT_SUB THEN ASM_ARITH_TAC;
          FIRST_ASSUM ACCEPT_TAC]]];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `~MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; S2N_SGR_NONOVERLAPPING_0; VAL_BOUND_64;
                    S2N_SGR_ALL_0]];;

(* The types of the list are supported, and the equivalence of the states    *)
(* that the first k calls can leave, for the table and for es                *)

let S2N_SGR_SUP_FACT_TAC =
  SUBGOAL_THEN `!j. j < n ==> MEM ((iana:num->int16) j)
                                  s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `jj:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `tys:num->int64`)) (concl th)
      && can (find_term ((=) `recvf:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[];
    ALL_TAC];;

let S2N_SGR_SUP_TAC k =
  FIRST_ASSUM(MATCH_MP_TAC o SPEC k o check (fun th ->
    concl th = `!j. j < n ==>
                    MEM ((iana:num->int16) j)
                        s2n_supported_extensions_gcc13_O2`)) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_SGR_REACH_EQ_TAC k =
  MP_TAC(SPECL [`pre:int16 list`; `es:tls_exts`; `iana:num->int16`;
     `resp:num->byte`; `minv:num->int16`; `wo:num->num`; `wl:num->num`;
     `mw':num->num->num`; `mb:num->num->bool`;
     `R:num->num->num->num->num->bool`; `pt:num`; `cc:num`; `ma:num`]
     S2N_SGR_REACH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC k) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      concl th = `!j. j < n ==> MEM ((iana:num->int16) j)
                                    s2n_supported_extensions_gcc13_O2`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    DISCH_TAC];;

(* The two contracts of the callbacks of the type i for the table, from      *)
(* those for the extensions es at the same state                             *)

let S2N_SGR_CONTRACT_PICK n =
  FIRST_ASSUM(fun th ->
    if is_conj(concl th) && can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "s2n_extension_recv_recv_gcontract_gcc13_O2"))
       (concl th)
    then MATCH_MP_TAC(el n (CONJUNCTS th)) else NO_TAC) THEN
  ASM_REWRITE_TAC[];;

let S2N_SGR_CONTRACTS_TAC =
  X_GEN_TAC `i:num` THEN X_GEN_TAC `m:num` THEN X_GEN_TAC `c:num` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th) &&
      can (find_term ((=) `recvf:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  S2N_SGR_REACH_EQ_TAC `i:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_elrg_reach_gcc13_O2")) (concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_elg_reach_gcc13_O2")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `m:num`; `c:num`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) =
      "s2n_extension_recv_recv_gcontract_gcc13_O2")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pre:int16 list`; `es:tls_exts`; `iana:num->int16`;
    `pt:num`; `i:num`] S2N_SGR_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM ((iana:num->int16) i) (MAP FST (es:tls_exts))` THENL
   [SUBGOAL_THEN
     `~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
         (s2n_extension_id_gcc13_O2 ((iana:num->int16) i)) = word 0)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_iff(concl th) &&
        is_neg(lhand(concl th)) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_elp_pdata_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN S2N_SGR_CONTRACT_PICK 0];
    SUBGOAL_THEN
     `s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
       (s2n_extension_id_gcc13_O2 ((iana:num->int16) i)) = word 0`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_iff(concl th) &&
        is_neg(lhand(concl th)) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_elp_pdata_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN S2N_SGR_CONTRACT_PICK 1]];;

(* The theorem of s2n_extension_list_process_gen_spec.ml for the table (not  *)
(* inside the connection) with the data of the entries of the extensions es  *)

let S2N_SGR_INST_TAC =
  MP_TAC(BETA_RULE(SPECL [`list_type:int32`; `conn:int64`;
    `parsed:int64`; `F`; `n:num`; `arr:int64`; `tys:num->int64`;
    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
    `recvf:num->int64`; `mfn:num->int64`; `wo:num->num`; `wl:num->num`;
    `\j. s2n_elr_data_gcc13_O2 ((iana:num->int16) j) es`;
    `R:num->num->num->num->num->bool`; `E:num->num->num->num->num->bool`;
    `mb:num->num->bool`; `mw':num->num->num`; `merr:num->num->num`;
    `cc:num`; `pt:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `ma:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`]
   S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_SGR_TABLE_OK_TAC =
  SUBGOAL_THEN `s2n_sgr_table_ok_gcc13_O2 pre es pt` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_sgr_table_ok_gcc13_O2; MEM] THEN
    X_GEN_TAC `t:int16` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:int16` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:int16`)) THEN
    ASM_REWRITE_TAC[MEM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC];;

(* The facts of the data of the entry of the type j, for the table and the   *)
(* region of the bytes of the stuffer (with its flipped separation from the  *)
(* type)                                                                     *)

let S2N_SGR_PERJ_GOAL_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th) &&
      can (find_term ((=) `recvf:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(MP (SPEC `j:num` th) (ASSUME `j < n`)))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN S2N_SGR_FIELDS_TAC THEN
  FIRST_ASSUM(fun th -> match concl th with
    Comb(Comb(Const("nonoverlapping",_),x),y)
      when x = `tys (j:num):int64,40` &&
           (match y with
              Comb(Comb(Const(",",_),a),_) ->
                a = `word_add bdata (word(val(rc:int32))):int64`
            | _ -> false) ->
      ASSUME_TAC(CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) th)
    | _ -> NO_TAC) THEN
  S2N_SGR_PERJ_TAC;;

(* The precondition: the facts of the data at a state from cdata and from    *)
(* the bytes of the stuffer                                                  *)

let S2N_SGR_PRE_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REWRITE_TAC[s2n_sgr_cdata_gcc13_O2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `arr:int64`)) (concl th))) THEN
    REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
     can (find_term ((=) `tys:num->int64`)) (concl th) &&
     can (find_term ((=) `s:armstate`)) (concl th)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(MP (SPEC `j:num` th) (ASSUME `j < n`)))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM ((iana:num->int16) j) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL [S2N_SGR_SUP_TAC `j:num`; ALL_TAC] THEN
  S2N_SGR_FIELDS_TAC THEN
  ASM_CASES_TAC `MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rand(concl th) = `s2n_elr_data_gcc13_O2 ((iana:num->int16) j) es` &&
      can (find_term ((=) `SUB_LIST:num#num->byte list->byte list`))
          (concl th)
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_SGR_BYTELIST_SUB THEN
    EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `~MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[S2N_SGR_BYTELIST_0]];;

(* The frame: the frame of the theorem for either case of the list type is   *)
(* inside the frame of the corollary                                         *)

let S2N_SGR_FRAME_SUBSUMED_TAC =
  W(fun (asl,w) ->
    S2N_ERGA_ALLOC_SUBSUMED_TAC (S2N_ERGA_FRAME_IDEMPOT_RULE (rand w)));;

let S2N_SGR_FRAME_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `10 <= val(list_type:int32)` THEN ASM_REWRITE_TAC[] THEN
  S2N_SGR_FRAME_SUBSUMED_TAC;;

(* The postcondition: the results of the theorem for the table are those for *)
(* es, by S2N_SGR_REACH and S2N_SGR_ERR                                      *)

let S2N_SGR_POST_TAC =
  REPEAT GEN_TAC THEN BETA_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_cond(concl th) then
    ASSUME_TAC(REWRITE_RULE[ASSUME `~(parsed:int64 = word 0)`] th)
    else NO_TAC) THEN
  ASM_CASES_TAC `10 <= val(list_type:int32)` THENL
   [FIRST_X_ASSUM(fun th -> if is_cond(concl th) then
      ASSUME_TAC(REWRITE_RULE[ASSUME `10 <= val(list_type:int32)`] th)
      else NO_TAC) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> if is_cond(concl th) then
      ASSUME_TAC(REWRITE_RULE[ASSUME `~(10 <= val(list_type:int32))`] th)
      else NO_TAC) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elg_reach_gcc13_O2")) (concl th))) THENL
     [DISJ1_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_elg_reach_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `m:num`; `c:num`; `e:num`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [S2N_SGR_REACH_EQ_TAC `i:num` THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num`]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(SPECL [`pre:int16 list`; `es:tls_exts`; `iana:num->int16`;
        `resp:num->byte`; `minv:num->int16`; `merr:num->num->num`;
        `mb:num->num->bool`; `E:num->num->num->num->num->bool`; `pt:num`;
        `i:num`; `m:num`; `c:num`; `m':num`; `e:num`] S2N_SGR_ERR) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [S2N_SGR_SUP_TAC `i:num`; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_elg_reach_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `c1:num` THEN ASM_REWRITE_TAC[] THEN
      S2N_SGR_REACH_EQ_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`m':num`; `c1:num`]) THEN
      ASM_REWRITE_TAC[]]];;

let S2N_SGR_PROCESS = prove
 (S2N_SGR_PROCESS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  S2N_SGR_TABLE_OK_TAC THEN S2N_SGR_SUP_FACT_TAC THEN
  S2N_SGR_INST_TAC THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [S2N_SGR_CONTRACTS_TAC; S2N_SGR_PERJ_GOAL_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [S2N_SGR_PRE_TAC; S2N_SGR_FRAME_TAC; S2N_SGR_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Regions of the writable data of the library, and the bytes of the         *)
(* stuffer inside its data.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Regions of the writable data of the library: the entry of the list type   *)
(* and the table of the ids are inside the region (pc + libs2n_data,         *)
(* libs2n_data_size), whose separation from the regions that the calls       *)
(* write the statement gives.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_CONT_DATA = prove
 (`!pc x n. 1016080 <= x /\ (x - 1016080) + n <= 205832
            ==> contained (word(pc + x):int64,n)
                          (word(pc + 1016080):int64,205832)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word pc:int64`; `x:num`; `1016080`; `n:num`; `205832`]
    S2N_ERGA_CONTAINED_ADD) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD]]);;

let S2N_SGR_CONT_L = prove
 (`!pc v. v < 10
          ==> contained (word(pc + data_extension_lists +
                              s2n_extension_type_list_size * v):int64,16)
                        (word(pc + libs2n_data):int64,libs2n_data_size)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_SGR_CONT_DATA THEN ASM_ARITH_TAC);;

let S2N_SGR_CONT_IANAS = prove
 (`!pc. contained (word(pc + data_s2n_extension_ianas_to_ids):int64,60)
                  (word(pc + libs2n_data):int64,libs2n_data_size)`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SGR_CONT_DATA THEN ARITH_TAC);;

let S2N_SGR_SHRINK_FACTS_TAC big (cth:thm) =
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

(* ------------------------------------------------------------------------- *)
(* The constant data of the list at a state from those at an earlier one     *)
(* and the frame since (which the frame of the function subsumes).           *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_IS_DATA_PRES th =
  is_forall(concl th) &&
  can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_sgr_cdata_gcc13_O2")) (concl th) &&
  can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_sgr_frame_gcc13_O2")) (concl th);;

let S2N_SGR_IS_DATA th =
  match fst(strip_comb(concl th)) with
    Const("s2n_sgr_cdata_gcc13_O2",_) -> true | _ -> false;;

(* A goal F sb sv for a frame F with the owned regions, from the assumption  *)
(* between the same states, whose frame it subsumes                          *)

let S2N_SGR_FRAME_FROM_TAC sb sv =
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

let S2N_SGR_DATA_FRAME_TAC sb sv =
  FIRST_ASSUM(MATCH_MP_TAC o check S2N_SGR_IS_DATA_PRES) THEN
  EXISTS_TAC sb THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[s2n_sgr_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_SGR_FRAME_FROM_TAC sb sv];;

let S2N_SGR_DATA_NOW_TAC sv =
  W(fun (asl,w) ->
    let sbs = mapfilter (fun (_,th) ->
      if S2N_SGR_IS_DATA th then rand(concl th) else failwith "") asl in
    if mem sv sbs then ALL_TAC else
    let sb = find (fun sb -> exists (fun (_,th) ->
                      is_frame_between sb sv th) asl) sbs in
    let dth = snd(find (fun (_,th) -> S2N_SGR_IS_DATA th) asl) in
    SUBGOAL_THEN (mk_comb(rator(concl dth),sv)) ASSUME_TAC THENL
     [S2N_SGR_DATA_FRAME_TAC sb sv; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the stack of the callee and the table inside the region of *)
(* the function, the bytes of the stuffer inside its data, and the call of   *)
(* the corollary S2N_SGR_PROCESS (with the stack pointer of the callee).     *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_STK_CONT = prove
 (`!x:int64. contained (x,65760) (x,66512)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `0`; `65760`; `66512`] S2N_SGR_CONT_SUB) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]);;

let S2N_SGR_TAB_CONT = prove
 (`!x:int64. contained (word_add x (word 65808),704) (x,66512)`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SGR_CONT_SUB THEN ARITH_TAC);;

let S2N_SGR_WSUBADD = prove
 (`!x:int64. word_sub (word_add x (word 65760)) (word 65760) = x`,
  GEN_TAC THEN CONV_TAC WORD_RULE);;

let S2N_SGR_SP_VAL = prove
 (`!sp:int64. val sp + 66512 < 2 EXP 64
              ==> val(word_add sp (word 65760)) = val sp + 65760 /\
                  65760 <= val(word_add sp (word 65760))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add sp (word 65760):int64) = val sp + 65760`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* The bytes of the stuffer from the read cursor, apart from a region        *)

let S2N_SGR_REGION_TYS = prove
 (`!(t:int64) (bdata:int64) (bsize:int32) (rc:int32) (wc:int32).
     nonoverlapping (t,40) (bdata,val bsize) /\ val rc <= val wc /\
     val wc <= val bsize
     ==> nonoverlapping (t,40)
          (word_add bdata (word(val rc)),val wc - val rc)`,
  REPEAT STRIP_TAC THEN S2N_ERGA_FLIP_TAC THEN
  MATCH_MP_TAC S2N_SGR_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `val(bsize:int32)` THEN
  CONJ_TAC THENL [S2N_ERGA_FLIP_TAC THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC]);;

let S2N_SGR_REGION_ALL = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32) (wc:int32) l.
     ALL (nonoverlapping (bdata,val bsize)) l /\ val rc <= val wc /\
     val wc <= val bsize
     ==> ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
          l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`bdata:int64`; `val(bsize:int32)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_SGR_CONT_SUB THEN ASM_ARITH_TAC);;

let S2N_SGR_TYS_STK = prove
 (`!(t:int64#num) sp:int64. nonoverlapping t (sp,66512)
     ==> nonoverlapping t (sp,65760) /\
         nonoverlapping t (word_add sp (word 65808),704)`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN S2N_ERGA_FLIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(sp:int64,66512)` THEN
  ASM_REWRITE_TAC[S2N_SGR_STK_CONT; S2N_SGR_TAB_CONT] THEN
  S2N_ERGA_FLIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The stack pointer (offset by the 66512 bytes of the stack), which does    *)
(* not wrap around the end of the address space: the table at                *)
(* stackpointer + 65808 is not NULL                                          *)

let S2N_SGR_SP_FACTS = prove
 (`!sp:int64.
     66512 <= val(word_add sp (word 66512))
     ==> val sp + 66512 < 2 EXP 64 /\
         val(word_add sp (word 65808)) = val sp + 65808 /\
         ~(word_add sp (word 65808) = word 0) /\
         val(word_add sp (word 65808)) + 704 <= 2 EXP 64`,
  GEN_TAC THEN MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REPEAT STRIP_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SIMP_TAC[MOD_ADD_CASES; ARITH_RULE `66512 < 18446744073709551616`;
           ARITH_RULE `65808 < 18446744073709551616`] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_SGR_CALL_ARGS =
  [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_SGR_PARSE_ARGS =
  [`stuffer:int64`; `word_add stackpointer (word 65808):int64`;
   `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`;
   `l:byte list`];;

(* The statement of s2n_extension_list_parse for decoded extensions, without *)
(* its universal quantifier over the results (as in                          *)
(* s2n_client_hello_parse_raw_proof.ml)                                      *)

let S2N_SGR_PARSE_OK =
  let stmt = S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,imp = strip_forall stmt in
  let h,ens = dest_imp imp in
  let ensc,args = strip_comb ens in
  let q' =
   `\s. read PC s = returnaddress /\ read X0 s = word 0 /\
        read (memory :> bytes32(word_add stuffer (word 24))) s =
        word(val(wc:int32) - LENGTH(r:byte list)) /\
        read (memory :> bytes8(word_add stuffer (word 36))) s =
        word_or (fl:byte) (word 4) /\
        s2n_parsed_extensions_list_gcc13_O2 list
         (word_add bdata
           (word(val(rc:int32) + (if LENGTH(l:byte list) < 2 then 0 else 2))))
         es s` in
  let extra = [`~(stuffer:int64 = word 0)`; `~(list:int64 = word 0)`;
               `s2n_get_extension_list_gcc13_O2 l = SOME(es,r)`] in
  let (vs1,vs2) = chop_list 8 vs in
  let tm = list_mk_forall(vs1 @ [`es:tls_exts`; `r:byte list`] @ vs2,
             mk_imp(list_mk_conj(h::extra),
                    list_mk_comb(ensc,
                                 [el 0 args; el 1 args; q'; el 3 args]))) in
  prove(tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
    X_GEN_TAC `s:armstate` THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    MESON_TAC[]);;

(* A NULL stuffer: the bytes at 24 and 36 that s2n_extension_list_parse may  *)
(* change are disjoint from what the statement separates the stuffer from    *)

let S2N_SGR_NULL_STUFFER_FACTS = REWRITE_RULE[WORD_ADD_0] (prove
 (`!X:int64 m.
     nonoverlapping (word 0,40) (X,m)
     ==> nonoverlapping (word_add (word 0) (word 24),4) (X,m) /\
         nonoverlapping (word_add (word 0) (word 36),1) (X,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_SGR_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `40` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC));;

let S2N_SGR_NULL_CONT24 = prove
 (`contained (word 24:int64,4) (word 0,40)`,
  MP_TAC(ISPECL [`word 0:int64`; `24`; `4`; `40`] S2N_SGR_CONT_SUB) THEN
  REWRITE_TAC[WORD_RULE `word_add (word 0:int64) (word k) = word k`] THEN
  ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]);;

let S2N_SGR_NULL_CONT36 = prove
 (`contained (word 36:int64,1) (word 0,40)`,
  MP_TAC(ISPECL [`word 0:int64`; `36`; `1`; `40`] S2N_SGR_CONT_SUB) THEN
  REWRITE_TAC[WORD_RULE `word_add (word 0:int64) (word k) = word k`] THEN
  ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]);;

let S2N_SGR_NULL_ALL_FACTS = prove
 (`!l. ALL (nonoverlapping (word 0:int64,40)) l
       ==> ALL (nonoverlapping (word 24:int64,4)) l /\
           ALL (nonoverlapping (word 36:int64,1)) l`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`word 0:int64`; `40`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_SGR_NULL_CONT24; S2N_SGR_NULL_CONT36]);;

let S2N_SGR_NULL_FACTS_TAC =
  ASSUM_LIST(fun ths ->
    let sym = CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) in
    let w040 = `word 0:int64,40` in
    let facts = List.concat(map (fun th ->
      try
        let th1 = (match concl th with
            Comb(Comb(Const("nonoverlapping",_),x),_) when x = w040 -> th
          | Comb(Comb(Const("nonoverlapping",_),_),y) when y = w040 -> sym th
          | _ -> failwith "no") in
        let l = CONJUNCTS(MATCH_MP S2N_SGR_NULL_STUFFER_FACTS th1) in
        l @ map sym l
      with Failure _ ->
        (try CONJUNCTS(MATCH_MP S2N_SGR_NULL_ALL_FACTS th)
         with Failure _ -> [])) ths) in
    MAP_EVERY ASSUME_TAC facts);;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_extension_process for the supported_versions extension,   *)
(* whose entry of the table that s2n_extension_list_parse makes is not       *)
(* processed (the fields of S2N_SGR_FIELDS), in terms of the extensions es:  *)
(* the corollary of S2N_SGRP_CALL for the table pt, whose outcomes are the   *)
(* relations s2n_sgr_ok_gcc13_O2 and s2n_sgr_err_gcc13_O2 of the statement.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_SVCALL_STMT =
 `!svx conn parsed iana0 resp0 minv0 recvf0 mfn0 wo0 wl0
   (R0:num->num->num->bool) (E0:num->num->num->bool) mb0 mw0' merr0 cc
   bdata rc wc l es pt
   (h:H) (blocks:(int64#num)list) (cont:int64#num->num) ma pc returnaddress
   stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K)
   regions align (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65696 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (MEM iana0 (MAP FST es)
      ==> s2n_extension_recv_recv_gcontract_gcc13_O2 recvf0 65536 pc tga mmf
           msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live conn
           cc (s2n_elr_data_gcc13_O2 iana0 es) R0 E0) /\
     (~(MEM iana0 (MAP FST es))
      ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 mfn0 256 pc
           tga mmf msf tlsb ea el ev xa xl xv dv conn cc
           (word_add conn (word wo0)) wl0
           (s2n_elp_bytes_gcc13_O2 cc wo0 wl0) mb0 mw0' merr0) /\
     MEM iana0 s2n_supported_extensions_gcc13_O2 /\
     ~(svx = word 0) /\ ~(recvf0 = word 0) /\ ~(mfn0 = word 0) /\
     ~(conn = word 0) /\ ~(parsed = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     wo0 + wl0 <= s2n_connection_size /\
     (wo0 + wl0 <= 80 \/ 89 <= wo0) /\ (wo0 + wl0 <= 2808 \/ 3512 <= wo0) /\
     nonoverlapping (parsed,s2n_parsed_extensions_list_size)
      (conn,s2n_connection_size) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65696),65696; svx,40;
       conn,s2n_connection_size; parsed,s2n_parsed_extensions_list_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65696),65696))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; svx,40; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       svx,40; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; svx,40; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; svx,40] /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; svx,40] /\
     ~(bdata = word 0) /\ val bdata + val(wc:int32) < 2 EXP 64 /\
     val(rc:int32) <= val wc /\ LENGTH l = val wc - val rc /\
     nonoverlapping (svx,40) (word_add bdata (word(val rc)),val wc - val rc) /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word 65696),65696; tlsb,libs2n_tls_size;
       ea,el; xa,xl; ka,kl; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
      regions /\
     (!t. MEM t s2n_supported_extensions_gcc13_O2
          ==> ~bit 0 (s2n_elp_pproc_gcc13_O2 pt
                       (s2n_extension_id_gcc13_O2 t)) /\
              (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
               word 0 <=> ~MEM t (MAP FST es)) /\
              (MEM t (MAP FST es)
               ==> s2n_elp_ptype_gcc13_O2 pt
                    (s2n_extension_id_gcc13_O2 t) = t /\
                   ?k. s2n_elp_pdata_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2 t) =
                       word_add (word_add bdata (word(val rc))) (word k) /\
                       val(s2n_elp_psize_gcc13_O2 pt
                            (s2n_extension_id_gcc13_O2 t)) =
                       LENGTH(s2n_elr_data_gcc13_O2 t es) /\
                       k + LENGTH(s2n_elr_data_gcc13_O2 t es) <=
                       LENGTH l /\
                       SUB_LIST(k,LENGTH(s2n_elr_data_gcc13_O2 t es)) l =
                       s2n_elr_data_gcc13_O2 t es) /\
              (~MEM t (MAP FST es)
               ==> val(s2n_elp_psize_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2 t)) = 0 /\
                   s2n_elr_data_gcc13_O2 t es = []))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = svx /\ read X1 s = conn /\ read X2 s = parsed /\
               read (memory :> bytes16 svx) s = iana0 /\
               read (memory :> bytes8(word_add svx
                      (word s2n_extension_type__is_response))) s = resp0 /\
               read (memory :> bytes16(word_add svx
                      (word s2n_extension_type__minimum_version))) s =
               minv0 /\
               read (memory :> bytes64(word_add svx
                      (word s2n_extension_type__recv))) s = recvf0 /\
               read (memory :> bytes64(word_add svx
                      (word s2n_extension_type__if_missing))) s = mfn0 /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(parsed,s2n_parsed_extensions_list_size))
                    s = pt /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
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
               read (memory :> bytes(ka,kl)) s = ma /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko ma /\
                     (read X0 s = word 0 /\
                      (?c1. s2n_sgr_ok_gcc13_O2 es iana0 resp0 minv0 wo0 wl0
                             mw0' mb0 R0 cc ma m' c1 /\
                            read (memory :> bytes(conn,s2n_connection_size))
                                 s = c1) /\
                      read (memory :> bytes
                             (parsed,s2n_parsed_extensions_list_size)) s =
                      s2n_elp_mark_gcc13_O2 pt
                       (s2n_extension_id_gcc13_O2 iana0) \/
                      read X0 s = word 0xffffffff /\
                      (?e. read (memory :> bytes32
                                 (word_add tlsb (word tls_s2n_errno))) s =
                           word e /\
                           s2n_sgr_err_gcc13_O2 es iana0 resp0 minv0 merr0
                            mb0 E0 cc ma m' e))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65696),
                                      65696);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_SGR_SVCALL_INSTANCE =
  [`svx:int64`; `conn:int64`; `parsed:int64`; `F`; `iana0:int16`;
   `resp0:byte`; `minv0:int16`; `recvf0:int64`; `mfn0:int64`; `wo0:num`;
   `wl0:num`; `s2n_elr_data_gcc13_O2 iana0 es`;
   `R0:num->num->num->bool`; `E0:num->num->num->bool`; `mb0:bool`;
   `mw0':num`; `merr0:num`; `cc:num`; `pt:num`; `ma:num`; `h:H`;
   `blocks:(int64#num)list`; `cont:int64#num->num`; `pc:num`;
   `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
   `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
   `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
   `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
   `free:H->int64->H`];;

(* ------------------------------------------------------------------------- *)
(* The outcomes of the call for the table: the relations of the call in      *)
(* terms of the table pt (those of s2n_extension_list_process_gen_spec.ml)   *)
(* are those of s2n_sgr_ok_gcc13_O2 and s2n_sgr_err_gcc13_O2 for the         *)
(* extensions es, when the entry of the type is not processed.               *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_SVSTEP = prove
 (`!es iana0 resp0 minv0 wo0 wl0 mw0' mb0 (R0:num->num->num->bool) pt m c m'
    c1.
     s2n_sgr_table_ok_gcc13_O2 [] es pt /\
     MEM iana0 s2n_supported_extensions_gcc13_O2
     ==> (s2n_elg_stept_gcc13_O2 F iana0 resp0 minv0 wo0 wl0 mw0' mb0 R0 pt
           m c m' c1 <=>
          s2n_sgr_ok_gcc13_O2 es iana0 resp0 minv0 wo0 wl0 mw0' mb0 R0 c m
           m' c1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`[]:int16 list`; `es:tls_exts`; `\j:num. iana0:int16`;
    `\j:num. resp0:byte`; `\j:num. minv0:int16`; `\j:num. wo0:num`;
    `\j:num. wl0:num`; `\j:num c:num. mw0':num`; `\j:num c:num. mb0:bool`;
    `\j:num c:num. R0:num->num->num->bool`; `pt:num`; `0`; `m:num`;
    `c:num`; `m':num`; `c1:num`] S2N_SGR_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_elg_step_gcc13_O2; s2n_elrg_step_gcc13_O2;
              s2n_elrg_proc_gcc13_O2; s2n_elp_table_gcc13_O2; MEM;
              CONJUNCT1 LT; s2n_sgr_ok_gcc13_O2] THEN
  BETA_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_elrg_step_gcc13_O2; s2n_elrg_proc_gcc13_O2; MEM] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_SGR_SVERR = prove
 (`!es iana0 resp0 minv0 merr0 mb0 (E0:num->num->num->bool) pt m c m' e.
     s2n_sgr_table_ok_gcc13_O2 [] es pt /\
     MEM iana0 s2n_supported_extensions_gcc13_O2
     ==> (s2n_elg_errort_gcc13_O2 iana0 resp0 minv0 merr0 mb0 E0 pt m c m'
           e <=>
          s2n_sgr_err_gcc13_O2 es iana0 resp0 minv0 merr0 mb0 E0 c m m' e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`[]:int16 list`; `es:tls_exts`; `\j:num. iana0:int16`;
    `\j:num. resp0:byte`; `\j:num. minv0:int16`;
    `\j:num c:num. merr0:num`; `\j:num c:num. mb0:bool`;
    `\j:num c:num. E0:num->num->num->bool`; `pt:num`; `0`; `m:num`;
    `c:num`; `m':num`; `e:num`] S2N_SGR_ERR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_elg_error_gcc13_O2; s2n_elrg_error_gcc13_O2;
              s2n_elrg_proc_gcc13_O2; s2n_elp_table_gcc13_O2; MEM;
              CONJUNCT1 LT; s2n_sgr_err_gcc13_O2] THEN
  BETA_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_elrg_error_gcc13_O2; s2n_elrg_proc_gcc13_O2; MEM] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof of the corollary: the facts of the entry of the type (its data  *)
(* region inside the bytes of the stuffer, or empty), the bytes of the data  *)
(* at the state, the frame, and the outcomes of the call.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_SVDATA_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping (svx:int64,40)
        (word_add bdata (word(val(rc:int32))),val(wc:int32) - val rc)`
    then ASSUME_TAC(CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) th)
    else NO_TAC) THEN
  ASM_CASES_TAC `MEM (iana0:int16) (MAP FST (es:tls_exts))` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `MEM (iana0:int16) (MAP FST (es:tls_exts))` &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elp_ptype_gcc13_O2")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `val(word_add (word_add bdata (word(val(rc:int32)))) (word k):int64) =
      val bdata + val rc + k` SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_SGR_VAL_PTR THEN
      MAP_EVERY EXISTS_TAC
       [`LENGTH(s2n_elr_data_gcc13_O2 (iana0:int16) es)`; `val(wc:int32)`] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [MATCH_MP_TAC S2N_SGR_NONOVERLAPPING_SUB THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[] THEN
      NO_TAC;
      MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
      MAP_EVERY EXISTS_TAC [`word_add bdata (word(val(rc:int32))):int64`;
                            `val(wc:int32) - val(rc:int32)`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_SGR_CONT_SUB THEN ASM_ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~MEM (iana0:int16) (MAP FST (es:tls_exts))` &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elp_psize_gcc13_O2")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; S2N_SGR_NONOVERLAPPING_0; VAL_BOUND_64;
                    S2N_SGR_ALL_0]];;

let S2N_SGR_SVPRE_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `iana0:int16` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:int16`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `MEM (iana0:int16) (MAP FST (es:tls_exts))` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `MEM (iana0:int16) (MAP FST (es:tls_exts))` &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elp_ptype_gcc13_O2")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rand(concl th) = `s2n_elr_data_gcc13_O2 (iana0:int16) es` &&
      can (find_term ((=) `SUB_LIST:num#num->byte list->byte list`))
          (concl th)
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_SGR_BYTELIST_SUB THEN
    EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~MEM (iana0:int16) (MAP FST (es:tls_exts))` &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elp_psize_gcc13_O2")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[S2N_SGR_BYTELIST_0]];;

let S2N_SGR_SVTABLE_OK_TAC =
  SUBGOAL_THEN `s2n_sgr_table_ok_gcc13_O2 [] es pt` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_sgr_table_ok_gcc13_O2; MEM] THEN
    X_GEN_TAC `t:int16` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:int16` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:int16`)) THEN
    ASM_REWRITE_TAC[MEM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC];;

let S2N_SGR_SVPOST_TAC =
  REPEAT GEN_TAC THEN BETA_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(CONJUNCT1(CONJUNCT2 th)))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h':H` STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) && type_of(fst(dest_exists(concl th))) = `:H`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m':num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) o
    check (fun th -> is_exists(concl th))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
  S2N_SGR_SVTABLE_OK_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th))) THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elg_stept_gcc13_O2")) (concl th))) THEN
    DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `c1:num` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`es:tls_exts`; `iana0:int16`; `resp0:byte`; `minv0:int16`;
      `wo0:num`; `wl0:num`; `mw0':num`; `mb0:bool`;
      `R0:num->num->num->bool`; `pt:num`; `ma:num`; `cc:num`; `m':num`;
      `c1:num`] S2N_SGR_SVSTEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elg_errort_gcc13_O2")) (concl th))) THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`es:tls_exts`; `iana0:int16`; `resp0:byte`; `minv0:int16`;
      `merr0:num`; `mb0:bool`; `E0:num->num->num->bool`; `pt:num`;
      `ma:num`; `cc:num`; `m':num`; `e:num`] S2N_SGR_SVERR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]];;

let S2N_SGR_SVANTS_TAC =
  REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `iana0:int16` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:int16`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SGR_SVDATA_TAC;;

let S2N_SGR_SVCALL = prove
 (S2N_SGR_SVCALL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL S2N_SGR_SVCALL_INSTANCE S2N_SGRP_CALL) THEN
  ANTS_TAC THENL [S2N_SGR_SVANTS_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [S2N_SGR_SVPRE_TAC;
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_SGR_FRAME_SUBSUMED_TAC;
    S2N_SGR_SVPOST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the registers saved by the function, the start (memset of *)
(* the table in the frame through the PLT) and the call of                   *)
(* s2n_extension_list_parse, the paths of a NULL stuffer (the parse fails,   *)
(* for the bytes that the stuffer would have) and of bytes that are not      *)
(* decoded.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The tactics for the preserved registers rewrite with all the assumptions: *)
(* run them with none (about 90 s each otherwise)                            *)

let S2N_SGR_CLEAN_TAC tac =
  W(fun (asl,w) ->
    REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN tac THEN
    MAP_EVERY (fun (l,th) ->
      if l = "" then ASSUME_TAC th else LABEL_TAC l th) (rev asl));;

let S2N_SGR_APRESERVE_TAC =
  S2N_SGR_CLEAN_TAC
   (ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21`);;

let S2N_SGR_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SGR_EXEC, th);;

let S2N_SGR_LISTVARS k =
  let s x = mk_var(x ^ string_of_int k, `:num`) in
  let t x ty = mk_var(x ^ string_of_int k, ty) in
  [t "n" `:num`; t "arr" `:int64`; t "tys" `:num->int64`;
   t "iana" `:num->int16`; t "resp" `:num->byte`; t "minv" `:num->int16`;
   t "recvf" `:num->int64`; t "mfn" `:num->int64`; t "wo" `:num->num`;
   t "wl" `:num->num`; t "R" `:num->num->num->num->num->bool`;
   t "E" `:num->num->num->num->num->bool`; t "mb" `:num->num->bool`;
   t "mw" `:num->num->num`; t "merr" `:num->num->num`];;

let S2N_SGR_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   ([`conn:int64`; `stuffer:int64`; `svx:int64`; `iana0:int16`;
     `resp0:byte`; `minv0:int16`; `recvf0:int64`; `mfn0:int64`; `wo0:num`;
     `wl0:num`; `R0:num->num->num->bool`; `E0:num->num->num->bool`;
     `mb0:bool`; `mw0':num`; `merr0:num`] @
    S2N_SGR_LISTVARS 1 @ S2N_SGR_LISTVARS 2 @ S2N_SGR_LISTVARS 3 @
    [`cc:num`; `hs12:num`; `bdata:int64`; `bsize:int32`; `rc:int32`;
     `wc:int32`; `fl:byte`; `l:byte list`; `es:tls_exts`; `r:byte list`;
     `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`; `ma:num`;
     `pc:num`; `returnaddress:int64`]) THEN
  WORD_FORALL_OFFSET_TAC 66512 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] THEN
  REWRITE_TAC[ALL; ALLPAIRS] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `memset_contract a b c d`) (concl th)
    then LABEL_TAC "memset" (REWRITE_RULE[memset_contract] th)
    else NO_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SGR_SP_FACTS o
    check (fun th -> concl th =
      `66512 <= val(word_add (stackpointer:int64) (word 66512))`));;

let S2N_SGR_START_TAC extra =
  S2N_SGR_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ERGA_SNAP0_TAC THEN extra THEN
  ARM_STEPS_TAC S2N_SGR_EXEC (1--12) THEN S2N_PLT_TAC S2N_SGR_EXEC 12 THEN
  S2N_CALL_TAC "memset" S2N_SGR_EXEC
   [`word_add stackpointer (word 65808):int64`; `word 0:int64`;
    `word 704:int64`; `read X30 s`] 17 THEN
  ARM_STEPS_TAC S2N_SGR_EXEC (18--20);;

let S2N_SGR_LISTNAMES =
  ["tys1";"tys2";"tys3";"arr1";"arr2";"arr3";"iana1";"iana2";"iana3";
   "resp1";"resp2";"resp3";"minv1";"minv2";"minv3";"recvf1";"recvf2";
   "recvf3";"mfn1";"mfn2";"mfn3";"wo1";"wo2";"wo3";"wl1";"wl2";"wl3";
   "R1";"R2";"R3";"E1";"E2";"E3";"mb1";"mb2";"mb3";"mw1";"mw2";"mw3";
   "merr1";"merr2";"merr3"];;

let S2N_SGR_MENTIONS_LIST th =
  can (find_term (fun t -> is_var t &&
        mem (fst(dest_var t)) S2N_SGR_LISTNAMES)) (concl th);;

(* The paths that end after the parse do not need the lists                  *)

let S2N_SGR_DROP_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check S2N_SGR_MENTIONS_LIST));;

let S2N_SGR_END_TAC =
  S2N_RUN_TAC (S2N_SGR_EXEC, []) THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_SGR_GHOST_POST_TAC;;

(* A NULL stuffer: the parse fails for the bytes that the stuffer would have *)

let S2N_SGR_NULL_TAC =
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `stuffer:int64 = word 0`)) THEN
  S2N_SGR_NULL_FACTS_TAC THEN
  S2N_SGR_START_TAC S2N_SGR_DROP_TAC THEN
  S2N_SGR_SIM S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ([`word 0:int64`; `word_add stackpointer (word 65808):int64`;
     `read (memory :> bytes64 (word 0)) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 8))) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 24))) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 28))) s`;
     `read (memory :> bytes8 (word_add (word 0) (word 36))) s`;
     `read (memory :> bytelist
        (word_add (read (memory :> bytes64 (word 0)) s)
          (word(val(read (memory :> bytes32 (word_add (word 0) (word 24)))
                     s))),
         val(read (memory :> bytes32 (word_add (word 0) (word 28))) s) -
         val(read (memory :> bytes32 (word_add (word 0) (word 24))) s)))
       s`] @ S2N_SGR_CALL_ARGS) 21 THEN
  S2N_SGR_END_TAC;;

(* Bytes that are not decoded                                                *)

let S2N_SGR_NONE_TAC =
  ASM_REWRITE_TAC[] THEN S2N_SGR_START_TAC S2N_SGR_DROP_TAC THEN
  S2N_SGR_SIM S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (S2N_SGR_PARSE_ARGS @ S2N_SGR_CALL_ARGS) 21 THEN
  S2N_SGR_END_TAC;;

(* ------------------------------------------------------------------------- *)
(* Decoded extensions es: the facts that the callees need from the           *)
(* statement, and the constant data of the three lists (the entry of the     *)
(* list k at its address in the table of the lists, the table of the ids and *)
(* the array and the types of the list) as the predicate s2n_sgr_cdata of    *)
(* the state, which the frame of the function preserves.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_SOME_FACT =
  `s2n_get_extension_list_gcc13_O2 l = SOME(es:tls_exts,r:byte list)`;;

let S2N_SGR_SPEC_TAC =
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
    lhand(concl th) = S2N_SGR_SOME_FACT &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_extension_recv_recv_gcontract_gcc13_O2"))
      (concl th)
    then STRIP_ASSUME_TAC(MP th (ASSUME S2N_SGR_SOME_FACT)) else NO_TAC) THEN
  RULE_ASSUM_TAC(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `s2n_get_extension_list_gcc13_O2`)) (concl th)
    then REWRITE_RULE[ASSUME S2N_SGR_SOME_FACT] th else th);;

let S2N_SGR_WORDK k = mk_comb(`word:num->int32`,mk_small_numeral k);;

let S2N_SGR_LISTADDR k =
  vsubst [S2N_SGR_WORDK k,`lt:int32`]
   `word(pc + data_extension_lists +
         s2n_extension_type_list_size * val(lt:int32)):int64`;;

let S2N_SGR_TYPEARGS k =
  let v x ty = mk_var(x ^ string_of_int k, ty) in
  [v "arr" `:int64`; v "n" `:num`; v "tys" `:num->int64`;
   v "iana" `:num->int16`; v "resp" `:num->byte`; v "minv" `:num->int16`;
   v "recvf" `:num->int64`; v "mfn" `:num->int64`];;

let S2N_SGR_CONT_LK k =
  let lt10 = EQT_ELIM(NUM_REDUCE_CONV
    (mk_binary "<" (mk_small_numeral k,`10`))) in
  CONV_RULE NUM_REDUCE_CONV
   (MP (SPECL [`pc:num`; mk_small_numeral k] S2N_SGR_CONT_L) lt10);;

let S2N_SGR_CDATA_PRES_TAC k =
  let wk = S2N_SGR_WORDK k in
  let sargs = S2N_SGR_TYPEARGS k in
  let tys = el 2 sargs and n = el 1 sargs and recvf = el 6 sargs in
  MP_TAC(REWRITE_RULE[WORD_RULE
   `word_sub (word_add (sp:int64) (word 66512)) (word 66512) = sp`]
  (SPECL ([`pc:num`; wk; S2N_SGR_LISTADDR k] @ sargs @
    [`word_add stackpointer (word 66512):int64`;
     `stuffer:int64`; `conn:int64`; `ka:int64`; `kl:num`; `tlsb:int64`;
     `regions:(int64#num)list`]) S2N_SGR_CDATA_PRESERVED)) THEN
  ANTS_TAC THENL
   [S2N_SGR_SHRINK_FACTS_TAC `word(pc + libs2n_data):int64,libs2n_data_size`
      (SPEC `pc:num` S2N_SGR_CONT_IANAS) THEN
    REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      S2N_SGR_SHRINK_FACTS_TAC
       `word(pc + libs2n_data):int64,libs2n_data_size`
       (S2N_SGR_CONT_LK k) THEN
      REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         can (find_term ((=) tys)) (concl th) &&
         can (find_term ((=) recvf)) (concl th) &&
         can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "nonoverlapping")) (concl th)
       then MAP_EVERY ASSUME_TAC
             (CONJUNCTS(MP (SPEC `j:num` th)
               (ASSUME (mk_comb(mk_comb(`(<):num->num->bool`,`j:num`),n)))))
       else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC];;

(* The constant data of the list k at s0, from the facts of the statement    *)

let S2N_SGR_CDATA_TM k =
  list_mk_comb(`s2n_sgr_cdata_gcc13_O2`,
    [`pc:num`; S2N_SGR_WORDK k; S2N_SGR_LISTADDR k] @ S2N_SGR_TYPEARGS k @
    [`s0:armstate`]);;

let S2N_SGR_S0_CDATA_TAC k =
  let [arr; n; tys; iana; resp; minv; recvf; mfn] = S2N_SGR_TYPEARGS k in
  let fact_of rhs =
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = rhs &&
       can (find_term ((=) `s0:armstate`)) (concl th) &&
       can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "word_add")) (concl th) = false &&
       can (find_term ((=) `word:num->int64`)) (concl th)
      then ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV) th)
      else NO_TAC) in
  SUBGOAL_THEN (S2N_SGR_CDATA_TM k) ASSUME_TAC THENL
   [fact_of arr THEN fact_of (mk_comb(`word:num->byte`,n)) THEN
    REWRITE_TAC[s2n_sgr_cdata_gcc13_O2; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_SGR_IS_CDATA th =
  match fst(strip_comb(concl th)) with
    Const("s2n_sgr_cdata_gcc13_O2",_) -> true | _ -> false;;

(* The memory facts of the types of the lists at s0 are in the predicates    *)

let S2N_SGR_DROP_S0_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    S2N_SGR_MENTIONS_LIST th && not(S2N_SGR_IS_CDATA th) &&
    can (find_term ((=) `s0:armstate`)) (concl th))));;

let S2N_SGR_SOME_EXTRA =
  MAP_EVERY S2N_SGR_S0_CDATA_TAC [1;2;3] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SGR_BYTELIST_LENGTH o
    check (fun th -> is_eq(concl th) && rand(concl th) = `l:byte list`)) THEN
  S2N_SGR_DROP_S0_TAC;;

(* From the start to the call of s2n_extension_process for the               *)
(* supported_versions extension: the memset of the table, the parse (the     *)
(* fields of the table from the statement of s2n_extension_list_parse), and  *)
(* the load of the type from the GOT.                                        *)

let S2N_SGR_SOME_PRE_TAC =
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  S2N_SGR_SPEC_TAC THEN
  MAP_EVERY S2N_SGR_CDATA_PRES_TAC [1;2;3] THEN
  S2N_SGR_START_TAC S2N_SGR_SOME_EXTRA THEN
  S2N_SGR_SIM S2N_SGR_PARSE_OK
   (S2N_SGR_PARSE_ARGS @ [`es:tls_exts`; `r:byte list`] @
    S2N_SGR_CALL_ARGS) 21 THEN
  ABBREV_TAC
   `pt = read (memory :> bytes(word_add stackpointer (word 65808),704)) s21`
  THEN
  MP_TAC(SPECL [`word_add stackpointer (word 65808):int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`; `es:tls_exts`;
    `r:byte list`; `pt:num`; `s21:armstate`] S2N_SGR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC S2N_SGR_EXEC (22--23) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_SGR_EXEC (24--27);;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_extension_process for the supported_versions extension:   *)
(* the stack of the callee (65696 bytes below the stack pointer after the    *)
(* frame) and the table inside the region of the function, the bytes of the  *)
(* stuffer from the read cursor, and the call of the corollary S2N_SGR_SVCALL*)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_STK2_CONT = prove
 (`!x:int64. contained (word_add x (word 64),65696) (x,66512)`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SGR_CONT_SUB THEN ARITH_TAC);;

let S2N_SGR_WSUBADD2 = prove
 (`!x:int64. word_sub (word_add x (word 65760)) (word 65696) =
             word_add x (word 64)`,
  GEN_TAC THEN CONV_TAC WORD_RULE);;

let S2N_SGR_RC_WC =
  CONJ (ASSUME `val(rc:int32) <= val(wc:int32)`)
       (ASSUME `val(wc:int32) <= val(bsize:int32)`);;

let S2N_SGR_STUFFER_FACTS_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SGR_SP_VAL o
    check (fun th -> concl th = `val(stackpointer:int64) + 66512 < 2 EXP 64`))
  THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      try ASSUME_TAC(MATCH_MP S2N_SGR_DATA_REGION (CONJ th S2N_SGR_RC_WC))
      with Failure _ -> ALL_TAC) ths) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `ALL (nonoverlapping (bdata:int64,val(bsize:int32))) regions`
    then ASSUME_TAC(MATCH_MP S2N_SGR_REGION_ALL (CONJ th S2N_SGR_RC_WC))
    else NO_TAC) THEN
  S2N_SGR_SHRINK_FACTS_TAC `stackpointer:int64,66512`
    (SPEC `stackpointer:int64` S2N_SGR_STK2_CONT) THEN
  S2N_SGR_SHRINK_FACTS_TAC `stackpointer:int64,66512`
    (SPEC `stackpointer:int64` S2N_SGR_STK_CONT) THEN
  S2N_SGR_SHRINK_FACTS_TAC `stackpointer:int64,66512`
    (SPEC `stackpointer:int64` S2N_SGR_TAB_CONT);;

let S2N_SGR_SVINSTANCE =
  [`svx:int64`; `conn:int64`; `word_add stackpointer (word 65808):int64`;
   `iana0:int16`; `resp0:byte`; `minv0:int16`; `recvf0:int64`;
   `mfn0:int64`; `wo0:num`; `wl0:num`; `R0:num->num->num->bool`;
   `E0:num->num->num->bool`; `mb0:bool`; `mw0':num`; `merr0:num`; `cc:num`;
   `bdata:int64`; `rc:int32`; `wc:int32`; `l:byte list`; `es:tls_exts`;
   `pt:num`; `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`;
   `ma:num`; `pc:num`; `word(pc + 549492):int64`;
   `word_add stackpointer (word 65760):int64`; `tga:int64`; `mmf:int64`;
   `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
   `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
   `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`];;

let S2N_SGR_SVANTS2_TAC =
  REWRITE_TAC[ALL; ALLPAIRS] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN NO_TAC;
    ARITH_TAC;
    FIRST_ASSUM(fun th -> if is_disj(concl th) &&
      can (find_term ((=) `wo0:num`)) (concl th)
      then MP_TAC th THEN ARITH_TAC else NO_TAC);
    NONOVERLAPPING_TAC THEN NO_TAC;
    S2N_ERGA_FLIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC(SPECL [`svx:int64`; `bdata:int64`; `bsize:int32`;
      `rc:int32`; `wc:int32`] S2N_SGR_REGION_TYS) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* After the supported_versions extension: the handshake fields of the bytes *)
(* c1 of the connection, the call of s2n_is_hello_retry_message, and the     *)
(* choice of the list.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_READ_WORD_OF = prove
 (`!(conn:int64) c k s.
     read (memory :> bytes(conn,4280)) s = c /\ k + 4 <= 4280
     ==> read (memory :> bytes32(word_add conn (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 c k 4)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SGR_READ_WORDS] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_SGR_READ_BYTES THEN EXISTS_TAC `4280` THEN
  ASM_REWRITE_TAC[]);;

let S2N_SGR_READ_BYTE_OF = prove
 (`!(conn:int64) c k s.
     read (memory :> bytes(conn,4280)) s = c /\ k + 1 <= 4280
     ==> read (memory :> bytes8(word_add conn (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 c k 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SGR_READ_WORDS] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_SGR_READ_BYTES THEN EXISTS_TAC `4280` THEN
  ASM_REWRITE_TAC[]);;

let S2N_SGR_VAL_W32 = prove
 (`!c k. val(word(s2n_elp_bytes_gcc13_O2 c k 4):int32) =
         s2n_elp_bytes_gcc13_O2 c k 4`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `4`] S2N_SGRG_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_SGR_VAL_W8 = prove
 (`!c k. val(word(s2n_elp_bytes_gcc13_O2 c k 1):byte) =
         s2n_elp_bytes_gcc13_O2 c k 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `1`] S2N_SGRG_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_SGR_HS_FIELD_TAC k =
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhand(concl th) = `read (memory :> bytes(conn:int64,4280)) s28` &&
      rand(concl th) = `c1:num`
    then ASSUME_TAC(MATCH_MP S2N_SGR_READ_WORD_OF
      (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
        (mk_binary "<=" (mk_binary "+" (mk_small_numeral k,`4`),`4280`))))))
    else NO_TAC);;

let S2N_SGR_HS_PRE_TAC =
  FIRST_ASSUM(fun bounds ->
    if is_forall(concl bounds) &&
       not(can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "s2n_sgr_list_gcc13_O2")) (concl bounds)) &&
       can (find_term ((=) `2028`)) (concl bounds)
    then FIRST_ASSUM(fun okth ->
      if (match fst(strip_comb(concl okth)) with
            Const("s2n_sgr_ok_gcc13_O2",_) -> true | _ -> false)
      then (let args = snd(strip_comb(concl okth)) in
            MAP_EVERY ASSUME_TAC
             (CONJUNCTS(MP (SPECL [el 11 args; el 12 args] bounds) okth)))
      else NO_TAC)
    else NO_TAC) THEN
  MAP_EVERY S2N_SGR_HS_FIELD_TAC [2060; 2028; 2032] THEN
  SUBGOAL_THEN `val(word(s2n_elp_bytes_gcc13_O2 c1 2028 4):int32) < 256`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_SGR_VAL_W32] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(s2n_elp_bytes_gcc13_O2 c1 2032 4):int32) < 32`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_SGR_VAL_W32] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let S2N_SGR_HRR_CALL_TAC =
  S2N_SGR_HS_PRE_TAC THEN
  ARM_STEPS_TAC S2N_SGR_EXEC (29--31) THEN
  S2N_SGR_SIM S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`;
    `word(s2n_elp_bytes_gcc13_O2 c1 s2n_connection__handshake__state_machine
           4):int32`;
    `word(s2n_elp_bytes_gcc13_O2 c1 s2n_connection__handshake__handshake_type
           4):int32`;
    `word(s2n_elp_bytes_gcc13_O2 c1 s2n_connection__handshake__message_number
           4):int32`;
    `hs12:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 32;;

(* ------------------------------------------------------------------------- *)
(* The table after the call for the type iana0: the fields of the entries,   *)
(* from those of the table that s2n_extension_list_parse makes, with the     *)
(* entry of iana0 marked processed.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_MARK_PSIZE = prove
 (`!t e e'. s2n_elp_psize_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e') e =
            s2n_elp_psize_gcc13_O2 t e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_mark_gcc13_O2; s2n_elp_psize_gcc13_O2] THEN
  AP_TERM_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `e <= e' \/ e' < e:num`) THEN
  FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SGR_BYTES_PUT)) THEN
         ASM_ARITH_TAC;
         MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SGR_BYTES_PUT)) THEN
         ASM_ARITH_TAC]);;

let S2N_SGR_MARKED_STMT =
 `!pt iana0 es (bdata:int64) (rc:int32) (l:byte list).
     MEM iana0 s2n_supported_extensions_gcc13_O2 /\
     (!t. MEM t s2n_supported_extensions_gcc13_O2
          ==> ~bit 0 (s2n_elp_pproc_gcc13_O2 pt
                       (s2n_extension_id_gcc13_O2 t)) /\
              (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
               word 0 <=> ~MEM t (MAP FST es)) /\
              (MEM t (MAP FST es)
               ==> s2n_elp_ptype_gcc13_O2 pt
                    (s2n_extension_id_gcc13_O2 t) = t /\
                   ?k. s2n_elp_pdata_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2 t) =
                       word_add (word_add bdata (word(val rc))) (word k) /\
                       val(s2n_elp_psize_gcc13_O2 pt
                            (s2n_extension_id_gcc13_O2 t)) =
                       LENGTH(s2n_elr_data_gcc13_O2 t es) /\
                       k + LENGTH(s2n_elr_data_gcc13_O2 t es) <=
                       LENGTH l /\
                       SUB_LIST(k,LENGTH(s2n_elr_data_gcc13_O2 t es)) l =
                       s2n_elr_data_gcc13_O2 t es) /\
              (~MEM t (MAP FST es)
               ==> val(s2n_elp_psize_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2 t)) = 0 /\
                   s2n_elr_data_gcc13_O2 t es = []))
     ==> !t. MEM t s2n_supported_extensions_gcc13_O2
             ==> (bit 0 (s2n_elp_pproc_gcc13_O2
                          (s2n_elp_mark_gcc13_O2 pt
                            (s2n_extension_id_gcc13_O2 iana0))
                          (s2n_extension_id_gcc13_O2 t)) <=> MEM t [iana0]) /\
                 (s2n_elp_pdata_gcc13_O2
                   (s2n_elp_mark_gcc13_O2 pt
                     (s2n_extension_id_gcc13_O2 iana0))
                   (s2n_extension_id_gcc13_O2 t) =
                  word 0 <=> ~MEM t (MAP FST es)) /\
                 (MEM t (MAP FST es)
                  ==> s2n_elp_ptype_gcc13_O2
                       (s2n_elp_mark_gcc13_O2 pt
                         (s2n_extension_id_gcc13_O2 iana0))
                       (s2n_extension_id_gcc13_O2 t) = t /\
                      ?k. s2n_elp_pdata_gcc13_O2
                           (s2n_elp_mark_gcc13_O2 pt
                             (s2n_extension_id_gcc13_O2 iana0))
                           (s2n_extension_id_gcc13_O2 t) =
                          word_add (word_add bdata (word(val rc))) (word k) /\
                          val(s2n_elp_psize_gcc13_O2
                               (s2n_elp_mark_gcc13_O2 pt
                                 (s2n_extension_id_gcc13_O2 iana0))
                               (s2n_extension_id_gcc13_O2 t)) =
                          LENGTH(s2n_elr_data_gcc13_O2 t es) /\
                          k + LENGTH(s2n_elr_data_gcc13_O2 t es) <=
                          LENGTH l /\
                          SUB_LIST(k,LENGTH(s2n_elr_data_gcc13_O2 t es)) l =
                          s2n_elr_data_gcc13_O2 t es) /\
                 (~MEM t (MAP FST es)
                  ==> val(s2n_elp_psize_gcc13_O2
                           (s2n_elp_mark_gcc13_O2 pt
                             (s2n_extension_id_gcc13_O2 iana0))
                           (s2n_extension_id_gcc13_O2 t)) = 0 /\
                      s2n_elr_data_gcc13_O2 t es = [])`;;

let S2N_SGR_MARKED = prove
 (S2N_SGR_MARKED_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:int16` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:int16` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_SGR_MARK_FIELDS; S2N_SGR_MARK_PSIZE; MEM] THEN
  SUBGOAL_THEN
   `s2n_extension_id_gcc13_O2 t = s2n_extension_id_gcc13_O2 iana0 <=>
    t = iana0`
   (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(last(CONJUNCTS S2N_SGR_ID)) THEN
    DISCH_THEN(MP_TAC o SPECL [`iana0:int16`; `t:int16`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `t:int16 = iana0` THEN
  ASM_REWRITE_TAC[S2N_SGR_BIT0_OR1]);;

let S2N_SGR_HRR_TM =
 `s2n_conn_message_type_gcc13_O2
   (word(s2n_elp_bytes_gcc13_O2 c1 2060 4):int32) hs12
   (val(word(s2n_elp_bytes_gcc13_O2 c1 2028 4):int32))
   (val(word(s2n_elp_bytes_gcc13_O2 c1 2032 4):int32)) = 18`;;

let S2N_SGR_HRR_SPLIT_TAC =
  ASM_CASES_TAC S2N_SGR_HRR_TM THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `read X0 s32`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_extension_list_process for the list k, for the table      *)
(* after the call for iana0 (S2N_SGR_PROCESS with the types iana0            *)
(* processed before)                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_LIST_INSTANCE k ra =
  [`[iana0]:int16 list`; S2N_SGR_WORDK k; `conn:int64`;
   `word_add stackpointer (word 65808):int64`] @
  S2N_SGR_LISTVARS k @
  [`c1:num`; `bdata:int64`; `rc:int32`; `wc:int32`; `l:byte list`;
   `es:tls_exts`; `s2n_elp_mark_gcc13_O2 pt (s2n_extension_id_gcc13_O2 iana0)`;
   `h':H`; `blocks:(int64#num)list`; `cont:int64#num->num`; `m':num`;
   `pc:num`; ra; `word_add stackpointer (word 65760):int64`; `tga:int64`;
   `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
   `xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`;
   `ko:num->K`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`];;

(* The separation of the types of the list k from the bytes of the stuffer   *)
(* from the read cursor                                                      *)

let S2N_SGR_LIST_FACTS_TAC k =
  let [n; arr; tys; iana; resp; minv; recvf; mfn; wo; wl; r; e; mb; mw; merr]
    = S2N_SGR_LISTVARS k in
  let jlt = mk_comb(mk_comb(`(<):num->num->bool`,`j:num`),n) in
  let tj = mk_comb(tys,`j:num`) in
  SUBGOAL_THEN
   (mk_forall(`j:num`,mk_imp(jlt,
     list_mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
      [mk_pair(tj,`40`);
       `word_add bdata (word(val(rc:int32))):int64,val(wc:int32) - val rc`]))))
   ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SPECL [tj; `bdata:int64`; `bsize:int32`; `rc:int32`;
                        `wc:int32`] S2N_SGR_REGION_TYS) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      (match concl th with
         Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),_),
           Comb(Comb(Const("nonoverlapping",_),_),_)))) -> true
       | _ -> false) &&
      can (find_term ((=) `bsize:int32`)) (concl th) &&
      can (find_term ((=) tys)) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let S2N_SGR_LIST_ANTS_TAC k =
  let [n; arr; tys; iana; resp; minv; recvf; mfn; wo; wl; r; e; mb; mw; merr]
    = S2N_SGR_LISTVARS k in
  let tj = mk_comb(tys,`j:num`) in
  REWRITE_TAC[ALL; ALLPAIRS] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`m':num`; `c1:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `s2n_sgr_list_gcc13_O2`)) (concl th) &&
      can (find_term ((=) n)) (concl th))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term ((=) tys)) (concl th) &&
        can (find_term ((=) recvf)) (concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "nonoverlapping")) (concl th)
      then MAP_EVERY ASSUME_TAC
            (CONJUNCTS(MP (SPEC `j:num` th)
              (ASSUME (mk_comb(mk_comb(`(<):num->num->bool`,`j:num`),n)))))
      else NO_TAC) THEN
    MP_TAC(SPECL [mk_pair(tj,`40`); `stackpointer:int64`]
      S2N_SGR_TYS_STK) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        (match concl th with
           Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),_),
             Comb(Comb(Const("nonoverlapping",_),_),_)))) -> true
         | _ -> false) &&
        can (find_term ((=) `word_add bdata (word(val(rc:int32))):int64`))
            (concl th) &&
        can (find_term ((=) tys)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE
    [ASSUME `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`]
    (SPECL [`pt:num`; `iana0:int16`; `es:tls_exts`; `bdata:int64`;
            `rc:int32`; `l:byte list`] S2N_SGR_MARKED)) THEN
  ASM_REWRITE_TAC[];;

(* The constant data of the list k at the state sv from those at s0          *)

let S2N_SGR_IS_DATA_K k th =
  S2N_SGR_IS_DATA th &&
  el 1 (snd(strip_comb(concl th))) = S2N_SGR_WORDK k;;

let S2N_SGR_IS_DATA_PRES_K k th =
  S2N_SGR_IS_DATA_PRES th &&
  can (find_term ((=) (S2N_SGR_WORDK k))) (concl th);;

let S2N_SGR_DATA_FRAME_K_TAC k sb sv =
  FIRST_ASSUM(MATCH_MP_TAC o check (S2N_SGR_IS_DATA_PRES_K k)) THEN
  EXISTS_TAC sb THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[s2n_sgr_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_SGR_FRAME_FROM_TAC sb sv];;

let S2N_SGR_DATA_NOW_K_TAC k sv =
  W(fun (asl,w) ->
    let sbs = mapfilter (fun (_,th) ->
      if S2N_SGR_IS_DATA_K k th then rand(concl th) else failwith "") asl in
    if mem sv sbs then ALL_TAC else
    let sb = find (fun sb -> exists (fun (_,th) ->
                      is_frame_between sb sv th) asl) sbs in
    let dth = snd(find (fun (_,th) -> S2N_SGR_IS_DATA_K k th) asl) in
    SUBGOAL_THEN (mk_comb(rator(concl dth),sv)) ASSUME_TAC THENL
     [S2N_SGR_DATA_FRAME_K_TAC k sb sv; ALL_TAC]);;

(* The simplified forms of the test for a HelloRetryRequest                  *)

let S2N_SGR_HRR_SIMP_TAC =
  FIRST_ASSUM(fun th -> if concl th = S2N_SGR_HRR_TM
    then ASSUME_TAC(REWRITE_RULE[S2N_SGR_VAL_W32] th)
    else if concl th = mk_neg S2N_SGR_HRR_TM
    then ASSUME_TAC(REWRITE_RULE[S2N_SGR_VAL_W32] th)
    else NO_TAC);;

let S2N_SGR_LIST_CALL_TAC k ra n =
  let sv = mk_var("s"^string_of_int(n-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`read W0:armstate->int32`,sv),
                      S2N_SGR_WORDK k)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_SGR_DATA_NOW_K_TAC k sv THEN
  SUBGOAL_THEN (mk_eq(`s2n_sgr_list_gcc13_O2 hs12 c1`,mk_small_numeral k))
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_sgr_list_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SGR_LIST_FACTS_TAC k THEN
  MP_TAC(REWRITE_RULE[S2N_SGR_WSUBADD]
    (SPECL (S2N_SGR_LIST_INSTANCE k ra) S2N_SGR_PROCESS)) THEN
  ANTS_TAC THENL [S2N_SGR_LIST_ANTS_TAC k; ALL_TAC] THEN
  DISCH_THEN(fun th -> S2N_ERGA_SUB_TAC (S2N_SGR_EXEC, th) [] n);;

(* ------------------------------------------------------------------------- *)
(* A call of a function that allocates: S2N_ERGA_SUB_TAC with the constant   *)
(* data of the three lists carried over it (derived at the state before the  *)
(* call and, from the frame of the callee, after it).                        *)
(* ------------------------------------------------------------------------- *)

(* The data of the three lists at the state sv, from those at a state sb,    *)
(* by the frame of the function between them (proved once)                   *)

let S2N_SGR_FRAME_TM sb sv =
  vsubst [sb,`sb:armstate`; sv,`sv:armstate`]
   `s2n_sgr_frame_gcc13_O2 (word_add stackpointer (word 66512)) stuffer conn
     ka kl tlsb regions sb sv`;;

let S2N_SGR_DATA_FROM_TAC sb sv =
  SUBGOAL_THEN (S2N_SGR_FRAME_TM sb sv) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_sgr_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_SGR_FRAME_FROM_TAC sb sv;
    ALL_TAC] THEN
  MAP_EVERY (fun k ->
    W(fun (asl,w) ->
      let dth = snd(find (fun (_,th) ->
        S2N_SGR_IS_DATA_K k th && rand(concl th) = sb) asl) in
      SUBGOAL_THEN (mk_comb(rator(concl dth),sv)) ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (S2N_SGR_IS_DATA_PRES_K k)) THEN
        EXISTS_TAC sb THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC])) [1;2;3];;

let S2N_SGR_DATA_NOW_ALL_TAC sv =
  W(fun (asl,w) ->
    let sbs = mapfilter (fun (_,th) ->
      if S2N_SGR_IS_DATA_K 1 th then rand(concl th) else failwith "") asl in
    if mem sv sbs then ALL_TAC else
    let sb = find (fun sb -> exists (fun (_,th) ->
                      is_frame_between sb sv th) asl) sbs in
    S2N_SGR_DATA_FROM_TAC sb sv);;

let S2N_SGR_SUB_DATA_TAC (execth,subth) =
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
    let th0 = SPECL ilist subth in
    S2N_SGR_DATA_NOW_ALL_TAC sv THEN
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
    S2N_SGR_DATA_FROM_TAC sv sv' THEN
    S2N_ERGA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ERGA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* The end of the function after the call for the list k that fails (the     *)
(* error of its call i) or succeeds (the bytes c2 of the connection)         *)

let S2N_SGR_PICK_TAC k =
  if k = 1 then DISJ1_TAC
  else if k = 2 then DISJ2_TAC THEN DISJ1_TAC
  else DISJ2_TAC THEN DISJ2_TAC;;

let S2N_SGR_LIST_ERR_END_TAC k =
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`m':num`; `c1:num`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ1_TAC THEN EXISTS_TAC `e:num` THEN REWRITE_TAC[] THEN
  S2N_SGR_PICK_TAC k THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_sgr_lerr_gcc13_O2] THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `m:num`; `c:num`] THEN ASM_REWRITE_TAC[];;

let S2N_SGR_LIST_OK_END_TAC k =
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`m':num`; `c1:num`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ2_TAC THEN EXISTS_TAC `c1':num` THEN
  REWRITE_TAC[s2n_sgr_lok_gcc13_O2] THEN ASM_REWRITE_TAC[];;

(* The byte of the server protocol version and its comparison with 33 (the   *)
(* B.HI after CMP #33)                                                       *)

let S2N_SGR_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_SGR_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SGR_ZX8_64_32 = prove
 (`!b:byte. word_zx(word_zx b:int64):int32 = word_zx b`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SGR_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SGR_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

let S2N_SGR_BYTE_FIELD_TAC =
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhand(concl th) = `read (memory :> bytes(conn:int64,4280)) s32` &&
      rand(concl th) = `c1:num`
    then ASSUME_TAC(MATCH_MP S2N_SGR_READ_BYTE_OF
      (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
        `162 + 1 <= 4280`))))
    else NO_TAC);;

let S2N_SGR_LIST_FINISH_TAC k =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN STRIP_TAC THENL
   [S2N_SGR_END_TAC THEN S2N_SGR_LIST_ERR_END_TAC k;
    S2N_SGR_END_TAC THEN S2N_SGR_LIST_OK_END_TAC k];;

let S2N_SGR_SV_ERR_END_TAC =
  S2N_SGR_END_TAC THEN
  DISJ1_TAC THEN EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Decoded extensions: the path to the call for the supported_versions       *)
(* extension, the call (its error ends the function), the call of            *)
(* s2n_is_hello_retry_message, and the call for the list that the function   *)
(* chooses (1 for a HelloRetryRequest, 3 for TLS 1.3 and 2 otherwise).       *)
(* ------------------------------------------------------------------------- *)

let S2N_SGR_RA1 = `word(pc + 549608):int64`;;
let S2N_SGR_RA2 = `word(pc + 549536):int64`;;
let S2N_SGR_RA3 = `word(pc + 549568):int64`;;

let S2N_SGR_SV_CALL_TAC =
  S2N_SGR_STUFFER_FACTS_TAC THEN
  MP_TAC(REWRITE_RULE[S2N_SGR_WSUBADD2]
    (SPECL S2N_SGR_SVINSTANCE S2N_SGR_SVCALL)) THEN
  ANTS_TAC THENL [S2N_SGR_SVANTS2_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> S2N_SGR_SUB_DATA_TAC (S2N_SGR_EXEC, th) [] 28);;

let S2N_SGR_AFTER_HRR_TAC =
  S2N_SGR_BYTE_FIELD_TAC THEN
  ARM_STEPS_TAC S2N_SGR_EXEC (33--38) THEN S2N_SGR_HRR_SIMP_TAC THEN
  ASM_CASES_TAC `33 < s2n_elp_bytes_gcc13_O2 c1 162 1` THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SGR_ZX8_64_32; S2N_SGR_HI33;
             S2N_SGR_ZX8; S2N_SGR_VAL_W8] THEN
  ARM_STEPS_TAC S2N_SGR_EXEC (39--40) THENL
   [S2N_SGR_LIST_CALL_TAC 3 S2N_SGR_RA3 41 THEN S2N_SGR_LIST_FINISH_TAC 3;
    S2N_SGR_LIST_CALL_TAC 2 S2N_SGR_RA2 41 THEN S2N_SGR_LIST_FINISH_TAC 2];;

let S2N_SGR_SOME_TAC =
  S2N_SGR_SOME_PRE_TAC THEN S2N_SGR_SV_CALL_TAC THENL
   [S2N_SGR_HRR_CALL_TAC THEN S2N_SGR_HRR_SPLIT_TAC THENL
     [ARM_STEPS_TAC S2N_SGR_EXEC (33--37) THEN S2N_SGR_HRR_SIMP_TAC THEN
      S2N_SGR_LIST_CALL_TAC 1 S2N_SGR_RA1 38 THEN S2N_SGR_LIST_FINISH_TAC 1;
      S2N_SGR_AFTER_HRR_TAC];
    S2N_SGR_SV_ERR_END_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_EXTENSIONS_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_EXTENSIONS_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SGR_SETUP_TAC THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THENL
   [S2N_SGR_NULL_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(stuffer:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(bdata:int64) + val(wc:int32) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_get_extension_list_gcc13_O2")) (concl th)))
  THENL [S2N_SGR_NONE_TAC; S2N_SGR_SOME_TAC]);;
