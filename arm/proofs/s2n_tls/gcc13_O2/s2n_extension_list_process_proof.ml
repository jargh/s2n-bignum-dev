(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_list_process_spec.ml. The calls of  *)
(* s2n_extension_process are proved by the loop lemma S2N_ELP_LOOP, from the *)
(* load of the array for the type i (at 0x44ae0) to the return, by induction *)
(* on the number k = n - i - 1 of the types after i: the call fails, and the *)
(* function returns -1 with the error of the call, which is the error of the *)
(* list (S2N_ELP_ERROR_STAYS), or it succeeds and the code reloads the       *)
(* count, then returns 0 for i + 1 = n or comes back to 0x44ae0 with i + 1,  *)
(* where the induction hypothesis is used as a big step. Each call is the    *)
(* big step S2N_ELP_CALL, a corollary of the theorem of                      *)
(* s2n_extension_process whose cases are merged into an error or a success   *)
(* that leaves the connection and the table as s2n_elp_call_conn_gcc13_O2    *)
(* and s2n_elp_mark_gcc13_O2 compute them from their bytes before the call,  *)
(* in one frame for all the calls (the whole connection and table).          *)
(*                                                                           *)
(* In the corollary, the bytes of the connection after a call that writes    *)
(* the region of the callbacks or a bitmap are reassembled from the parts    *)
(* that the call leaves (which the simulation carries over the call) and     *)
(* those that it writes (S2N_ELP_CONN_BELOW and S2N_ELP_CONN_ABOVE, by       *)
(* splitting the read at the boundaries of the parts and evaluating the      *)
(* bytes of the puts); the table likewise around the processed byte of the   *)
(* entry. The bounds of the bytes are kept as s2n_elp_fits_gcc13_O2 facts,   *)
(* as the arithmetic of NONOVERLAPPING_TAC would expand 2 EXP (8 * 4280)     *)
(* into a numeral at every check. For a table inside the connection (ins),   *)
(* the corollary splits on the case: the connection is then reassembled      *)
(* around the table (S2N_ELP_CONN_IN_TABLE, and S2N_ELP_CONN_IN_BELOW, _MID  *)
(* and _ABOVE for a region below the bitmaps, between them and the table, or *)
(* above the table), from the parts of the connection outside the table,     *)
(* which are disjoint from the table (S2N_ELP_IN_DISJOINT), and the table    *)
(* after the call.                                                           *)
(*                                                                           *)
(* The constant data (the entry of the list, the array, the types, the data  *)
(* of their entries and the table of the ids) are quantified facts, which    *)
(* the simulation drops at the calls; as in                                  *)
(* s2n_extension_list_send_proof.ml, the loop lemma takes them as the        *)
(* predicate s2n_elp_data_gcc13_O2 of the state with a hypothesis that its   *)
(* frame preserves it (S2N_ELP_DATA_PRESERVED), and the facts at a state are *)
(* derived from those at s0 and the frame of the path so far.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ELP_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_list_process"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory: reads of parts of a region whose bytes    *)
(* are known, words read from bytes, and the bytes of s2n_elp_put.           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_ELP_READ_WORDS = prove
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

let S2N_ELP_BYTES_BOUND = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 2 EXP (8 * l)`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_ELP_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_elp_bytes_gcc13_O2 y p (k + m) =
     s2n_elp_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_elp_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_ELP_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_elp_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1; MOD_LT]);;

let S2N_ELP_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_ELP_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_ELP_PUT_PARTS = prove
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

let S2N_ELP_BYTES_PUT = prove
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
  REWRITE_TAC[S2N_ELP_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_ELP_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_ELP_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_ELP_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_ELP_PUT_PARTS]]);;

let S2N_ELP_PUT_BOUND = prove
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
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_ELP_PUT_PARTS] THEN
  MESON_TAC[]);;

let S2N_ELP_READ_SPLIT = prove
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
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_ELP_BYTES_SPLIT]);;

(* ------------------------------------------------------------------------- *)
(* The internal ids of the extension types (as in                            *)
(* s2n_extension_process_proof.ml): the id of a supported type is below      *)
(* 21, and that of an unsupported type is 21.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_INDEX = prove
 (`!(t:int16) l.
     (s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l) /\
     (~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; CONJUNCT1 LT] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `t:int16 = h` THEN ASM_REWRITE_TAC[LT_0; LT_SUC; SUC_INJ]);;

let S2N_ELP_ID = prove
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
  ASM_MESON_TAC[S2N_ELP_INDEX]);;

(* ------------------------------------------------------------------------- *)
(* Reassembling a region from its parts after a call: linear arithmetic      *)
(* on the assumptions that mention no state, word or power (the bounds       *)
(* 2 EXP (8 * 4280) would be expanded into numerals), the bytes of puts      *)
(* with the side conditions proved by it, and the split of a read at the     *)
(* boundaries of the parts.                                                  *)
(* ------------------------------------------------------------------------- *)

let (S2N_ELP_ARITH_TAC:tactic) =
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

(* The bytes of puts, with the side conditions proved by S2N_ELP_ARITH_TAC   *)

let S2N_ELP_BYTES_PUT_TAC =
  let c1,c23 = CONJ_PAIR S2N_ELP_BYTES_PUT in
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
                [S2N_ELP_ARITH_TAC;
                 DISCH_THEN(fun th ->
                   REWRITE_TAC[MATCH_MP (SPECL [x;k;l;v;p;m] c1) th])]
    and try2 = SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
                               (mk_binop `(+):num->num->num` k l) p) MP_TAC
               THENL
                [S2N_ELP_ARITH_TAC;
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

let S2N_ELP_SPLIT_TAC =
  let rec tac pieces (asl,w) =
    match pieces with
      [] -> ALL_TAC (asl,w)
    | [b,l] ->
        let lt = lhand w in
        let comp = rand(rator lt) in
        let pr = rand(rand comp) in
        let len = rand pr in
        (SUBGOAL_THEN (mk_eq(len,l)) MP_TAC THENL
          [S2N_ELP_ARITH_TAC; DISCH_THEN SUBST1_TAC]) (asl,w)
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
        let th = SPECL [a; y; b; l; m; s] S2N_ELP_READ_SPLIT in
        let eq1 = mk_eq(mk_binop `(+):num->num->num` l m, len)
        and eq2 = mk_eq(mk_binop `(+):num->num->num` b l, b') in
        let arith_then tm k =
          if lhs tm = rhs tm then k []
          else SUBGOAL_THEN tm MP_TAC THENL
                [S2N_ELP_ARITH_TAC; DISCH_THEN(fun th -> k [th])] in
        (arith_then eq1 (fun e1 ->
          arith_then eq2 (fun e2 ->
            MATCH_MP_TAC (REWRITE_RULE(e1 @ e2) th) THEN
            CONJ_TAC THENL [ALL_TAC; tac rest]))) (asl,w) in
  tac;;

let S2N_ELP_PUT_SAME = prove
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

let S2N_ELP_READ_BOUND = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v ==> v < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

let S2N_ELP_PIECE_TAC y =
  EXPAND_TAC y THEN S2N_ELP_BYTES_PUT_TAC THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  W(fun (asl,w) ->
    let bnds = mapfilter (fun (_,th) -> MATCH_MP S2N_ELP_READ_BOUND th) asl in
    ASM_SIMP_TAC(MOD_LT :: bnds));;

(* ------------------------------------------------------------------------- *)
(* The connection from its six parts around the region (conn + wo,wl)        *)
(* and the bitmaps of the requests and responses received (3 bytes at 83     *)
(* and 86), for a region below or above the 9 bytes of the bitmaps from      *)
(* 80, and the table from its parts around the processed byte of an          *)
(* entry.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_CONN_BELOW = prove
 (`!(conn:int64) c wo wl v x z s.
     wo + wl <= 80 /\ c < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,wo)) s = s2n_elp_bytes_gcc13_O2 c 0 wo /\
     read (memory :> bytes(word_add conn (word wo),wl)) s = v /\
     read (memory :> bytes(word_add conn (word(wo + wl)),83 - (wo + wl))) s =
     s2n_elp_bytes_gcc13_O2 c (wo + wl) (83 - (wo + wl)) /\
     read (memory :> bytes(word_add conn (word 83),3)) s = x /\
     read (memory :> bytes(word_add conn (word 86),3)) s = z /\
     read (memory :> bytes(word_add conn (word 89),4191)) s =
     s2n_elp_bytes_gcc13_O2 c 89 4191
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
          86 3 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `y = s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
          86 3 z` THEN
  SUBGOAL_THEN `y < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    REPEAT(MATCH_MP_TAC S2N_ELP_PUT_BOUND THEN CONJ_TAC THENL
            [ALL_TAC; S2N_ELP_ARITH_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_ELP_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (conn:int64) (word 0) = conn`)) THEN
  SUBST1_TAC(ARITH_RULE `4280 = 4280 - 0`) THEN
  S2N_ELP_SPLIT_TAC [`0`,`wo:num`; `wo:num`,`wl:num`;
                     `wo + wl:num`,`83 - (wo + wl):num`;
                     `83`,`3`; `86`,`3`; `89`,`4191`] THEN
  S2N_ELP_PIECE_TAC "y");;

let S2N_ELP_CONN_ABOVE = prove
 (`!(conn:int64) c wo wl v x z s.
     89 <= wo /\ wo + wl <= 4280 /\ c < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,83)) s = s2n_elp_bytes_gcc13_O2 c 0 83 /\
     read (memory :> bytes(word_add conn (word 83),3)) s = x /\
     read (memory :> bytes(word_add conn (word 86),3)) s = z /\
     read (memory :> bytes(word_add conn (word 89),wo - 89)) s =
     s2n_elp_bytes_gcc13_O2 c 89 (wo - 89) /\
     read (memory :> bytes(word_add conn (word wo),wl)) s = v /\
     read (memory :> bytes(word_add conn (word(wo + wl)),4280 - (wo + wl))) s =
     s2n_elp_bytes_gcc13_O2 c (wo + wl) (4280 - (wo + wl))
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
          86 3 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `y = s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
          86 3 z` THEN
  SUBGOAL_THEN `y < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    REPEAT(MATCH_MP_TAC S2N_ELP_PUT_BOUND THEN CONJ_TAC THENL
            [ALL_TAC; S2N_ELP_ARITH_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_ELP_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (conn:int64) (word 0) = conn`)) THEN
  SUBST1_TAC(ARITH_RULE `4280 = 4280 - 0`) THEN
  S2N_ELP_SPLIT_TAC [`0`,`83`; `83`,`3`; `86`,`3`; `89`,`wo - 89:num`;
                     `wo:num`,`wl:num`;
                     `wo + wl:num`,`4280 - (wo + wl):num`] THEN
  S2N_ELP_PIECE_TAC "y");;

(* The connection with the table inside it (at 2808, 704 bytes): the table   *)
(* changed only, or the table, the region (below the bitmaps, between them   *)
(* and the table, or above the table) and the bitmaps changed                *)

let S2N_ELP_CONN_IN_TABLE = prove
 (`!(conn:int64) c w s.
     c < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,2808)) s = s2n_elp_bytes_gcc13_O2 c 0 2808 /\
     read (memory :> bytes(word_add conn (word 2808),704)) s = w /\
     read (memory :> bytes(word_add conn (word 3512),768)) s =
     s2n_elp_bytes_gcc13_O2 c 3512 768
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_elp_put_gcc13_O2 c 2808 704 w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `y = s2n_elp_put_gcc13_O2 c 2808 704 w` THEN
  SUBGOAL_THEN `y < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC S2N_ELP_PUT_BOUND THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_ELP_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (conn:int64) (word 0) = conn`)) THEN
  SUBST1_TAC(ARITH_RULE `4280 = 4280 - 0`) THEN
  S2N_ELP_SPLIT_TAC [`0`,`2808`; `2808`,`704`; `3512`,`768`] THEN
  S2N_ELP_PIECE_TAC "y");;

let S2N_ELP_CONN_IN_BELOW = prove
 (`!(conn:int64) c wo wl v x z w s.
     wo + wl <= 80 /\ c < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,wo)) s = s2n_elp_bytes_gcc13_O2 c 0 wo /\
     read (memory :> bytes(word_add conn (word wo),wl)) s = v /\
     read (memory :> bytes(word_add conn (word(wo + wl)),83 - (wo + wl))) s =
     s2n_elp_bytes_gcc13_O2 c (wo + wl) (83 - (wo + wl)) /\
     read (memory :> bytes(word_add conn (word 83),3)) s = x /\
     read (memory :> bytes(word_add conn (word 86),3)) s = z /\
     read (memory :> bytes(word_add conn (word 89),2719)) s =
     s2n_elp_bytes_gcc13_O2 c 89 2719 /\
     read (memory :> bytes(word_add conn (word 2808),704)) s = w /\
     read (memory :> bytes(word_add conn (word 3512),768)) s =
     s2n_elp_bytes_gcc13_O2 c 3512 768
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2
            (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
            86 3 z)
          2808 704 w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `y = s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2
            (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
            86 3 z)
          2808 704 w` THEN
  SUBGOAL_THEN `y < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    REPEAT(MATCH_MP_TAC S2N_ELP_PUT_BOUND THEN CONJ_TAC THENL
            [ALL_TAC; S2N_ELP_ARITH_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_ELP_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (conn:int64) (word 0) = conn`)) THEN
  SUBST1_TAC(ARITH_RULE `4280 = 4280 - 0`) THEN
  S2N_ELP_SPLIT_TAC [`0`,`wo:num`; `wo:num`,`wl:num`;
                     `wo + wl:num`,`83 - (wo + wl):num`;
                     `83`,`3`; `86`,`3`; `89`,`2719`; `2808`,`704`;
                     `3512`,`768`] THEN
  S2N_ELP_PIECE_TAC "y");;

let S2N_ELP_CONN_IN_MID = prove
 (`!(conn:int64) c wo wl v x z w s.
     89 <= wo /\ wo + wl <= 2808 /\ c < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,83)) s = s2n_elp_bytes_gcc13_O2 c 0 83 /\
     read (memory :> bytes(word_add conn (word 83),3)) s = x /\
     read (memory :> bytes(word_add conn (word 86),3)) s = z /\
     read (memory :> bytes(word_add conn (word 89),wo - 89)) s =
     s2n_elp_bytes_gcc13_O2 c 89 (wo - 89) /\
     read (memory :> bytes(word_add conn (word wo),wl)) s = v /\
     read (memory :> bytes(word_add conn (word(wo + wl)),2808 - (wo + wl))) s =
     s2n_elp_bytes_gcc13_O2 c (wo + wl) (2808 - (wo + wl)) /\
     read (memory :> bytes(word_add conn (word 2808),704)) s = w /\
     read (memory :> bytes(word_add conn (word 3512),768)) s =
     s2n_elp_bytes_gcc13_O2 c 3512 768
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2
            (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
            86 3 z)
          2808 704 w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `y = s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2
            (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
            86 3 z)
          2808 704 w` THEN
  SUBGOAL_THEN `y < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    REPEAT(MATCH_MP_TAC S2N_ELP_PUT_BOUND THEN CONJ_TAC THENL
            [ALL_TAC; S2N_ELP_ARITH_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_ELP_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (conn:int64) (word 0) = conn`)) THEN
  SUBST1_TAC(ARITH_RULE `4280 = 4280 - 0`) THEN
  S2N_ELP_SPLIT_TAC [`0`,`83`; `83`,`3`; `86`,`3`; `89`,`wo - 89:num`;
                     `wo:num`,`wl:num`;
                     `wo + wl:num`,`2808 - (wo + wl):num`;
                     `2808`,`704`; `3512`,`768`] THEN
  S2N_ELP_PIECE_TAC "y");;

let S2N_ELP_CONN_IN_ABOVE = prove
 (`!(conn:int64) c wo wl v x z w s.
     3512 <= wo /\ wo + wl <= 4280 /\ c < 2 EXP (8 * 4280) /\
     read (memory :> bytes(conn,83)) s = s2n_elp_bytes_gcc13_O2 c 0 83 /\
     read (memory :> bytes(word_add conn (word 83),3)) s = x /\
     read (memory :> bytes(word_add conn (word 86),3)) s = z /\
     read (memory :> bytes(word_add conn (word 89),2719)) s =
     s2n_elp_bytes_gcc13_O2 c 89 2719 /\
     read (memory :> bytes(word_add conn (word 2808),704)) s = w /\
     read (memory :> bytes(word_add conn (word 3512),wo - 3512)) s =
     s2n_elp_bytes_gcc13_O2 c 3512 (wo - 3512) /\
     read (memory :> bytes(word_add conn (word wo),wl)) s = v /\
     read (memory :> bytes(word_add conn (word(wo + wl)),4280 - (wo + wl))) s =
     s2n_elp_bytes_gcc13_O2 c (wo + wl) (4280 - (wo + wl))
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2
            (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
            86 3 z)
          2808 704 w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `y = s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2
            (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3 x)
            86 3 z)
          2808 704 w` THEN
  SUBGOAL_THEN `y < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    REPEAT(MATCH_MP_TAC S2N_ELP_PUT_BOUND THEN CONJ_TAC THENL
            [ALL_TAC; S2N_ELP_ARITH_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_ELP_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (conn:int64) (word 0) = conn`)) THEN
  SUBST1_TAC(ARITH_RULE `4280 = 4280 - 0`) THEN
  S2N_ELP_SPLIT_TAC [`0`,`83`; `83`,`3`; `86`,`3`; `89`,`2719`;
                     `2808`,`704`; `3512`,`wo - 3512:num`;
                     `wo:num`,`wl:num`;
                     `wo + wl:num`,`4280 - (wo + wl):num`] THEN
  S2N_ELP_PIECE_TAC "y");;

let S2N_ELP_TABLE_PUT = prove
 (`!(parsed:int64) t q v s.
     q + 1 <= 704 /\ t < 2 EXP (8 * 704) /\
     read (memory :> bytes(parsed,q)) s = s2n_elp_bytes_gcc13_O2 t 0 q /\
     read (memory :> bytes(word_add parsed (word q),1)) s = v /\
     read (memory :> bytes(word_add parsed (word(q + 1)),704 - (q + 1))) s =
     s2n_elp_bytes_gcc13_O2 t (q + 1) (704 - (q + 1))
     ==> read (memory :> bytes(parsed,704)) s = s2n_elp_put_gcc13_O2 t q 1 v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `y = s2n_elp_put_gcc13_O2 t q 1 v` THEN
  SUBGOAL_THEN `y < 2 EXP (8 * 704)` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC S2N_ELP_PUT_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_ELP_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (parsed:int64) (word 0) = parsed`)) THEN
  SUBST1_TAC(ARITH_RULE `704 = 704 - 0`) THEN
  S2N_ELP_SPLIT_TAC [`0`,`q:num`; `q:num`,`1`;
                     `q + 1`,`704 - (q + 1)`] THEN
  S2N_ELP_PIECE_TAC "y");;

let S2N_ELP_BYTES8_TO_1 = prove
 (`!(a:int64) w s. read (memory :> bytes8 a) s = w
                   ==> read (memory :> bytes(a,1)) s = val w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_ELP_READ_WORDS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_ELP_OR1 = prove
 (`!p:byte. bit 0 p ==> word_or p (word 1) = p`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; DIMINDEX_8] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_ELP_PUT_BITMAPS_SAME = prove
 (`!c wo wl v.
     wo + wl <= 83 \/ 89 <= wo
     ==> s2n_elp_put_gcc13_O2
          (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 c wo wl v) 83 3
            (s2n_elp_bytes_gcc13_O2 c 83 3))
          86 3 (s2n_elp_bytes_gcc13_O2 c 86 3) =
         s2n_elp_put_gcc13_O2 c wo wl v`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> DISJ_CASES_TAC th THEN
  (ABBREV_TAC `y = s2n_elp_put_gcc13_O2 c wo wl v` THEN
   SUBGOAL_THEN
    `s2n_elp_bytes_gcc13_O2 c 83 3 = s2n_elp_bytes_gcc13_O2 y 83 3 /\
     s2n_elp_bytes_gcc13_O2 c 86 3 =
     s2n_elp_bytes_gcc13_O2
      (s2n_elp_put_gcc13_O2 y 83 3 (s2n_elp_bytes_gcc13_O2 y 83 3)) 86 3`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
    [REWRITE_TAC[S2N_ELP_PUT_SAME] THEN EXPAND_TAC "y" THEN
     S2N_ELP_BYTES_PUT_TAC THEN REWRITE_TAC[];
     REWRITE_TAC[S2N_ELP_PUT_SAME]])));;

(* ------------------------------------------------------------------------- *)
(* The merged corollary of the theorem of s2n_extension_process for one      *)
(* type: either the error of s2n_elp_call_error_gcc13_O2, or the success,    *)
(* with the connection and the table as s2n_elp_call_conn_gcc13_O2 and       *)
(* s2n_elp_mark_gcc13_O2 give them, in one frame (the whole connection       *)
(* and table). The region of the callbacks is (conn + wo,wl), its            *)
(* contents the bytes of c there.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_CALL_STMT =
 `!ext conn parsed ins iana resp minv recvf mfn wo wl d b cw' err mb mw' merr
   c t pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (MEM iana s2n_supported_extensions_gcc13_O2
      ==> (~(recvf = word 0)
           ==> s2n_extension_recv_recv_contract_gcc13_O2 recvf 512 pc
                tga mmf msf tlsb ea el ev conn c (word_add conn (word wo)) wl
                (s2n_elp_bytes_gcc13_O2 c wo wl) d b cw' err) /\
          (~(mfn = word 0)
           ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2 mfn 256
                pc tga mmf msf tlsb ea el ev conn c (word_add conn (word wo))
                wl (s2n_elp_bytes_gcc13_O2 c wo wl) mb mw' merr)) /\
     ~(ext = word 0) /\ ~(conn = word 0) /\ ~(parsed = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     wo + wl <= s2n_connection_size /\
     (wo + wl <= s2n_connection__extension_requests_sent \/
      s2n_connection__extension_requests_sent + 9 <= wo) /\
     (if ins
      then parsed =
           word_add conn (word s2n_connection__client_hello__extensions)
      else nonoverlapping (parsed,s2n_parsed_extensions_list_size)
            (conn,s2n_connection_size)) /\
     (ins
      ==> wo + wl <= s2n_connection__client_hello__extensions \/
          s2n_connection__client_hello__extensions +
          s2n_parsed_extensions_list_size <= wo) /\
     ALL (nonoverlapping (word_sub stackpointer (word 672),672))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (ext,40))
         [word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
          conn,s2n_connection_size; parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
          ea,el] /\
     (MEM iana s2n_supported_extensions_gcc13_O2
      ==> (s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana) =
           word 0
           ==> val(s2n_elp_psize_gcc13_O2 t
                    (s2n_extension_id_gcc13_O2 iana)) = 0) /\
          val(s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana)) +
          val(s2n_elp_psize_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana)) <
          2 EXP 64 /\
          ALL (nonoverlapping
                (s2n_elp_pdata_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana),
                 val(s2n_elp_psize_gcc13_O2 t
                      (s2n_extension_id_gcc13_O2 iana))))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size])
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
               (MEM iana s2n_supported_extensions_gcc13_O2
                ==> read (memory :> bytelist
                       (s2n_elp_pdata_gcc13_O2 t
                         (s2n_extension_id_gcc13_O2 iana),
                        val(s2n_elp_psize_gcc13_O2 t
                             (s2n_extension_id_gcc13_O2 iana)))) s = d) /\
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
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if s2n_elp_call_error_gcc13_O2 iana resp minv recvf mfn b err
                     mb merr c t = NONE
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes(conn,s2n_connection_size)) s =
                  s2n_elp_with_table_gcc13_O2 ins
                   (s2n_elp_call_conn_gcc13_O2 iana resp minv wo wl cw' mw' c
                     t)
                   (s2n_elp_mark_gcc13_O2 t
                     (s2n_extension_id_gcc13_O2 iana)) /\
                  read (memory :> bytes(parsed,
                                        s2n_parsed_extensions_list_size)) s =
                  s2n_elp_mark_gcc13_O2 t (s2n_extension_id_gcc13_O2 iana)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_elp_code_gcc13_O2
                        (s2n_elp_call_error_gcc13_O2 iana resp minv recvf mfn
                          b err mb merr c t))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 672),672);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The facts of the precondition of s2n_extension_process from the bytes     *)
(* c of the connection and t of the table at s0, the parts of the table      *)
(* around the processed byte, and the table after the call from them.        *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_READ_BYTES_ALT = prove
 (`!(a:int64) n X s.
     read (memory :> bytes(a,n)) s = X
     ==> (!k m. k + m <= n
                ==> read (memory :> bytes(word_add a (word k),m)) s =
                    s2n_elp_bytes_gcc13_O2 X k m) /\
         (!m. m <= n
              ==> read (memory :> bytes(a,m)) s =
                  s2n_elp_bytes_gcc13_O2 X 0 m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC S2N_ELP_READ_BYTES THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`a:int64`; `n:num`; `X:num`; `0`; `m:num`; `s:armstate`]
      S2N_ELP_READ_BYTES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0]]);;

(* A read of bytes of the connection or of the table at s0 from its bytes    *)

let S2N_ELP_PIECE_FACT_TAC =
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP S2N_ELP_READ_BYTES_ALT th in
    FIRST [MATCH_MP_TAC (CONJUNCT1 th'); MATCH_MP_TAC (CONJUNCT2 th')]) THEN
  S2N_ELP_ARITH_TAC;;

(* The bounds of the bytes of the connection and of the table, in a form     *)
(* that NONOVERLAPPING_TAC's arithmetic leaves alone (it would expand the    *)
(* powers 2 EXP (8 * 4280) into numerals)                                    *)

let s2n_elp_fits_gcc13_O2 = new_definition
 `s2n_elp_fits_gcc13_O2 (x:num) (n:num) <=> x < 2 EXP (8 * n)`;;

let S2N_ELP_READ_FITS = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v
                     ==> s2n_elp_fits_gcc13_O2 v n`,
  REWRITE_TAC[s2n_elp_fits_gcc13_O2; S2N_ELP_READ_BOUND]);;

(* The facts of the precondition of s2n_extension_process at s0, with the    *)
(* bounds of the bytes c and t                                               *)

let S2N_ELP_CALL_FACTS_TAC =
  MAP_EVERY (fun v -> FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = v &&
       can (find_term ((=) `memory`)) (concl th)
    then ASSUME_TAC(MATCH_MP S2N_ELP_READ_FITS th) else NO_TAC))
   [`c:num`; `t:num`] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8(word_add conn (word 163))) s0 = av /\
    read (memory :> bytes(word_add conn (word 80),3)) s0 = snt /\
    read (memory :> bytes(word_add conn (word 83),3)) s0 = rcv /\
    read (memory :> bytes(word_add conn (word 86),3)) s0 = rsp /\
    read (memory :> bytes(word_add conn (word wo),wl)) s0 = cw /\
    read (memory :> bytes64(word_add parsed (word(32 * e)))) s0 = pdata /\
    read (memory :> bytes32(word_add (word_add parsed (word(32 * e)))
                             (word 8))) s0 = psize /\
    read (memory :> bytes16(word_add (word_add parsed (word(32 * e)))
                             (word 24))) s0 = ptype /\
    read (memory :> bytes8(word_add (word_add parsed (word(32 * e)))
                            (word 28))) s0 = pproc`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC
     ["av"; "snt"; "rcv"; "rsp"; "cw"; "pdata"; "psize"; "ptype"; "pproc"] THEN
    REWRITE_TAC[s2n_elp_av_gcc13_O2; s2n_elp_pdata_gcc13_O2;
                s2n_elp_psize_gcc13_O2; s2n_elp_ptype_gcc13_O2;
                s2n_elp_pproc_gcc13_O2] THEN
    REWRITE_TAC[S2N_ELP_READ_WORDS; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN TRY AP_TERM_TAC THEN S2N_ELP_PIECE_FACT_TAC;
    ALL_TAC];;

let S2N_ELP_ENSURES_TAC ttac =
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
           (concl th) then ttac th else NO_TAC);;

let S2N_ELP_TABLE_PIECES_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(parsed,32 * e + 28)) s0 =
    s2n_elp_bytes_gcc13_O2 t 0 (32 * e + 28) /\
    read (memory :> bytes(word_add parsed (word((32 * e + 28) + 1)),
                          704 - ((32 * e + 28) + 1))) s0 =
    s2n_elp_bytes_gcc13_O2 t ((32 * e + 28) + 1) (704 - ((32 * e + 28) + 1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN S2N_ELP_PIECE_FACT_TAC; ALL_TAC];;

let S2N_ELP_TABLE_JOIN_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in is_eq c &&
      (match lhand c with
         Comb(Comb(Const("read",_),comp),s') ->
           s' = s && comp =
           `memory :> bytes8(word_add (word_add parsed (word(32 * e)))
                                      (word 28))`
       | _ -> false))) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    DISCH_THEN(fun th ->
      let th' = MATCH_MP S2N_ELP_BYTES8_TO_1 th in
      let v = rand(concl th') in
      ASSUME_TAC th' THEN
      MP_TAC(SPECL [`parsed:int64`; `t:num`; `32 * e + 28`; v; s]
        S2N_ELP_TABLE_PUT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM s2n_elp_fits_gcc13_O2] THEN S2N_ELP_ARITH_TAC;
      DISCH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For an unsupported type no callback is called: the contracts for the      *)
(* region (word pc,1), which overlaps the image, hold vacuously.             *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_NOT_NONOVERLAPPING = prove
 (`!(a:int64) n. ~(n = 0) ==> ~nonoverlapping (a,1) (a,n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
  REWRITE_TAC[CONG_REFL] THEN ASM_ARITH_TAC);;

let S2N_ELP_CONTRACTS_VACUOUS = prove
 (`!f n pc tga mmf msf tlsb ea el ev conn cc cw d b cw' err mb mw' merr.
     s2n_extension_recv_recv_contract_gcc13_O2 f n pc tga mmf msf tlsb ea el
      ev conn cc (word pc) 1 cw d b cw' err /\
     s2n_extension_is_missing_if_missing_contract_gcc13_O2 f n pc tga mmf msf
      tlsb ea el ev conn cc (word pc) 1 cw mb mw' merr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2;
              s2n_extension_is_missing_if_missing_contract_gcc13_O2; ALL] THEN
  MP_TAC(SPECL [`word pc:int64`; `libs2n_size:num`]
    S2N_ELP_NOT_NONOVERLAPPING) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The instance of the theorem of s2n_extension_process for a supported      *)
(* type, with the fields of the entry, the version, the bitmaps and the      *)
(* region abbreviated.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_NONOVERLAPPING_TAC =
  NONOVERLAPPING_TAC ORELSE
  (REPEAT(FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
     can (find_term ((=) `wo:num`)) (concl th)))) THEN
   (NONOVERLAPPING_TAC ORELSE
    (MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_ELP_ARITH_TAC)));;

let S2N_ELP_CALL_SETUP_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) = `MEM (iana:int16) s2n_supported_extensions_gcc13_O2`))
   THEN ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_ELP_ID]; ALL_TAC] THEN
  ABBREV_TAC `e = s2n_extension_id_gcc13_O2 iana` THEN
  ABBREV_TAC `pdata = s2n_elp_pdata_gcc13_O2 t e` THEN
  ABBREV_TAC `psize = s2n_elp_psize_gcc13_O2 t e` THEN
  ABBREV_TAC `ptype = s2n_elp_ptype_gcc13_O2 t e` THEN
  ABBREV_TAC `pproc = s2n_elp_pproc_gcc13_O2 t e` THEN
  ABBREV_TAC `av = s2n_elp_av_gcc13_O2 c` THEN
  ABBREV_TAC `snt = s2n_elp_bytes_gcc13_O2 c 80 3` THEN
  ABBREV_TAC `rcv = s2n_elp_bytes_gcc13_O2 c 83 3` THEN
  ABBREV_TAC `rsp = s2n_elp_bytes_gcc13_O2 c 86 3` THEN
  ABBREV_TAC `cw = s2n_elp_bytes_gcc13_O2 c wo wl` THEN
  MP_TAC(SPECL
   [`ext:int64`; `conn:int64`; `parsed:int64`; `iana:int16`; `resp:byte`;
    `minv:int16`; `recvf:int64`; `mfn:int64`; `c:num`; `av:byte`;
    `snt:num`; `rcv:num`; `rsp:num`; `word_add conn (word wo):int64`;
    `wl:num`; `cw:num`; `pdata:int64`; `psize:int32`; `ptype:int16`;
    `pproc:byte`; `d:byte list`; `b:bool`; `cw':num`; `err:num`;
    `mb:bool`; `mw':num`; `merr:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
    REPEAT CONJ_TAC THEN S2N_ELP_NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI];;

(* ------------------------------------------------------------------------- *)
(* The ends of the corollary: an error, a success that changes only the      *)
(* table, and a success that writes the region (if_missing) or the region    *)
(* and a bitmap (recv), for a region below or above the bitmaps.             *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_CALL0_TAC =
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_ELP_CALL_FACTS_TAC;;

let S2N_ELP_BIG_TAC =
  S2N_ELP_ENSURES_TAC MP_TAC THEN ARM_BIGSTEP_TAC S2N_ELP_EXEC "s1";;

let S2N_ELP_ERR_LEAF_TAC =
  S2N_ELP_CALL0_TAC THEN S2N_ELP_BIG_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[s2n_elp_code_gcc13_O2; option_DISTINCT];;

(* For a table inside the connection (the case fact ins), the connection     *)
(* after the call is reassembled around the table, from the parts of the     *)
(* connection before it and the table after it                               *)

let S2N_ELP_IF_INSIDE_TAC t1 t2 =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `ins:bool`) asl then t1 else t2);;

let S2N_ELP_CONN_PIECES_IN0_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(conn,2808)) s0 = s2n_elp_bytes_gcc13_O2 c 0 2808 /\
    read (memory :> bytes(word_add conn (word 3512),768)) s0 =
    s2n_elp_bytes_gcc13_O2 c 3512 768`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_ELP_PIECE_FACT_TAC; ALL_TAC];;

let S2N_ELP_VALUE asl tm =
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = tm)
                     asl)));;

let S2N_ELP_CONN_IN_JOIN_TAC parts lemma =
  W(fun (asl,w) ->
    let s = rand w in
    let rd c = mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
                               c), s) in
    let tv = S2N_ELP_VALUE asl (rd `memory :> bytes(parsed,704)`) in
    let args =
      if parts then
        let v = S2N_ELP_VALUE asl
                  (rd `memory :> bytes(word_add conn (word wo),wl)`)
        and x = S2N_ELP_VALUE asl
                  (rd `memory :> bytes(word_add conn (word 83),3)`)
        and z = S2N_ELP_VALUE asl
                  (rd `memory :> bytes(word_add conn (word 86),3)`) in
        [`conn:int64`; `c:num`; `wo:num`; `wl:num`; v; x; z; tv; s]
      else [`conn:int64`; `c:num`; tv; s] in
    MP_TAC(SPECL args lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM s2n_elp_fits_gcc13_O2] THEN S2N_ELP_ARITH_TAC;
      DISCH_TAC]);;

let S2N_ELP_OK0_LEAF_TAC =
  S2N_ELP_IF_INSIDE_TAC
   (S2N_ELP_CALL0_TAC THEN S2N_ELP_TABLE_PIECES_TAC THEN
    S2N_ELP_CONN_PIECES_IN0_TAC THEN S2N_ELP_BIG_TAC THEN
    S2N_ELP_TABLE_JOIN_TAC THEN
    S2N_ELP_CONN_IN_JOIN_TAC false S2N_ELP_CONN_IN_TABLE THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[S2N_ELP_OR1])
   (S2N_ELP_CALL0_TAC THEN S2N_ELP_TABLE_PIECES_TAC THEN S2N_ELP_BIG_TAC THEN
    S2N_ELP_TABLE_JOIN_TAC THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[S2N_ELP_OR1]);;

let S2N_ELP_CONN_PIECES_BELOW_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(conn,wo)) s0 = s2n_elp_bytes_gcc13_O2 c 0 wo /\
    read (memory :> bytes(word_add conn (word(wo + wl)),83 - (wo + wl))) s0 =
    s2n_elp_bytes_gcc13_O2 c (wo + wl) (83 - (wo + wl)) /\
    read (memory :> bytes(word_add conn (word 89),4191)) s0 =
    s2n_elp_bytes_gcc13_O2 c 89 4191`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_ELP_PIECE_FACT_TAC; ALL_TAC];;

let S2N_ELP_CONN_PIECES_ABOVE_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(conn,83)) s0 = s2n_elp_bytes_gcc13_O2 c 0 83 /\
    read (memory :> bytes(word_add conn (word 89),wo - 89)) s0 =
    s2n_elp_bytes_gcc13_O2 c 89 (wo - 89) /\
    read (memory :> bytes(word_add conn (word(wo + wl)),4280 - (wo + wl)))
         s0 =
    s2n_elp_bytes_gcc13_O2 c (wo + wl) (4280 - (wo + wl))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_ELP_PIECE_FACT_TAC; ALL_TAC];;

let S2N_ELP_CONN_PIECES_IN_BELOW_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(conn,wo)) s0 = s2n_elp_bytes_gcc13_O2 c 0 wo /\
    read (memory :> bytes(word_add conn (word(wo + wl)),83 - (wo + wl))) s0 =
    s2n_elp_bytes_gcc13_O2 c (wo + wl) (83 - (wo + wl)) /\
    read (memory :> bytes(word_add conn (word 89),2719)) s0 =
    s2n_elp_bytes_gcc13_O2 c 89 2719 /\
    read (memory :> bytes(word_add conn (word 3512),768)) s0 =
    s2n_elp_bytes_gcc13_O2 c 3512 768`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_ELP_PIECE_FACT_TAC; ALL_TAC];;

let S2N_ELP_CONN_PIECES_IN_MID_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(conn,83)) s0 = s2n_elp_bytes_gcc13_O2 c 0 83 /\
    read (memory :> bytes(word_add conn (word 89),wo - 89)) s0 =
    s2n_elp_bytes_gcc13_O2 c 89 (wo - 89) /\
    read (memory :> bytes(word_add conn (word(wo + wl)),2808 - (wo + wl)))
         s0 =
    s2n_elp_bytes_gcc13_O2 c (wo + wl) (2808 - (wo + wl)) /\
    read (memory :> bytes(word_add conn (word 3512),768)) s0 =
    s2n_elp_bytes_gcc13_O2 c 3512 768`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_ELP_PIECE_FACT_TAC; ALL_TAC];;

let S2N_ELP_CONN_PIECES_IN_ABOVE_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(conn,83)) s0 = s2n_elp_bytes_gcc13_O2 c 0 83 /\
    read (memory :> bytes(word_add conn (word 89),2719)) s0 =
    s2n_elp_bytes_gcc13_O2 c 89 2719 /\
    read (memory :> bytes(word_add conn (word 3512),wo - 3512)) s0 =
    s2n_elp_bytes_gcc13_O2 c 3512 (wo - 3512) /\
    read (memory :> bytes(word_add conn (word(wo + wl)),4280 - (wo + wl)))
         s0 =
    s2n_elp_bytes_gcc13_O2 c (wo + wl) (4280 - (wo + wl))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_ELP_PIECE_FACT_TAC; ALL_TAC];;

let S2N_ELP_CONN_JOIN_TAC lemma =
  W(fun (asl,w) ->
    let s = rand w in
    let rd c = mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
                               c), s) in
    let v = S2N_ELP_VALUE asl
              (rd `memory :> bytes(word_add conn (word wo),wl)`)
    and x = S2N_ELP_VALUE asl
              (rd `memory :> bytes(word_add conn (word 83),3)`)
    and z = S2N_ELP_VALUE asl
              (rd `memory :> bytes(word_add conn (word 86),3)`) in
    MP_TAC(SPECL [`conn:int64`; `c:num`; `wo:num`; `wl:num`; v; x; z; s]
             lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM s2n_elp_fits_gcc13_O2] THEN S2N_ELP_ARITH_TAC;
      DISCH_TAC]);;

(* A call that writes the region: the bitmaps unchanged (if_missing) or one  *)
(* of them set (recv), for a region below or above the bitmaps               *)

let S2N_ELP_OKW_LEAF_TAC missing =
  let finish =
    if missing then
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `read (memory :> bytes(conn,4280)) s1`)) THEN
      MAP_EVERY (fun tm -> FIRST_ASSUM(fun th ->
        if concl th = tm then REWRITE_TAC[SYM th] else NO_TAC))
       [`s2n_elp_bytes_gcc13_O2 c 83 3 = rcv`;
        `s2n_elp_bytes_gcc13_O2 c 86 3 = rsp`] THEN
      SUBGOAL_THEN `wo + wl <= 83 \/ 89 <= wo` MP_TAC THENL
       [(DISJ1_TAC THEN S2N_ELP_ARITH_TAC) ORELSE
        (DISJ2_TAC THEN S2N_ELP_ARITH_TAC);
        DISCH_THEN(fun th ->
          REWRITE_TAC[MATCH_MP S2N_ELP_PUT_BITMAPS_SAME th])]
      THEN DISCH_TAC
    else ALL_TAC in
  let leaf pieces lemma =
    S2N_ELP_CALL0_TAC THEN S2N_ELP_TABLE_PIECES_TAC THEN pieces THEN
    S2N_ELP_BIG_TAC THEN S2N_ELP_TABLE_JOIN_TAC THEN
    S2N_ELP_CONN_JOIN_TAC lemma THEN finish THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[S2N_ELP_OR1]
  and inleaf pieces lemma =
    S2N_ELP_CALL0_TAC THEN S2N_ELP_TABLE_PIECES_TAC THEN pieces THEN
    S2N_ELP_BIG_TAC THEN S2N_ELP_TABLE_JOIN_TAC THEN
    S2N_ELP_CONN_IN_JOIN_TAC true lemma THEN finish THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[S2N_ELP_OR1] in
  let split p =
    FIRST_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term ((=) `wo:num`)) (concl th) && p (concl th))) in
  let has n tm = can (find_term ((=) (mk_small_numeral n))) tm in
  S2N_ELP_IF_INSIDE_TAC
   (split (fun tm -> not(has 2808 tm)) THENL
     [inleaf S2N_ELP_CONN_PIECES_IN_BELOW_TAC S2N_ELP_CONN_IN_BELOW;
      split (has 2808) THENL
       [inleaf S2N_ELP_CONN_PIECES_IN_MID_TAC S2N_ELP_CONN_IN_MID;
        inleaf S2N_ELP_CONN_PIECES_IN_ABOVE_TAC S2N_ELP_CONN_IN_ABOVE]])
   (split (fun tm -> true) THENL
     [leaf S2N_ELP_CONN_PIECES_BELOW_TAC S2N_ELP_CONN_BELOW;
      leaf S2N_ELP_CONN_PIECES_ABOVE_TAC S2N_ELP_CONN_ABOVE]);;

(* ------------------------------------------------------------------------- *)
(* The corollary: an unsupported type, and the cases of the theorem of       *)
(* s2n_extension_process for a supported one.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_CALL_UNSUPPORTED_TAC =
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana <= 21` ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_ELP_ID; LE_REFL]; ALL_TAC] THEN
  ABBREV_TAC `e = s2n_extension_id_gcc13_O2 iana` THEN
  ABBREV_TAC `pdata = s2n_elp_pdata_gcc13_O2 t e` THEN
  ABBREV_TAC `psize = s2n_elp_psize_gcc13_O2 t e` THEN
  ABBREV_TAC `ptype = s2n_elp_ptype_gcc13_O2 t e` THEN
  ABBREV_TAC `pproc = s2n_elp_pproc_gcc13_O2 t e` THEN
  ABBREV_TAC `av = s2n_elp_av_gcc13_O2 c` THEN
  ABBREV_TAC `snt = s2n_elp_bytes_gcc13_O2 c 80 3` THEN
  ABBREV_TAC `rcv = s2n_elp_bytes_gcc13_O2 c 83 3` THEN
  ABBREV_TAC `rsp = s2n_elp_bytes_gcc13_O2 c 86 3` THEN
  ABBREV_TAC `cw = s2n_elp_bytes_gcc13_O2 c wo wl` THEN
  GHOST_INTRO_TAC `dd:byte list`
   `read (memory :> bytelist(pdata:int64,val(psize:int32)))`
  THEN
  GHOST_INTRO_TAC `cw0:num` `read (memory :> bytes(word pc:int64,1))` THEN
  MP_TAC(SPECL
   [`ext:int64`; `conn:int64`; `parsed:int64`; `iana:int16`; `resp:byte`;
    `minv:int16`; `recvf:int64`; `mfn:int64`; `c:num`; `av:byte`;
    `snt:num`; `rcv:num`; `rsp:num`; `word pc:int64`;
    `1`; `cw0:num`; `pdata:int64`; `psize:int32`; `ptype:int16`;
    `pproc:byte`; `dd:byte list`; `b:bool`; `cw':num`; `err:num`;
    `mb:bool`; `mw':num`; `merr:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[S2N_ELP_CONTRACTS_VACUOUS] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_ELP_ERR_LEAF_TAC;;

let S2N_ELP_CALL_MAIN_TAC =
  S2N_ELP_CALL_SETUP_TAC THEN
  ASM_CASES_TAC `bit 0 (pproc:byte)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELP_OK0_LEAF_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `pdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `mfn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [S2N_ELP_ERR_LEAF_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `bit 0 (resp:byte) /\ ~ODD(snt DIV 2 EXP e)` THEN
    ASM_REWRITE_TAC[] THENL [S2N_ELP_OK0_LEAF_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THEN
    ASM_REWRITE_TAC[] THENL [S2N_ELP_OK0_LEAF_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `mb:bool` THEN ASM_REWRITE_TAC[] THENL
     [S2N_ELP_OKW_LEAF_TAC true; S2N_ELP_ERR_LEAF_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `ptype:int16 = iana` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; S2N_ELP_ERR_LEAF_TAC] THEN
  ASM_CASES_TAC `recvf:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELP_ERR_LEAF_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (resp:byte) /\ ~ODD(snt DIV 2 EXP e)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_ELP_ERR_LEAF_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_ELP_OK0_LEAF_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELP_OKW_LEAF_TAC false; S2N_ELP_ERR_LEAF_TAC;
    S2N_ELP_OKW_LEAF_TAC false; S2N_ELP_ERR_LEAF_TAC];;

(* The case of the table: inside the connection (ins, with the parts of the  *)
(* connection around it disjoint from it) or disjoint from it                *)

let S2N_ELP_IN_DISJOINT = prove
 (`!conn:int64.
     nonoverlapping (word_add conn (word 2808),704) (conn,2808) /\
     nonoverlapping (word_add conn (word 2808),704)
      (word_add conn (word 3512),768)`,
  GEN_TAC THEN CONJ_TAC THEN NONOVERLAPPING_TAC);;

let S2N_ELP_INS_CASE_TAC tm =
  let rth = if is_neg tm then EQF_INTRO(ASSUME tm) else EQT_INTRO(ASSUME tm) in
  RULE_ASSUM_TAC(fun th ->
    if concl th = tm then th else REWRITE_RULE[rth] th) THEN
  REWRITE_TAC[rth] THEN
  W(fun (asl,w) ->
    if is_neg tm then ALL_TAC else
    FIRST_X_ASSUM(fun th ->
      if concl th = `parsed:int64 = word_add conn (word 2808)` then
        MP_TAC(SPEC `conn:int64` S2N_ELP_IN_DISJOINT) THEN
        REWRITE_TAC[SYM th] THEN STRIP_TAC THEN ASSUME_TAC(SYM th)
      else NO_TAC));;

let S2N_ELP_CALL = prove
 (S2N_ELP_CALL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[s2n_elp_call_error_gcc13_O2; s2n_elp_call_conn_gcc13_O2;
              s2n_elp_type_error_gcc13_O2; s2n_elp_type_conn_gcc13_O2;
              s2n_elp_mark_gcc13_O2; s2n_elp_with_table_gcc13_O2] THEN
  ASM_CASES_TAC `ins:bool` THENL
   [S2N_ELP_INS_CASE_TAC `ins:bool`; S2N_ELP_INS_CASE_TAC `~ins`] THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THENL
   [S2N_ELP_CALL_MAIN_TAC; S2N_ELP_CALL_UNSUPPORTED_TAC;
    S2N_ELP_CALL_MAIN_TAC; S2N_ELP_CALL_UNSUPPORTED_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The fields of the entries other than the processed flags do not change    *)
(* in the table, and the error of the list after the first error.            *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_MARK_FIELDS = prove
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
  FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELP_BYTES_PUT)) THEN
         ASM_ARITH_TAC;
         MATCH_MP_TAC(el 1 (CONJUNCTS S2N_ELP_BYTES_PUT)) THEN
         ASM_ARITH_TAC]);;

let S2N_ELP_TABLE_FIELDS = prove
 (`!iana pt i e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_pdata_gcc13_O2 pt e /\
     s2n_elp_psize_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_psize_gcc13_O2 pt e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_ptype_gcc13_O2 pt e`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_elp_table_gcc13_O2; S2N_ELP_MARK_FIELDS]);;

let S2N_ELP_ERROR_SUC = prove
 (`!ins iana resp minv recvf mfn wo wl b cw' err mb mw' merr cc pt i.
     s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err mb mw'
      merr cc pt i = NONE
     ==> s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err mb
          mw' merr cc pt (SUC i) =
         s2n_elp_call_error_gcc13_O2 (iana i) (resp i) (minv i) (recvf i)
          (mfn i) (b i) (err i) (mb i) (merr i)
          (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt i)
          (s2n_elp_table_gcc13_O2 iana pt i)`,
  SIMP_TAC[s2n_elp_error_gcc13_O2]);;

let S2N_ELP_ERROR_STAYS = prove
 (`!ins iana resp minv recvf mfn wo wl b cw' err mb mw' merr cc pt i k.
     ~(s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err mb
        mw' merr cc pt i = NONE)
     ==> s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err mb
          mw' merr cc pt (i + k) =
         s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err mb
          mw' merr cc pt i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; s2n_elp_error_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* The loop, from the load of the array at 0x44ae0 for the type i to the     *)
(* return. The constant data (the entry of the list at L with the array      *)
(* arr and the number n, the table of the ids, the array, the types and      *)
(* the data of their entries) are the predicate s2n_elp_data_gcc13_O2 of     *)
(* the state, which the frame of the loop preserves.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_elp_frame_gcc13_O2 = new_definition
 `s2n_elp_frame_gcc13_O2 (stackpointer:int64) (conn:int64) (parsed:int64)
                         (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 736),736);
              memory :> bytes(conn,s2n_connection_size);
              memory :> bytes(parsed,s2n_parsed_extensions_list_size);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let s2n_elp_data_gcc13_O2 = new_definition
 `s2n_elp_data_gcc13_O2 (pc:num) (L:int64) (arr:int64) (n:num)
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
             (MEM (iana j) s2n_supported_extensions_gcc13_O2
              ==> read (memory :> bytelist
                     (s2n_elp_pdata_gcc13_O2 pt
                       (s2n_extension_id_gcc13_O2(iana j)),
                      val(s2n_elp_psize_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2(iana j))))) s =
                  d j))`;;

let S2N_ELP_LOOP_STMT =
 `!n conn parsed ins L arr tys iana resp minv recvf mfn wo wl d b cw' err mb
   mw' merr cc pt pc stackpointer tga mmf msf tlsb ea el ev ra x19 x20 x21
   x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!i. i < n /\ MEM (iana i) s2n_supported_extensions_gcc13_O2 /\
          s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err
           mb mw' merr cc pt i = NONE
          ==> (~(recvf i = word 0)
               ==> s2n_extension_recv_recv_contract_gcc13_O2 (recvf i) 512 pc
                    tga mmf msf tlsb ea el ev conn
                    (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc
                      pt i)
                    (word_add conn (word(wo i))) (wl i)
                    (s2n_elp_bytes_gcc13_O2
                      (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw'
                        cc pt i)
                      (wo i) (wl i))
                    (d i) (b i) (cw' i) (err i)) /\
              (~(mfn i = word 0)
               ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
                    (mfn i) 256 pc tga mmf msf tlsb ea el ev conn
                    (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc
                      pt i)
                    (word_add conn (word(wo i))) (wl i)
                    (s2n_elp_bytes_gcc13_O2
                      (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw'
                        cc pt i)
                      (wo i) (wl i))
                    (mb i) (mw' i) (merr i))) /\
     ~(conn = word 0) /\ ~(parsed = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     (if ins
      then parsed =
           word_add conn (word s2n_connection__client_hello__extensions)
      else nonoverlapping (parsed,s2n_parsed_extensions_list_size)
            (conn,s2n_connection_size)) /\
     (!s s'. s2n_elp_data_gcc13_O2 pc L arr n tys iana resp minv recvf mfn pt
              d s /\
             s2n_elp_frame_gcc13_O2 stackpointer conn parsed tlsb s s'
             ==> s2n_elp_data_gcc13_O2 pc L arr n tys iana resp minv recvf mfn
                  pt d s') /\
     ALL (nonoverlapping (word_sub stackpointer (word 736),736))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
          ea,el] /\
     (!j. j < n
          ==> ~(tys j = word 0) /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 736),736;
                tlsb,libs2n_tls_size; conn,s2n_connection_size;
                parsed,s2n_parsed_extensions_list_size] /\
              wo j + wl j <= s2n_connection_size /\
              (wo j + wl j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo j) /\
              (ins
               ==> wo j + wl j <= s2n_connection__client_hello__extensions \/
                   s2n_connection__client_hello__extensions +
                   s2n_parsed_extensions_list_size <= wo j) /\
              (MEM (iana j) s2n_supported_extensions_gcc13_O2
               ==> (s2n_elp_pdata_gcc13_O2 pt
                     (s2n_extension_id_gcc13_O2(iana j)) = word 0
                    ==> val(s2n_elp_psize_gcc13_O2 pt
                             (s2n_extension_id_gcc13_O2(iana j))) = 0) /\
                   val(s2n_elp_pdata_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2(iana j))) +
                   val(s2n_elp_psize_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2(iana j))) <
                   2 EXP 64 /\
                   ALL (nonoverlapping
                         (s2n_elp_pdata_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2(iana j)),
                          val(s2n_elp_psize_gcc13_O2 pt
                               (s2n_extension_id_gcc13_O2(iana j)))))
                    [word pc,libs2n_size;
                     word(pc + libs2n_data),libs2n_data_size;
                     word_sub stackpointer (word 736),736;
                     tlsb,libs2n_tls_size; ea,el;
                     conn,s2n_connection_size;
                     parsed,s2n_parsed_extensions_list_size]))
     ==> !k i.
           i + k + 1 = n /\
           s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err
            mb mw' merr cc pt i = NONE
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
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
                     s2n_elp_data_gcc13_O2 pc L arr n tys iana resp minv recvf
                      mfn pt d s /\
                     read (memory :> bytes(conn,s2n_connection_size)) s =
                     s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc
                      pt i /\
                     read (memory :> bytes(parsed,
                                           s2n_parsed_extensions_list_size))
                          s =
                     s2n_elp_table_gcc13_O2 iana pt i /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes64(word(pc + got_memset))) s =
                     msf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = ra /\ read SP s = stackpointer /\
                     read X19 s = x19 /\ read X20 s = x20 /\
                     read X21 s = x21 /\ read X29 s = x29 /\
                     read X30 s = ra /\
                     (if ~(s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn
                            wo wl b cw' err mb mw' merr cc pt n = NONE) then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word(s2n_elp_code_gcc13_O2
                              (s2n_elp_error_gcc13_O2 ins iana resp minv recvf
                                mfn wo wl b cw' err mb mw' merr cc pt n))
                      else
                        read X0 s = word 0 /\
                        read (memory :> bytes(conn,s2n_connection_size)) s =
                        s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw'
                         cc pt n /\
                        read (memory :> bytes(parsed,
                                              s2n_parsed_extensions_list_size))
                             s =
                        s2n_elp_table_gcc13_O2 iana pt n))
                (s2n_elp_frame_gcc13_O2 stackpointer conn parsed tlsb)`;;

(* ------------------------------------------------------------------------- *)
(* The test of the loop: the byte n (zero-extended through w3 and x3) and    *)
(* the counter i + 1 (in x19) compared by CMP, and the condition LE (as in   *)
(* s2n_extension_list_send_proof.ml), and the CBNZ on the count.             *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_INT3 = prove
 (`!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`,
  INT_ARITH_TAC);;

let S2N_ELP_GT = prove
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
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ELP_INT3) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

let S2N_ELP_IVAL_WORD = prove
 (`!n. n < 2 EXP 31 ==> ival(word n:int32) = &n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_IWORD] THEN
  MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let S2N_ELP_ZX_COUNT = prove
 (`!n. n < 256
       ==> word_zx(word_zx(word_zx(word n:byte):int32):int64):int32 =
           word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_ELP_ZX_NEXT = prove
 (`!i. word_zx(word_add (word i) (word 1):int64):int32 = word(i + 1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ELP_LE = prove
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
  ASM_SIMP_TAC[S2N_ELP_ZX_COUNT; S2N_ELP_ZX_NEXT; S2N_ELP_GT] THEN
  SUBGOAL_THEN `ival(word n:int32) = &n /\ ival(word(i + 1):int32) = &(i + 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_ELP_IVAL_WORD THEN ASM_ARITH_TAC;
    REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC]);;

let S2N_ELP_CBZ = prove
 (`!n. n < 256
       ==> (val(word_zx(word_zx(word_zx(word n:byte):int32):int64):int32) =
            0 <=> n = 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_ELP_ZX_COUNT] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An iteration: the facts of the constant data (at s0, and at the current   *)
(* state from the frame so far), the hypotheses of the type i, the steps     *)
(* to the call of s2n_extension_process and the instance of S2N_ELP_CALL.    *)
(* ------------------------------------------------------------------------- *)

(* The facts of the constant data at the state s, and at the current state   *)
(* from those at s0 and the frame of the path so far                         *)

let S2N_ELP_DATA_TAC s =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(f,s') when s' = s &&
        (match fst(strip_comb(concl th)) with
           Const(n,_) -> n = "s2n_elp_data_gcc13_O2" | _ -> false) ->
        STRIP_ASSUME_TAC(REWRITE_RULE[s2n_elp_data_gcc13_O2] th)
    | _ -> NO_TAC);;

let S2N_ELP_DATA_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let dth = snd(find (fun (_,th) ->
      match concl th with
        Comb(f,Var("s0",_)) ->
          (match fst(strip_comb(concl th)) with
             Const(n,_) -> n = "s2n_elp_data_gcc13_O2" | _ -> false)
      | _ -> false) asl) in
    let dtm = mk_comb(rator(concl dth),s) in
    SUBGOAL_THEN dtm ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_elp_frame_gcc13_O2")) (concl th))) THEN
      EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_elp_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC] THEN
    S2N_ELP_DATA_TAC s);;

let S2N_ELP_LE_TAC =
  FIRST_ASSUM(fun th -> if concl th = `n < 256` then
    FIRST_ASSUM(fun th2 -> if concl th2 = `i < 256` then
      S2N_PC_TAC[MATCH_MP S2N_ELP_LE (CONJ th th2)] else NO_TAC)
    else NO_TAC);;

let S2N_ELP_ITER_SETUP_TAC =
  SUBGOAL_THEN `i < n` ASSUME_TAC THENL [S2N_ELP_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i < 256` ASSUME_TAC THENL [S2N_ELP_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
            "nonoverlapping")) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
            "s2n_extension_recv_recv_contract_gcc13_O2")) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_ELP_BODY_TAC =
  REWRITE_TAC[s2n_elp_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_ELP_DATA_TAC `s0:armstate` THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
     can (find_term ((=) `tys:num->int64`)) (concl th) &&
     can (find_term ((=) `s0:armstate`)) (concl th)
    then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `ty = (tys:num->int64) i` THEN
  ABBREV_TAC `pd = s2n_elp_pdata_gcc13_O2 pt
                    (s2n_extension_id_gcc13_O2((iana:num->int16) i))` THEN
  ABBREV_TAC `ps = s2n_elp_psize_gcc13_O2 pt
                    (s2n_extension_id_gcc13_O2((iana:num->int16) i))` THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add arr
                  (word (8 * val (word i:int64))))) s0 = ty`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word i:int64) = i` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 256` THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ARM_STEPS_TAC S2N_ELP_EXEC (1--6) THEN
  MP_TAC(REWRITE_RULE
   [S2N_ELP_TABLE_FIELDS;
    ASSUME `s2n_elp_pdata_gcc13_O2 pt
             (s2n_extension_id_gcc13_O2((iana:num->int16) i)) = pd`;
    ASSUME `s2n_elp_psize_gcc13_O2 pt
             (s2n_extension_id_gcc13_O2((iana:num->int16) i)) = ps`]
   (SPECL [`ty:int64`; `conn:int64`; `parsed:int64`; `ins:bool`;
    `(iana:num->int16) i`; `(resp:num->byte) i`; `(minv:num->int16) i`;
    `(recvf:num->int64) i`; `(mfn:num->int64) i`; `(wo:num->num) i`;
    `(wl:num->num) i`; `(d:num->byte list) i`; `(b:num->bool) i`;
    `(cw':num->num) i`; `(err:num->num) i`; `(mb:num->bool) i`;
    `(mw':num->num) i`; `(merr:num->num) i`;
    `s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt i`;
    `s2n_elp_table_gcc13_O2 iana pt i`; `pc:num`;
    `word(pc + 281336):int64`; `word_sub stackpointer (word 64):int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] S2N_ELP_CALL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      let memtm =
        `MEM ((iana:num->int16) i) s2n_supported_extensions_gcc13_O2` in
      let is_data t = is_imp t && lhand t = memtm &&
        can (find_term (fun u -> is_const u &&
              fst(dest_const u) = "nonoverlapping")) t in
      if is_data w then
        DISCH_TAC THEN
        FIRST_ASSUM(fun th -> if is_data(concl th)
          then MP_TAC(MP th (ASSUME memtm)) else NO_TAC) THEN
        STRIP_TAC THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC]
      else
        FIRST [FIRST_ASSUM ACCEPT_TAC; ALIGNED_WORD_TAC THEN NO_TAC;
               NONOVERLAPPING_TAC]);
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]];;

(* ------------------------------------------------------------------------- *)
(* After the call: the facts for the next iteration, the error of the        *)
(* list after a failure, the exit for the last type, and the induction       *)
(* hypothesis for the next one.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_REPLACE_READ_TAC tm tac =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = lhand tm then
      SUBGOAL_THEN tm ASSUME_TAC THENL [SUBST1_TAC th THEN tac; ALL_TAC]
    else NO_TAC);;

let S2N_ELP_CALLERR_TM =
 `s2n_elp_call_error_gcc13_O2 ((iana:num->int16) i) ((resp:num->byte) i)
   ((minv:num->int16) i) ((recvf:num->int64) i) ((mfn:num->int64) i)
   ((b:num->bool) i) ((err:num->num) i) ((mb:num->bool) i)
   ((merr:num->num) i)
   (s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt i)
   (s2n_elp_table_gcc13_O2 iana pt i)`;;

(* The facts for the next iteration (index SUC i) at the current state       *)

let S2N_ELP_NEXT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let inst t = subst [s,`s:armstate`] t in
    S2N_ELP_REPLACE_READ_TAC
     (inst `read (memory :> bytes(conn,4280)) s =
            s2n_elp_conn_gcc13_O2 ins iana resp minv wo wl cw' mw' cc pt
             (SUC i)`)
     (REWRITE_TAC[s2n_elp_conn_gcc13_O2; s2n_elp_table_gcc13_O2]) THEN
    S2N_ELP_REPLACE_READ_TAC
     (inst `read (memory :> bytes(parsed,704)) s =
            s2n_elp_table_gcc13_O2 iana pt (SUC i)`)
     (REWRITE_TAC[s2n_elp_table_gcc13_O2]) THEN
    S2N_ELP_REPLACE_READ_TAC (inst `read X19 s = word(SUC i)`)
     (REWRITE_TAC[ADD1; WORD_ADD]) THEN
    SUBGOAL_THEN
     `s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err mb
       mw' merr cc pt (SUC i) = NONE`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`ins:bool`; `iana:num->int16`; `resp:num->byte`;
                    `minv:num->int16`;
                    `recvf:num->int64`; `mfn:num->int64`; `wo:num->num`;
                    `wl:num->num`; `b:num->bool`; `cw':num->num`;
                    `err:num->num`; `mb:num->bool`; `mw':num->num`;
                    `merr:num->num`; `cc:num`; `pt:num`; `i:num`]
        S2N_ELP_ERROR_SUC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

(* The error of the list once the call for type i has failed                 *)

let S2N_ELP_ERRN_TAC =
  SUBGOAL_THEN
   (mk_eq(`s2n_elp_error_gcc13_O2 ins iana resp minv recvf mfn wo wl b cw' err
            mb mw' merr cc pt n`, S2N_ELP_CALLERR_TM))
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`ins:bool`; `iana:num->int16`; `resp:num->byte`;
                    `minv:num->int16`;
                  `recvf:num->int64`; `mfn:num->int64`; `wo:num->num`;
                  `wl:num->num`; `b:num->bool`; `cw':num->num`;
                  `err:num->num`; `mb:num->bool`; `mw':num->num`;
                  `merr:num->num`; `cc:num`; `pt:num`; `SUC i`; `n - SUC i`]
      S2N_ELP_ERROR_STAYS) THEN
    MP_TAC(SPECL [`ins:bool`; `iana:num->int16`; `resp:num->byte`;
                    `minv:num->int16`;
                  `recvf:num->int64`; `mfn:num->int64`; `wo:num->num`;
                  `wl:num->num`; `b:num->bool`; `cw':num->num`;
                  `err:num->num`; `mb:num->bool`; `mw':num->num`;
                  `merr:num->num`; `cc:num`; `pt:num`; `i:num`]
      S2N_ELP_ERROR_SUC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SUC i + (n - SUC i) = n` SUBST1_TAC THENL
     [UNDISCH_TAC `i < n` THEN ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC];;

let S2N_ELP_FINAL_TAC =
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

let S2N_ELP_EXIT_TAC =
  SUBGOAL_THEN `n = SUC i` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `i + 0 + 1 = n` THEN ARITH_TAC; ALL_TAC] THEN
  S2N_RUN_TAC (S2N_ELP_EXEC, []) THEN S2N_ELP_FINAL_TAC;;

let S2N_ELP_IH_TAC =
  S2N_ELP_DATA_NOW_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
          (concl th)
    then MP_TAC(SPEC `SUC i` th) else NO_TAC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i + SUC k + 1 = n` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_elp_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_ELP_EXEC "s13" THEN S2N_ELP_FINAL_TAC;;

let S2N_ELP_ITER_TAC le_fact hyp final =
  S2N_ELP_ITER_SETUP_TAC THEN
  SUBGOAL_THEN le_fact ASSUME_TAC THENL
   [UNDISCH_TAC hyp THEN ARITH_TAC; ALL_TAC] THEN
  S2N_ELP_BODY_TAC THEN
  ASM_CASES_TAC (mk_eq(S2N_ELP_CALLERR_TM,`NONE:num option`)) THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [ARM_BIGSTEP_TAC S2N_ELP_EXEC "s7" THEN ARM_STEPS_TAC S2N_ELP_EXEC [8] THEN
    S2N_ELP_DATA_NOW_TAC THEN ARM_STEPS_TAC S2N_ELP_EXEC (9--12) THEN
    S2N_ELP_LE_TAC THEN S2N_ELP_NEXT_TAC THEN final;
    ARM_BIGSTEP_TAC S2N_ELP_EXEC "s7" THEN S2N_RUN_TAC (S2N_ELP_EXEC, []) THEN
    S2N_ELP_ERRN_TAC THEN S2N_ELP_FINAL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The loop lemma, by induction on the number k of the types after i.        *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_LOOP = prove
 (S2N_ELP_LOOP_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  INDUCT_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THENL
   [S2N_ELP_ITER_TAC `n <= i + 1` `i + 0 + 1 = n` S2N_ELP_EXIT_TAC;
    S2N_ELP_ITER_TAC `~(n <= i + 1)` `i + SUC k + 1 = n` S2N_ELP_IH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The constant data are preserved by the frame of the loop.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_ELP_DATA_PRESERVED = prove
 (`!pc L arr n tys iana resp minv recvf mfn pt d stackpointer conn parsed
    tlsb.
     ALL (nonoverlapping (L,16))
         [word_sub stackpointer (word 736),736; conn,s2n_connection_size;
          parsed,s2n_parsed_extensions_list_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 736),736; conn,s2n_connection_size;
          parsed,s2n_parsed_extensions_list_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 736),736; conn,s2n_connection_size;
          parsed,s2n_parsed_extensions_list_size; tlsb,libs2n_tls_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 736),736;
                conn,s2n_connection_size;
                parsed,s2n_parsed_extensions_list_size;
                tlsb,libs2n_tls_size] /\
              (MEM (iana j) s2n_supported_extensions_gcc13_O2
               ==> ALL (nonoverlapping
                         (s2n_elp_pdata_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2(iana j)),
                          val(s2n_elp_psize_gcc13_O2 pt
                               (s2n_extension_id_gcc13_O2(iana j)))))
                    [word_sub stackpointer (word 736),736;
                     conn,s2n_connection_size;
                     parsed,s2n_parsed_extensions_list_size;
                     tlsb,libs2n_tls_size]))
     ==> !s s'.
           s2n_elp_data_gcc13_O2 pc L arr n tys iana resp minv recvf mfn pt d
            s /\
           s2n_elp_frame_gcc13_O2 stackpointer conn parsed tlsb s s'
           ==> s2n_elp_data_gcc13_O2 pc L arr n tys iana resp minv recvf mfn
                pt d s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_elp_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_ELP_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_ELP_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_ELP_READ_FRAME_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ABBREV_TAC `ty = (tys:num->int64) j` THEN
    REPEAT CONJ_TAC THEN TRY(S2N_ELP_READ_FRAME_TAC THEN
                             ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "bytelist")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ABBREV_TAC `pd = s2n_elp_pdata_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2((iana:num->int16) j))` THEN
    ABBREV_TAC `ps = s2n_elp_psize_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2((iana:num->int16) j))` THEN
    S2N_ELP_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the callee-saved registers, the NULL parsed and the       *)
(* list type error (error reports through S2N_RUN_TAC), the data at s0,      *)
(* the call of s2n_extension_type_list_get, the count, and the exit for      *)
(* an empty list or the loop lemma from the type 0.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_ELP_SLOT_NONZERO = prove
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

let S2N_ELP_PRESERVE_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21`;;

let S2N_ELP_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ELP_EXEC, th);;

let S2N_ELP_LIST_GET_TAC k =
  S2N_ELP_SIM S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`list_type:int32`;
    `word_add (word_sub stackpointer (word 64)) (word 56):int64`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_ELP_RUN_TAC =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_ELP_EXEC in
  S2N_RUN_TAC (S2N_ELP_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_extension_type_list_get", S2N_ELP_LIST_GET_TAC]);;

let S2N_ELP_MAIN_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`list_type:int32`; `conn:int64`; `parsed:int64`;
    `ins:bool`; `n:num`; `arr:int64`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `recvf:num->int64`;
    `mfn:num->int64`; `wo:num->num`; `wl:num->num`; `d:num->byte list`;
    `b:num->bool`; `cw':num->num`; `err:num->num`; `mb:num->bool`;
    `mw':num->num`; `merr:num->num`; `cc:num`; `pt:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let nlt,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC nlt THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_ELP_SLOT_NONZERO o
    check (fun th -> concl th = `aligned 16 (stackpointer:int64)`));;

let S2N_ELP_FINISH_TAC =
  S2N_ELP_RUN_TAC THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  CONV_TAC WORD_RULE;;

let S2N_ELP_L =
  `word(pc + data_extension_lists +
        s2n_extension_type_list_size * val(list_type:int32)):int64`;;

let S2N_ELP_DATA_TM =
  `s2n_elp_data_gcc13_O2 pc
    (word(pc + data_extension_lists +
          s2n_extension_type_list_size * val(list_type:int32)))
    arr n tys iana resp minv recvf mfn pt d`;;

let S2N_ELP_TYS_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "nonoverlapping")) (concl th) &&
       can (find_term ((=) `tys:num->int64`)) (concl th)
    then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < n`)) else NO_TAC) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(MP th (ASSUME(lhand(concl th)))) else NO_TAC) THEN
    ABBREV_TAC `pd = s2n_elp_pdata_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2((iana:num->int16) j))` THEN
    ABBREV_TAC `ps = s2n_elp_psize_gcc13_O2 pt
                      (s2n_extension_id_gcc13_O2((iana:num->int16) j))` THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC]];;

let S2N_ELP_EXIT0_TAC =
  S2N_PC_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 0`)) THEN
  REWRITE_TAC[s2n_elp_error_gcc13_O2; s2n_elp_conn_gcc13_O2;
              s2n_elp_table_gcc13_O2] THEN
  S2N_ELP_RUN_TAC THEN S2N_ELP_FINAL_TAC;;

let S2N_ELP_LOOP0_TAC =
  S2N_PC_TAC[] THEN S2N_ELP_DATA_NOW_TAC THEN
  MP_TAC(SPECL [`n:num`; `conn:int64`; `parsed:int64`; `ins:bool`; S2N_ELP_L;
    `arr:int64`; `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `recvf:num->int64`; `mfn:num->int64`;
    `wo:num->num`; `wl:num->num`; `d:num->byte list`; `b:num->bool`;
    `cw':num->num`; `err:num->num`; `mb:num->bool`; `mw':num->num`;
    `merr:num->num`; `cc:num`; `pt:num`; `pc:num`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `returnaddress:int64`; `x19_init:int64`;
    `x20_init:int64`; `x21_init:int64`; `x29_init:int64`] S2N_ELP_LOOP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n - 1`; `0`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[s2n_elp_error_gcc13_O2] THEN
    UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_elp_conn_gcc13_O2; s2n_elp_table_gcc13_O2;
              s2n_elp_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_ELP_EXEC "s17" THEN S2N_ELP_FINAL_TAC;;

let S2N_ELP_MAIN_PATH_TAC =
  S2N_ELP_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN (mk_comb(S2N_ELP_DATA_TM,`s0:armstate`)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elp_data_gcc13_O2] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `val(list_type:int32) < 10`)) THEN
    ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN
     `word_add (word(pc + 1048888 + 16 * val(list_type:int32))) (word 8)
      :int64 = word(pc + 1048888 + 16 * val list_type + 8)`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; S2N_ELP_L; `arr:int64`; `n:num`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `recvf:num->int64`; `mfn:num->int64`; `pt:num`;
    `d:num->byte list`; `stackpointer:int64`; `conn:int64`;
    `parsed:int64`; `tlsb:int64`] S2N_ELP_DATA_PRESERVED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [NONOVERLAPPING_TAC; S2N_ELP_TYS_TAC];
    DISCH_TAC] THEN
  ARM_STEPS_TAC S2N_ELP_EXEC (1--10) THEN S2N_ELP_LIST_GET_TAC 11 THEN
  ARM_STEPS_TAC S2N_ELP_EXEC (12--14) THEN S2N_ELP_DATA_NOW_TAC THEN
  ARM_STEPS_TAC S2N_ELP_EXEC (15--16) THEN
  FIRST_ASSUM(fun th -> if concl th = `n < 256` then
    S2N_PC_TAC[MATCH_MP S2N_ELP_CBZ th] else NO_TAC) THEN
  ASM_CASES_TAC `n = 0` THENL [S2N_ELP_EXIT0_TAC; S2N_ELP_LOOP0_TAC];;

let S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let error_tac =
    S2N_ELP_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_ELP_FINISH_TAC in
  S2N_ELP_MAIN_SETUP_TAC THEN
  ASM_CASES_TAC `parsed:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [error_tac; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) = `~(parsed:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(val(parsed:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `S2N_EXTENSION_LIST_IDS_COUNT <= val(list_type:int32)` THEN
  ASM_REWRITE_TAC[] THENL [error_tac; S2N_ELP_MAIN_PATH_TAC]);;
