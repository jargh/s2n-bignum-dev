(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_extensions_recv_spec.ml. The function  *)
(* is s2n_extension_list_recv with the call for the supported_versions       *)
(* extension and the choice of the list between the parse and the            *)
(* processing, so the proof follows s2n_extension_list_recv_proof.ml, from   *)
(* which the lemmas about the decoded extensions, the table that             *)
(* s2n_extension_list_parse makes, the constant data of the list (a          *)
(* predicate of the state that the frame preserves) and the theorem of       *)
(* s2n_extension_list_process for that table are copied (S2N_SER_PROCESS,    *)
(* generalized to the types pre whose entries are processed before the       *)
(* list). The call of s2n_extension_process for the type at svx is the       *)
(* corollary of s2n_extension_list_process_proof.ml for one type             *)
(* (S2N_SER_CALL, copied), for the entry of the table not processed          *)
(* (S2N_SER_SV_CALL).                                                        *)
(*                                                                           *)
(* The paths: a NULL stuffer and bytes that are not decoded end after the    *)
(* parse. For decoded extensions es: the error of the supported_versions     *)
(* extension ends after its call; otherwise the handshake fields that        *)
(* s2n_is_hello_retry_message reads are those of cc (the call does not       *)
(* change them), the paths split on the message type and, for a ServerHello, *)
(* on the byte of the server protocol version (the B.HI after CMP #33), and  *)
(* the list (1, 3 or 2) is processed, with the result by its sign.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SER_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_extensions_recv"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory: reads of parts of a region whose bytes    *)
(* are known, words read from bytes, and the bytes of s2n_elp_put.           *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SER_READ_WORDS = prove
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

let S2N_SER_BYTES_BOUND = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 2 EXP (8 * l)`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_SER_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_elp_bytes_gcc13_O2 y p (k + m) =
     s2n_elp_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_elp_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_SER_BYTES_ALL = prove
 (`!y n. y < 2 EXP (8 * n) ==> s2n_elp_bytes_gcc13_O2 y 0 n = y`,
  SIMP_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1; MOD_LT]);;

let S2N_SER_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_SER_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_SER_PUT_PARTS = prove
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

let S2N_SER_BYTES_PUT = prove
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
  REWRITE_TAC[S2N_SER_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_SER_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_SER_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_SER_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_SER_PUT_PARTS]]);;

let S2N_SER_PUT_BOUND = prove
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
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ; S2N_SER_PUT_PARTS] THEN
  MESON_TAC[]);;

let S2N_SER_READ_SPLIT = prove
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
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_SER_BYTES_SPLIT]);;

(* ------------------------------------------------------------------------- *)
(* The internal ids of the extension types (as in                            *)
(* s2n_extension_process_proof.ml): the id of a supported type is below      *)
(* 21, and that of an unsupported type is 21.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_INDEX = prove
 (`!(t:int16) l.
     (s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l) /\
     (~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; CONJUNCT1 LT] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `t:int16 = h` THEN ASM_REWRITE_TAC[LT_0; LT_SUC; SUC_INJ]);;

let S2N_SER_ID = prove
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
  ASM_MESON_TAC[S2N_SER_INDEX]);;

(* ------------------------------------------------------------------------- *)
(* Reassembling a region from its parts after a call: linear arithmetic      *)
(* on the assumptions that mention no state, word or power (the bounds       *)
(* 2 EXP (8 * 4280) would be expanded into numerals), the bytes of puts      *)
(* with the side conditions proved by it, and the split of a read at the     *)
(* boundaries of the parts.                                                  *)
(* ------------------------------------------------------------------------- *)

let (S2N_SER_ARITH_TAC:tactic) =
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

(* The bytes of puts, with the side conditions proved by S2N_SER_ARITH_TAC   *)

let S2N_SER_BYTES_PUT_TAC =
  let c1,c23 = CONJ_PAIR S2N_SER_BYTES_PUT in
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
                [S2N_SER_ARITH_TAC;
                 DISCH_THEN(fun th ->
                   REWRITE_TAC[MATCH_MP (SPECL [x;k;l;v;p;m] c1) th])]
    and try2 = SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
                               (mk_binop `(+):num->num->num` k l) p) MP_TAC
               THENL
                [S2N_SER_ARITH_TAC;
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

let S2N_SER_SPLIT_TAC =
  let rec tac pieces (asl,w) =
    match pieces with
      [] -> ALL_TAC (asl,w)
    | [b,l] ->
        let lt = lhand w in
        let comp = rand(rator lt) in
        let pr = rand(rand comp) in
        let len = rand pr in
        (SUBGOAL_THEN (mk_eq(len,l)) MP_TAC THENL
          [S2N_SER_ARITH_TAC; DISCH_THEN SUBST1_TAC]) (asl,w)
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
        let th = SPECL [a; y; b; l; m; s] S2N_SER_READ_SPLIT in
        let eq1 = mk_eq(mk_binop `(+):num->num->num` l m, len)
        and eq2 = mk_eq(mk_binop `(+):num->num->num` b l, b') in
        let arith_then tm k =
          if lhs tm = rhs tm then k []
          else SUBGOAL_THEN tm MP_TAC THENL
                [S2N_SER_ARITH_TAC; DISCH_THEN(fun th -> k [th])] in
        (arith_then eq1 (fun e1 ->
          arith_then eq2 (fun e2 ->
            MATCH_MP_TAC (REWRITE_RULE(e1 @ e2) th) THEN
            CONJ_TAC THENL [ALL_TAC; tac rest]))) (asl,w) in
  tac;;

let S2N_SER_PUT_SAME = prove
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

let S2N_SER_READ_BOUND = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v ==> v < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

let S2N_SER_PIECE_TAC y =
  EXPAND_TAC y THEN S2N_SER_BYTES_PUT_TAC THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  W(fun (asl,w) ->
    let bnds = mapfilter (fun (_,th) -> MATCH_MP S2N_SER_READ_BOUND th) asl in
    ASM_SIMP_TAC(MOD_LT :: bnds));;

(* ------------------------------------------------------------------------- *)
(* The connection from its six parts around the region (conn + wo,wl)        *)
(* and the bitmaps of the requests and responses received (3 bytes at 83     *)
(* and 86), for a region below or above the 9 bytes of the bitmaps from      *)
(* 80, and the table from its parts around the processed byte of an          *)
(* entry.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_CONN_BELOW = prove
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
    REPEAT(MATCH_MP_TAC S2N_SER_PUT_BOUND THEN CONJ_TAC THENL
            [ALL_TAC; S2N_SER_ARITH_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_SER_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (conn:int64) (word 0) = conn`)) THEN
  SUBST1_TAC(ARITH_RULE `4280 = 4280 - 0`) THEN
  S2N_SER_SPLIT_TAC [`0`,`wo:num`; `wo:num`,`wl:num`;
                     `wo + wl:num`,`83 - (wo + wl):num`;
                     `83`,`3`; `86`,`3`; `89`,`4191`] THEN
  S2N_SER_PIECE_TAC "y");;

let S2N_SER_CONN_ABOVE = prove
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
    REPEAT(MATCH_MP_TAC S2N_SER_PUT_BOUND THEN CONJ_TAC THENL
            [ALL_TAC; S2N_SER_ARITH_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_SER_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (conn:int64) (word 0) = conn`)) THEN
  SUBST1_TAC(ARITH_RULE `4280 = 4280 - 0`) THEN
  S2N_SER_SPLIT_TAC [`0`,`83`; `83`,`3`; `86`,`3`; `89`,`wo - 89:num`;
                     `wo:num`,`wl:num`;
                     `wo + wl:num`,`4280 - (wo + wl):num`] THEN
  S2N_SER_PIECE_TAC "y");;

let S2N_SER_TABLE_PUT = prove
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
   [EXPAND_TAC "y" THEN MATCH_MP_TAC S2N_SER_PUT_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP S2N_SER_BYTES_ALL th)]) THEN
  SUBST1_TAC(SYM(WORD_RULE `word_add (parsed:int64) (word 0) = parsed`)) THEN
  SUBST1_TAC(ARITH_RULE `704 = 704 - 0`) THEN
  S2N_SER_SPLIT_TAC [`0`,`q:num`; `q:num`,`1`;
                     `q + 1`,`704 - (q + 1)`] THEN
  S2N_SER_PIECE_TAC "y");;

let S2N_SER_BYTES8_TO_1 = prove
 (`!(a:int64) w s. read (memory :> bytes8 a) s = w
                   ==> read (memory :> bytes(a,1)) s = val w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SER_READ_WORDS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_SER_OR1 = prove
 (`!p:byte. bit 0 p ==> word_or p (word 1) = p`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; DIMINDEX_8] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_SER_PUT_BITMAPS_SAME = prove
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
    [REWRITE_TAC[S2N_SER_PUT_SAME] THEN EXPAND_TAC "y" THEN
     S2N_SER_BYTES_PUT_TAC THEN REWRITE_TAC[];
     REWRITE_TAC[S2N_SER_PUT_SAME]])));;

(* ------------------------------------------------------------------------- *)
(* The merged corollary of the theorem of s2n_extension_process for one      *)
(* type: either the error of s2n_elp_call_error_gcc13_O2, or the success,    *)
(* with the connection and the table as s2n_elp_call_conn_gcc13_O2 and       *)
(* s2n_elp_mark_gcc13_O2 give them, in one frame (the whole connection       *)
(* and table). The region of the callbacks is (conn + wo,wl), its            *)
(* contents the bytes of c there.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_CALL_STMT =
 `!ext conn parsed iana resp minv recvf mfn wo wl d b cw' err mb mw' merr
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
          ea,el; conn,s2n_connection_size] /\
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
                  s2n_elp_call_conn_gcc13_O2 iana resp minv wo wl cw' mw' c
                   t /\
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

let S2N_SER_READ_BYTES_ALT = prove
 (`!(a:int64) n X s.
     read (memory :> bytes(a,n)) s = X
     ==> (!k m. k + m <= n
                ==> read (memory :> bytes(word_add a (word k),m)) s =
                    s2n_elp_bytes_gcc13_O2 X k m) /\
         (!m. m <= n
              ==> read (memory :> bytes(a,m)) s =
                  s2n_elp_bytes_gcc13_O2 X 0 m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC S2N_SER_READ_BYTES THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`a:int64`; `n:num`; `X:num`; `0`; `m:num`; `s:armstate`]
      S2N_SER_READ_BYTES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0]]);;

(* A read of bytes of the connection or of the table at s0 from its bytes    *)

let S2N_SER_PIECE_FACT_TAC =
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP S2N_SER_READ_BYTES_ALT th in
    FIRST [MATCH_MP_TAC (CONJUNCT1 th'); MATCH_MP_TAC (CONJUNCT2 th')]) THEN
  S2N_SER_ARITH_TAC;;

(* The bounds of the bytes of the connection and of the table, in a form     *)
(* that NONOVERLAPPING_TAC's arithmetic leaves alone (it would expand the    *)
(* powers 2 EXP (8 * 4280) into numerals)                                    *)

let s2n_ser_fits_gcc13_O2 = new_definition
 `s2n_ser_fits_gcc13_O2 (x:num) (n:num) <=> x < 2 EXP (8 * n)`;;

let S2N_SER_READ_FITS = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v
                     ==> s2n_ser_fits_gcc13_O2 v n`,
  REWRITE_TAC[s2n_ser_fits_gcc13_O2; S2N_SER_READ_BOUND]);;

(* The facts of the precondition of s2n_extension_process at s0, with the    *)
(* bounds of the bytes c and t                                               *)

let S2N_SER_CALL_FACTS_TAC =
  MAP_EVERY (fun v -> FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = v &&
       can (find_term ((=) `memory`)) (concl th)
    then ASSUME_TAC(MATCH_MP S2N_SER_READ_FITS th) else NO_TAC))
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
    REWRITE_TAC[S2N_SER_READ_WORDS; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN TRY AP_TERM_TAC THEN S2N_SER_PIECE_FACT_TAC;
    ALL_TAC];;

let S2N_SER_ENSURES_TAC ttac =
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
           (concl th) then ttac th else NO_TAC);;

let S2N_SER_TABLE_PIECES_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(parsed,32 * e + 28)) s0 =
    s2n_elp_bytes_gcc13_O2 t 0 (32 * e + 28) /\
    read (memory :> bytes(word_add parsed (word((32 * e + 28) + 1)),
                          704 - ((32 * e + 28) + 1))) s0 =
    s2n_elp_bytes_gcc13_O2 t ((32 * e + 28) + 1) (704 - ((32 * e + 28) + 1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN S2N_SER_PIECE_FACT_TAC; ALL_TAC];;

let S2N_SER_TABLE_JOIN_TAC =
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
      let th' = MATCH_MP S2N_SER_BYTES8_TO_1 th in
      let v = rand(concl th') in
      ASSUME_TAC th' THEN
      MP_TAC(SPECL [`parsed:int64`; `t:num`; `32 * e + 28`; v; s]
        S2N_SER_TABLE_PUT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM s2n_ser_fits_gcc13_O2] THEN S2N_SER_ARITH_TAC;
      DISCH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For an unsupported type no callback is called: the contracts for the      *)
(* region (word pc,1), which overlaps the image, hold vacuously.             *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_NOT_NONOVERLAPPING = prove
 (`!(a:int64) n. ~(n = 0) ==> ~nonoverlapping (a,1) (a,n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
  REWRITE_TAC[CONG_REFL] THEN ASM_ARITH_TAC);;

let S2N_SER_CONTRACTS_VACUOUS = prove
 (`!f n pc tga mmf msf tlsb ea el ev conn cc cw d b cw' err mb mw' merr.
     s2n_extension_recv_recv_contract_gcc13_O2 f n pc tga mmf msf tlsb ea el
      ev conn cc (word pc) 1 cw d b cw' err /\
     s2n_extension_is_missing_if_missing_contract_gcc13_O2 f n pc tga mmf msf
      tlsb ea el ev conn cc (word pc) 1 cw mb mw' merr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2;
              s2n_extension_is_missing_if_missing_contract_gcc13_O2; ALL] THEN
  MP_TAC(SPECL [`word pc:int64`; `libs2n_size:num`]
    S2N_SER_NOT_NONOVERLAPPING) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The instance of the theorem of s2n_extension_process for a supported      *)
(* type, with the fields of the entry, the version, the bitmaps and the      *)
(* region abbreviated.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_NONOVERLAPPING_TAC =
  NONOVERLAPPING_TAC ORELSE
  (FIRST_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
     can (find_term ((=) `wo:num`)) (concl th))) THEN
   NONOVERLAPPING_TAC);;

let S2N_SER_CALL_SETUP_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) = `MEM (iana:int16) s2n_supported_extensions_gcc13_O2`))
   THEN ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_SER_ID]; ALL_TAC] THEN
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
    REPEAT CONJ_TAC THEN S2N_SER_NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI];;

(* ------------------------------------------------------------------------- *)
(* The ends of the corollary: an error, a success that changes only the      *)
(* table, and a success that writes the region (if_missing) or the region    *)
(* and a bitmap (recv), for a region below or above the bitmaps.             *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_CALL0_TAC =
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_SER_CALL_FACTS_TAC;;

let S2N_SER_BIG_TAC =
  S2N_SER_ENSURES_TAC MP_TAC THEN ARM_BIGSTEP_TAC S2N_SER_EXEC "s1";;

let S2N_SER_ERR_LEAF_TAC =
  S2N_SER_CALL0_TAC THEN S2N_SER_BIG_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[s2n_elp_code_gcc13_O2; option_DISTINCT];;

let S2N_SER_OK0_LEAF_TAC =
  S2N_SER_CALL0_TAC THEN S2N_SER_TABLE_PIECES_TAC THEN S2N_SER_BIG_TAC THEN
  S2N_SER_TABLE_JOIN_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[S2N_SER_OR1];;

let S2N_SER_CONN_PIECES_BELOW_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(conn,wo)) s0 = s2n_elp_bytes_gcc13_O2 c 0 wo /\
    read (memory :> bytes(word_add conn (word(wo + wl)),83 - (wo + wl))) s0 =
    s2n_elp_bytes_gcc13_O2 c (wo + wl) (83 - (wo + wl)) /\
    read (memory :> bytes(word_add conn (word 89),4191)) s0 =
    s2n_elp_bytes_gcc13_O2 c 89 4191`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_SER_PIECE_FACT_TAC; ALL_TAC];;

let S2N_SER_CONN_PIECES_ABOVE_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes(conn,83)) s0 = s2n_elp_bytes_gcc13_O2 c 0 83 /\
    read (memory :> bytes(word_add conn (word 89),wo - 89)) s0 =
    s2n_elp_bytes_gcc13_O2 c 89 (wo - 89) /\
    read (memory :> bytes(word_add conn (word(wo + wl)),4280 - (wo + wl)))
         s0 =
    s2n_elp_bytes_gcc13_O2 c (wo + wl) (4280 - (wo + wl))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_SER_PIECE_FACT_TAC; ALL_TAC];;

let S2N_SER_VALUE asl tm =
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = tm)
                     asl)));;

let S2N_SER_CONN_JOIN_TAC lemma =
  W(fun (asl,w) ->
    let s = rand w in
    let rd c = mk_comb(mk_comb(`read:(armstate,num)component->armstate->num`,
                               c), s) in
    let v = S2N_SER_VALUE asl
              (rd `memory :> bytes(word_add conn (word wo),wl)`)
    and x = S2N_SER_VALUE asl
              (rd `memory :> bytes(word_add conn (word 83),3)`)
    and z = S2N_SER_VALUE asl
              (rd `memory :> bytes(word_add conn (word 86),3)`) in
    MP_TAC(SPECL [`conn:int64`; `c:num`; `wo:num`; `wl:num`; v; x; z; s]
             lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM s2n_ser_fits_gcc13_O2] THEN S2N_SER_ARITH_TAC;
      DISCH_TAC]);;

(* A call that writes the region: the bitmaps unchanged (if_missing) or one  *)
(* of them set (recv), for a region below or above the bitmaps               *)

let S2N_SER_OKW_LEAF_TAC missing =
  let finish =
    if missing then
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `read (memory :> bytes(conn,4280)) s1`)) THEN
      MAP_EVERY (fun tm -> FIRST_ASSUM(fun th ->
        if concl th = tm then REWRITE_TAC[SYM th] else NO_TAC))
       [`s2n_elp_bytes_gcc13_O2 c 83 3 = rcv`;
        `s2n_elp_bytes_gcc13_O2 c 86 3 = rsp`] THEN
      SUBGOAL_THEN `wo + wl <= 83 \/ 89 <= wo` MP_TAC THENL
       [(DISJ1_TAC THEN S2N_SER_ARITH_TAC) ORELSE
        (DISJ2_TAC THEN S2N_SER_ARITH_TAC);
        DISCH_THEN(fun th ->
          REWRITE_TAC[MATCH_MP S2N_SER_PUT_BITMAPS_SAME th])]
      THEN DISCH_TAC
    else ALL_TAC in
  let leaf pieces lemma =
    S2N_SER_CALL0_TAC THEN S2N_SER_TABLE_PIECES_TAC THEN pieces THEN
    S2N_SER_BIG_TAC THEN S2N_SER_TABLE_JOIN_TAC THEN
    S2N_SER_CONN_JOIN_TAC lemma THEN finish THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[S2N_SER_OR1] in
  FIRST_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
    can (find_term ((=) `wo:num`)) (concl th))) THENL
   [leaf S2N_SER_CONN_PIECES_BELOW_TAC S2N_SER_CONN_BELOW;
    leaf S2N_SER_CONN_PIECES_ABOVE_TAC S2N_SER_CONN_ABOVE];;

(* ------------------------------------------------------------------------- *)
(* The corollary: an unsupported type, and the cases of the theorem of       *)
(* s2n_extension_process for a supported one.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_CALL_UNSUPPORTED_TAC =
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana <= 21` ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_SER_ID; LE_REFL]; ALL_TAC] THEN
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
  ASM_REWRITE_TAC[S2N_SER_CONTRACTS_VACUOUS] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_SER_ERR_LEAF_TAC;;

let S2N_SER_CALL_MAIN_TAC =
  S2N_SER_CALL_SETUP_TAC THEN
  ASM_CASES_TAC `bit 0 (pproc:byte)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SER_OK0_LEAF_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `pdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `mfn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [S2N_SER_ERR_LEAF_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `bit 0 (resp:byte) /\ ~ODD(snt DIV 2 EXP e)` THEN
    ASM_REWRITE_TAC[] THENL [S2N_SER_OK0_LEAF_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THEN
    ASM_REWRITE_TAC[] THENL [S2N_SER_OK0_LEAF_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `mb:bool` THEN ASM_REWRITE_TAC[] THENL
     [S2N_SER_OKW_LEAF_TAC true; S2N_SER_ERR_LEAF_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `ptype:int16 = iana` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; S2N_SER_ERR_LEAF_TAC] THEN
  ASM_CASES_TAC `recvf:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SER_ERR_LEAF_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (resp:byte) /\ ~ODD(snt DIV 2 EXP e)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_SER_ERR_LEAF_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_SER_OK0_LEAF_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SER_OKW_LEAF_TAC false; S2N_SER_ERR_LEAF_TAC;
    S2N_SER_OKW_LEAF_TAC false; S2N_SER_ERR_LEAF_TAC];;

let S2N_SER_CALL = prove
 (S2N_SER_CALL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[s2n_elp_call_error_gcc13_O2; s2n_elp_call_conn_gcc13_O2;
              s2n_elp_type_error_gcc13_O2; s2n_elp_type_conn_gcc13_O2;
              s2n_elp_mark_gcc13_O2] THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THENL
   [S2N_SER_CALL_MAIN_TAC; S2N_SER_CALL_UNSUPPORTED_TAC]);;

(* ------------------------------------------------------------------------- *)
(* More facts about the internal ids (as in                                  *)
(* s2n_extension_list_recv_proof.ml): the type of an id, and the ids of      *)
(* distinct supported types.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_IDX = prove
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

let S2N_SER_SUPPORTED_DISTINCT = prove
 (`PAIRWISE (\x y. ~(x = y)) s2n_supported_extensions_gcc13_O2`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_SER_LENGTH_SUPPORTED = prove
 (`LENGTH s2n_supported_extensions_gcc13_O2 = 21`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let S2N_SER_IDS = prove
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
    S2N_SER_IDX)) THEN
  REWRITE_TAC[S2N_SER_LENGTH_SUPPORTED; S2N_SER_SUPPORTED_DISTINCT] THEN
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

(* ------------------------------------------------------------------------- *)
(* The fields of the entries of the table after the first i calls of         *)
(* s2n_extension_list_process: the data pointers and types do not change,    *)
(* and the processed flag of an entry is set if it was or if one of the      *)
(* calls was for a type with its id.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_BIT0_OR1 = prove
 (`!x:byte. bit 0 (word_or x (word 1))`,
  REWRITE_TAC[BIT_WORD_OR; DIMINDEX_8; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let S2N_SER_MARK_FIELDS = prove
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
    FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SER_BYTES_PUT)) THEN
           ASM_ARITH_TAC;
           MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SER_BYTES_PUT)) THEN
           ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISJ_CASES_TAC(ARITH_RULE `e <= e' \/ e' < e:num`) THEN AP_TERM_TAC THEN
    FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SER_BYTES_PUT)) THEN
           ASM_ARITH_TAC;
           MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SER_BYTES_PUT)) THEN
           ASM_ARITH_TAC];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [s2n_elp_pproc_gcc13_O2] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_SER_BYTES_PUT)] THEN
    EXPAND_TAC "v" THEN REWRITE_TAC[ARITH_RULE `8 * 1 = 8`] THEN
    SIMP_TAC[MOD_LT; REWRITE_RULE[DIMINDEX_8] (ISPEC `x:byte` VAL_BOUND);
             WORD_VAL];
    REWRITE_TAC[s2n_elp_pproc_gcc13_O2] THEN AP_TERM_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `e < e' \/ e' < e \/ e = e':num`) THENL
     [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SER_BYTES_PUT)) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
     [MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SER_BYTES_PUT)) THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[]]]);;

let S2N_SER_TABLE_FIELDS = prove
 (`!iana pt i e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_pdata_gcc13_O2 pt e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_ptype_gcc13_O2 pt e /\
     (bit 0 (s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e) <=>
      bit 0 (s2n_elp_pproc_gcc13_O2 pt e) \/
      (?j. j < i /\ s2n_extension_id_gcc13_O2 (iana j) = e))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_elp_table_gcc13_O2; S2N_SER_MARK_FIELDS; CONJUNCT1 LT]
  THEN X_GEN_TAC `e:num` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[S2N_SER_BIT0_OR1] THENL
   [MESON_TAC[LT]; ASM_MESON_TAC[LT]]);;

(* ------------------------------------------------------------------------- *)
(* The call for one type in terms of the state of its entry, and the list:   *)
(* for a table whose entries of the supported types are processed for the    *)
(* types pre, and have data and their type for the types of es, the errors   *)
(* and the bytes of the connection that s2n_extension_list_process_spec.ml   *)
(* gives (for a table outside the connection) are those of                   *)
(* s2n_extension_list_recv_spec.ml.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_TYOK = prove
 (`!iana resp minv recvf mfn b err mb merr proc recd tyok c.
     (recd ==> tyok)
     ==> s2n_elp_type_error_gcc13_O2 iana resp minv recvf mfn b err mb merr
          proc recd tyok c =
         s2n_elp_type_error_gcc13_O2 iana resp minv recvf mfn b err mb merr
          proc recd T c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_type_error_gcc13_O2] THEN
  ASM_CASES_TAC `recd:bool` THEN ASM_SIMP_TAC[]);;

let S2N_SER_UNSUPPORTED = prove
 (`!iana resp minv recvf mfn b err mb merr proc recd tyok c.
     ~MEM iana s2n_supported_extensions_gcc13_O2
     ==> s2n_elp_type_error_gcc13_O2 iana resp minv recvf mfn b err mb merr
          proc recd tyok c = SOME S2N_ERR_UNRECOGNIZED_EXTENSION`,
  SIMP_TAC[s2n_elp_type_error_gcc13_O2]);;

let S2N_SER_STEP = prove
 (`!pre iana resp minv recvf mfn wo wl b cw' err mb mw' merr pt
    (es:tls_exts) i c.
     (!t. MEM t s2n_supported_extensions_gcc13_O2
          ==> ((bit 0 (s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t))
                <=> MEM t pre) /\
               (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
                word 0 <=> ~MEM t (MAP FST es)) /\
               (MEM t (MAP FST es)
                ==> s2n_elp_ptype_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
                    t))) /\
     MEM (iana i) s2n_supported_extensions_gcc13_O2
     ==> s2n_elp_call_error_gcc13_O2 (iana i) (resp i) (minv i) (recvf i)
          (mfn i) (b i) (err i) (mb i) (merr i) c
          (s2n_elp_table_gcc13_O2 iana pt i) =
         s2n_elp_type_error_gcc13_O2 (iana i) (resp i) (minv i) (recvf i)
          (mfn i) (b i) (err i) (mb i) (merr i)
          (MEM (iana i) pre \/ (?j. j < i /\ iana j = iana i))
          (MEM (iana i) (MAP FST es)) T c /\
         s2n_elp_call_conn_gcc13_O2 (iana i) (resp i) (minv i) (wo i) (wl i)
          (cw' i) (mw' i) c (s2n_elp_table_gcc13_O2 iana pt i) =
         s2n_elp_type_conn_gcc13_O2 (iana i) (resp i) (minv i) (wo i) (wl i)
          (cw' i) (mw' i)
          (MEM (iana i) pre \/ (?j. j < i /\ iana j = iana i))
          (MEM (iana i) (MAP FST es)) c`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `(iana:num->int16) i`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_elp_call_error_gcc13_O2; s2n_elp_call_conn_gcc13_O2;
              S2N_SER_TABLE_FIELDS] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. s2n_extension_id_gcc13_O2 ((iana:num->int16) j) =
        s2n_extension_id_gcc13_O2 (iana i) <=> iana j = iana i`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[S2N_SER_IDS]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_SER_TYOK THEN ASM_REWRITE_TAC[]);;

let S2N_SER_BRIDGE = prove
 (`!pre iana resp minv recvf mfn wo wl b cw' err mb mw' merr cc pt es.
     (!t. MEM t s2n_supported_extensions_gcc13_O2
          ==> ((bit 0 (s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t))
                <=> MEM t pre) /\
               (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
                word 0 <=> ~MEM t (MAP FST es)) /\
               (MEM t (MAP FST es)
                ==> s2n_elp_ptype_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
                    t)))
     ==> !i. s2n_elp_error_gcc13_O2 F iana resp minv recvf mfn wo wl b cw' err
              mb mw' merr cc pt i =
             s2n_elr_error_gcc13_O2 pre iana resp minv recvf mfn wo wl b cw'
              err mb mw' merr cc es i /\
             (s2n_elp_error_gcc13_O2 F iana resp minv recvf mfn wo wl b cw'
               err mb mw' merr cc pt i = NONE
              ==> s2n_elp_conn_gcc13_O2 F iana resp minv wo wl cw' mw' cc pt
                   i =
                  s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw' cc es
                   i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_elp_error_gcc13_O2; s2n_elr_error_gcc13_O2;
              s2n_elp_conn_gcc13_O2; s2n_elr_conn_gcc13_O2;
              s2n_elp_with_table_gcc13_O2] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC
   `s2n_elr_error_gcc13_O2 pre iana resp minv recvf mfn wo wl b cw' err mb
     mw' merr cc es i = NONE` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `MEM ((iana:num->int16) i) s2n_supported_extensions_gcc13_O2`
  THENL
   [MP_TAC(SPECL [`pre:int16 list`; `iana:num->int16`; `resp:num->byte`;
                  `minv:num->int16`; `recvf:num->int64`; `mfn:num->int64`;
                  `wo:num->num`; `wl:num->num`; `b:num->bool`;
                  `cw':num->num`; `err:num->num`; `mb:num->bool`;
                  `mw':num->num`; `merr:num->num`; `pt:num`; `es:tls_exts`;
                  `i:num`;
                  `s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw' cc
                    es i`] S2N_SER_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_elp_call_error_gcc13_O2] THEN
    ASM_SIMP_TAC[S2N_SER_UNSUPPORTED; option_DISTINCT]]);;

(* ------------------------------------------------------------------------- *)
(* The decoded extensions: lists (as in s2n_extension_list_parse_proof.ml),  *)
(* the data of the extension j at 2 + 4 bytes after the encodings of those   *)
(* before it in the bytes l, the distinct supported types, and the data of   *)
(* a type (s2n_elr_data_gcc13_O2).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) xs ys.
     tls_list e (APPEND xs ys) = APPEND (tls_list e xs) (tls_list e ys)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_SER_SUB_LIST_SNOC = prove
 (`!(l:A list) i.
     i < LENGTH l ==> SUB_LIST(0,i + 1) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_1]);;

let S2N_SER_TLS_LIST_EL = prove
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
  ASM_SIMP_TAC[S2N_SER_SUB_LIST_SNOC] THEN
  REWRITE_TAC[S2N_SER_TLS_LIST_APPEND; TLS_LIST_CLAUSES;
              APPEND_NIL; GSYM APPEND_ASSOC]);;

let S2N_SER_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_SER_SUB_LIST_MID = prove
 (`!(p:A list) x q k m.
     LENGTH p = k /\ LENGTH x = m
     ==> SUB_LIST(k,m) (APPEND p (APPEND x q)) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A list`; `APPEND x (q:A list)`; `0`; `m:num`]
    S2N_SER_SUB_LIST_APPEND_RIGHT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]);;

let S2N_SER_EXTENSION = prove
 (`!e. tls_extension e =
       APPEND (tls_u16 (FST e))
        (APPEND (tls_uint 2 (LENGTH(SND e))) (SND e))`,
  REWRITE_TAC[FORALL_PAIR_THM; tls_extension; tls_vector]);;

let S2N_SER_DECODE = prove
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
   [MATCH_MP S2N_SER_TLS_LIST_EL th]) THEN
  REWRITE_TAC[S2N_SER_EXTENSION; GSYM APPEND_ASSOC] THEN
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
    MATCH_MP_TAC S2N_SER_SUB_LIST_MID THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC]);;

let S2N_SER_DISTINCT_EL = prove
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

let S2N_SER_DATA_NONE = prove
 (`!t es. ~MEM t (MAP FST es) ==> s2n_elr_data_gcc13_O2 t es = []`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_elr_data_gcc13_O2; MAP; MEM] THEN
  ASM_MESON_TAC[]);;

let S2N_SER_DATA_EL = prove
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
(* The table that s2n_extension_list_parse makes, as the bytes pt: the       *)
(* fields of the entries from the reads of the entries, those of a zero      *)
(* entry, and the state of the entry of a supported type (received or not,   *)
(* with its data in the bytes l of the stuffer).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_PT_FIELDS = prove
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
              S2N_SER_READ_WORDS; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_SER_READ_BYTES THEN EXISTS_TAC `704` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_SER_ZERO_BYTES = prove
 (`!(list:int64) pt s e k m.
     read (memory :> bytes(list,704)) s = pt /\ e < 21 /\ k + m <= 32 /\
     read (memory :> bytes(word_add list (word(32 * e)),32)) s = 0
     ==> s2n_elp_bytes_gcc13_O2 pt (32 * e + k) m = 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add list (word(32 * e + k)),m)) s =
    s2n_elp_bytes_gcc13_O2 pt (32 * e + k) m`
   (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC S2N_SER_READ_BYTES THEN EXISTS_TAC `704` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN
  MP_TAC(SPECL [`word_add list (word(32 * e)):int64`; `32`; `0`; `k:num`;
                `m:num`; `s:armstate`] S2N_SER_READ_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_0; MOD_0]);;

let S2N_SER_ZERO_ENTRY = prove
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
    S2N_SER_ZERO_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun (k,m) -> MP_TAC(SPECL [k;m] th))
    [`0`,`8`; `8`,`4`; `28`,`1`]) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SER_PARSED_EXTENSION = prove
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

let S2N_SER_VAL_PTR = prove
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

let S2N_SER_FIELDS = prove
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
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SER_DECODE) THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 t < 21` ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_SER_IDS]; ALL_TAC] THEN
  MP_TAC(SPECL [`list:int64`; `pt:num`; `s:armstate`;
                `s2n_extension_id_gcc13_O2 t`] S2N_SER_PT_FIELDS) THEN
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
    ASM_REWRITE_TAC[S2N_SER_PARSED_EXTENSION] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[BIT_WORD_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `SUB_LIST:num#num->byte list->byte list`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `s2n_elr_data_gcc13_O2 (FST(EL j es)) es = SND(EL j (es:tls_exts))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_SER_DATA_EL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC S2N_SER_DISTINCT_EL THEN ASM_REWRITE_TAC[];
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
        S2N_SER_VAL_PTR) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
      REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC;
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    (* Not received: the entry of the id is zeros *)
    REMOVE_THEN "zero" (MP_TAC o SPEC `s2n_extension_id_gcc13_O2 t`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`t:int16`; `FST(EL j (es:tls_exts))`]
        (last(CONJUNCTS S2N_SER_IDS))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~MEM (t:int16) (MAP FST (es:tls_exts))` THEN
      REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `EL j (es:tls_exts)` THEN
      ASM_SIMP_TAC[MEM_EL];
      DISCH_TAC] THEN
    MP_TAC(SPECL [`list:int64`; `pt:num`; `s:armstate`;
                  `s2n_extension_id_gcc13_O2 t`] S2N_SER_ZERO_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[S2N_SER_DATA_NONE; BIT_WORD_0; VAL_WORD_0]]);;

(* ------------------------------------------------------------------------- *)
(* The constant data that s2n_extension_list_process reads (the entry of the *)
(* list at L, the table of the ids and the types), as a predicate of the     *)
(* state that the frame of the function preserves (as in                     *)
(* s2n_extension_list_process_proof.ml), so that they are carried over the   *)
(* calls of memset and s2n_extension_list_parse.                             *)
(* ------------------------------------------------------------------------- *)

let s2n_ser_cdata_gcc13_O2 = new_definition
 `s2n_ser_cdata_gcc13_O2 (pc:num) (list_type:int32) (L:int64) (arr:int64)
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

let s2n_ser_frame_gcc13_O2 = new_definition
 `s2n_ser_frame_gcc13_O2 (stackpointer:int64) (stuffer:int64) (conn:int64)
                         (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 1488),1488);
              memory :> bytes(word_add stuffer (word 24),4);
              memory :> bytes(word_add stuffer (word 36),1);
              memory :> bytes(conn,s2n_connection_size);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_SER_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SER_CDATA_PRESERVED = prove
 (`!pc list_type L arr n tys iana resp minv recvf mfn stackpointer stuffer
    conn tlsb.
     (val list_type < S2N_EXTENSION_LIST_IDS_COUNT
      ==> ALL (nonoverlapping (L,16))
           [word_sub stackpointer (word 1488),1488; stuffer,40;
            conn,s2n_connection_size; tlsb,libs2n_tls_size]) /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 1488),1488; stuffer,40;
          conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 1488),1488; stuffer,40;
          conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 1488),1488; stuffer,40;
                conn,s2n_connection_size; tlsb,libs2n_tls_size])
     ==> !s s'.
           s2n_ser_cdata_gcc13_O2 pc list_type L arr n tys iana resp minv
            recvf mfn s /\
           s2n_ser_frame_gcc13_O2 stackpointer stuffer conn tlsb s s'
           ==> s2n_ser_cdata_gcc13_O2 pc list_type L arr n tys iana resp
                minv recvf mfn s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_ser_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_ser_cdata_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `16`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `arr:int64`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THEN S2N_SER_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_SER_READ_FRAME_TAC THEN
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
    REPEAT CONJ_TAC THEN S2N_SER_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_SER_CDATA_TAC s =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(f,s') when s' = s &&
        (match fst(strip_comb(concl th)) with
           Const(n,_) -> n = "s2n_ser_cdata_gcc13_O2" | _ -> false) ->
        STRIP_ASSUME_TAC(REWRITE_RULE[s2n_ser_cdata_gcc13_O2] th)
    | _ -> NO_TAC);;

let S2N_SER_CDATA_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let dth = snd(find (fun (_,th) ->
      match concl th with
        Comb(f,Var("s0",_)) ->
          (match fst(strip_comb(concl th)) with
             Const(n,_) -> n = "s2n_ser_cdata_gcc13_O2" | _ -> false)
      | _ -> false) asl) in
    let dtm = mk_comb(rator(concl dth),s) in
    SUBGOAL_THEN dtm ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_ser_frame_gcc13_O2")) (concl th))) THEN
      EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_ser_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Byte lists and regions inside the bytes of the stuffer, and the theorem   *)
(* of s2n_extension_list_process for the table that s2n_extension_list_parse *)
(* makes (outside the connection), with the processing in terms of the       *)
(* extensions es as s2n_extension_list_recv_spec.ml states it.               *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist;
              READ_MEMORY_BYTES_TRIVIAL]);;

let S2N_SER_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SER_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_SER_SPLIT3 = prove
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

let S2N_SER_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SER_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_SER_SPLIT3) THEN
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
  REWRITE_TAC[S2N_SER_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_SER_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_SER_NONOVERLAPPING_SUB = prove
 (`!(a:int64) n k p b m.
     nonoverlapping (a,n) (b,m) /\ k + p <= n
     ==> nonoverlapping (word_add a (word k),p) (b,m)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k + i:num`; `j:num`] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_SER_NONOVERLAPPING_0 = prove
 (`!(a:int64) b m. nonoverlapping (a,0) (b,m)`,
  REWRITE_TAC[NONOVERLAPPING; CONJUNCT1 LT]);;

let S2N_SER_DATA_REGION = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32) (wc:int32) (X:int64) m.
     nonoverlapping (bdata,val bsize) (X,m) /\
     val rc <= val wc /\ val wc <= val bsize
     ==> nonoverlapping (word_add bdata (word(val rc)),val wc - val rc) (X,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_SER_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `val(bsize:int32)` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_SER_DATA_REGION_TAC =
  ASSUM_LIST(fun ths ->
    let ar = CONJ (ASSUME `val(rc:int32) <= val(wc:int32)`)
                  (ASSUME `val(wc:int32) <= val(bsize:int32)`) in
    MAP_EVERY (fun th ->
      try ASSUME_TAC(MATCH_MP S2N_SER_DATA_REGION (CONJ th ar))
      with Failure _ -> ALL_TAC) ths);;

let S2N_SER_PROCESS_STMT =
 `!list_type conn parsed pre n arr tys iana resp minv recvf mfn wo wl
   b cw' err mb mw' merr cc bdata rc wc l es pt
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!i. i < n /\ MEM (iana i) s2n_supported_extensions_gcc13_O2 /\
          s2n_elr_error_gcc13_O2 pre iana resp minv recvf mfn wo wl b cw' err
           mb mw' merr cc es i = NONE
          ==> (~(recvf i = word 0)
               ==> s2n_extension_recv_recv_contract_gcc13_O2 (recvf i) 512
                    pc tga mmf msf tlsb ea el ev conn
                    (s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw'
                      cc es i)
                    (word_add conn (word(wo i))) (wl i)
                    (s2n_elp_bytes_gcc13_O2
                      (s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw'
                        mw' cc es i)
                      (wo i) (wl i))
                    (s2n_elr_data_gcc13_O2 (iana i) es) (b i) (cw' i)
                    (err i)) /\
              (~(mfn i = word 0)
               ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2
                    (mfn i) 256 pc tga mmf msf tlsb ea el ev conn
                    (s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw'
                      cc es i)
                    (word_add conn (word(wo i))) (wl i)
                    (s2n_elp_bytes_gcc13_O2
                      (s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw'
                        mw' cc es i)
                      (wo i) (wl i))
                    (mb i) (mw' i) (merr i))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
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
     ~(parsed = word 0) /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
          conn,s2n_connection_size;
          parsed,s2n_parsed_extensions_list_size] /\
     (!j. j < n
          ==> ~(tys j = word 0) /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 736),736;
                tlsb,libs2n_tls_size; conn,s2n_connection_size;
                parsed,s2n_parsed_extensions_list_size] /\
              wo j + wl j <= s2n_connection_size /\
              (wo j + wl j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo j)) /\
     ~(bdata = word 0) /\ val bdata + val(wc:int32) < 2 EXP 64 /\
     val(rc:int32) <= val wc /\ LENGTH l = val wc - val rc /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size;
          parsed,s2n_parsed_extensions_list_size] /\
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
               s2n_ser_cdata_gcc13_O2 pc list_type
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
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if ~(s2n_elr_error_gcc13_O2 pre iana resp minv recvf mfn
                           wo wl b cw' err mb mw' merr cc es n = NONE) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_elp_code_gcc13_O2
                        (s2n_elr_error_gcc13_O2 pre iana resp minv recvf mfn
                          wo wl b cw' err mb mw' merr cc es n))
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(conn,s2n_connection_size)) s =
                  s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw' cc es
                   n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 736),736);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SER_PERJ_TAC =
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
       [MATCH_MP_TAC S2N_SER_VAL_PTR THEN
        MAP_EVERY EXISTS_TAC
         [`LENGTH(s2n_elr_data_gcc13_O2 ((iana:num->int16) j) es)`;
          `val(wc:int32)`] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_SER_NONOVERLAPPING_SUB THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `~MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; S2N_SER_NONOVERLAPPING_0; VAL_BOUND_64]];;

let S2N_SER_FIELDS_TAC =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
     type_of(fst(dest_forall(concl th))) = `:int16`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `(iana:num->int16) j` th)
      (ASSUME `MEM ((iana:num->int16) j) s2n_supported_extensions_gcc13_O2`)))
    else NO_TAC);;

let S2N_SER_PROCESS = prove
 (S2N_SER_PROCESS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pre:int16 list`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `recvf:num->int64`; `mfn:num->int64`; `wo:num->num`;
    `wl:num->num`; `b:num->bool`; `cw':num->num`; `err:num->num`;
    `mb:num->bool`; `mw':num->num`; `merr:num->num`; `cc:num`; `pt:num`;
    `es:tls_exts`] S2N_SER_BRIDGE) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:int16` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:int16` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:int16`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "bridge")] THEN
  MP_TAC(BETA_RULE(SPECL [`list_type:int32`; `conn:int64`; `parsed:int64`;
    `F`; `n:num`; `arr:int64`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `recvf:num->int64`;
    `mfn:num->int64`; `wo:num->num`; `wl:num->num`;
    `\j. s2n_elr_data_gcc13_O2 ((iana:num->int16) j) es`; `b:num->bool`;
    `cw':num->num`; `err:num->num`; `mb:num->bool`; `mw':num->num`;
    `merr:num->num`; `cc:num`; `pt:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [(* The contracts, from those of the statement by the bridge *)
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `s2n_elp_conn_gcc13_O2 F iana resp minv wo wl cw' mw' cc pt i =
        s2n_elr_conn_gcc13_O2 pre iana resp minv wo wl cw' mw' cc es i`
       SUBST1_TAC THENL
       [USE_THEN "bridge" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_extension_recv_recv_contract_gcc13_O2"))
          (concl th))) THEN
      ASM_REWRITE_TAC[];
      (* The data of the entries of the types *)
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         can (find_term ((=) `tys:num->int64`)) (concl th)
        then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `j:num` th)
          (ASSUME `j < n`)))
        else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN S2N_SER_FIELDS_TAC THEN
      S2N_SER_PERJ_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [(* The precondition: the facts of the data at s *)
    X_GEN_TAC `s:armstate` THEN REWRITE_TAC[s2n_ser_cdata_gcc13_O2] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term ((=) `arr:int64`)) (concl th))) THEN
      REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
       can (find_term ((=) `tys:num->int64`)) (concl th) &&
       can (find_term ((=) `s:armstate`)) (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `j:num` th)
        (ASSUME `j < n`)))
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN S2N_SER_FIELDS_TAC THEN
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
      MATCH_MP_TAC S2N_SER_BYTELIST_SUB THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) =
        `~MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[S2N_SER_BYTELIST_0]];
    (* The frame *)
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN SUBSUMED_MAYCHANGE_TAC;
    (* The postcondition, by the bridge *)
    REPEAT GEN_TAC THEN BETA_TAC THEN
    USE_THEN "bridge" (MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th)
      ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elp_conn_gcc13_O2")) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_extension_list_parse for decoded extensions, without *)
(* its universal quantifier over the results (as in                          *)
(* s2n_client_hello_parse_raw_proof.ml).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_PARSE_OK =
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


(* ------------------------------------------------------------------------- *)
(* The bytes of the connection after the call for one type outside its       *)
(* region and the bitmaps, the psize field of a marked table, the reads of   *)
(* words of the connection from its bytes, and the fields of the table      *)
(* after the call for the supported_versions extension (its entry marked).   *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_TYPE_CONN_BYTES = prove
 (`!iana resp minv wo wl cw' mw' proc recd c k m.
     (k + m <= wo \/ wo + wl <= k) /\ (k + m <= 83 \/ 89 <= k)
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_elp_type_conn_gcc13_O2 iana resp minv wo wl cw' mw' proc recd
            c) k m =
         s2n_elp_bytes_gcc13_O2 c k m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN DISJ_CASES_TAC) THEN
  REWRITE_TAC[s2n_elp_type_conn_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN S2N_SER_BYTES_PUT_TAC THEN REWRITE_TAC[]);;

let S2N_SER_MARK_PSIZE = prove
 (`!t e e'. s2n_elp_psize_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e') e =
            s2n_elp_psize_gcc13_O2 t e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_mark_gcc13_O2; s2n_elp_psize_gcc13_O2] THEN
  AP_TERM_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `e <= e' \/ e' < e:num`) THEN
  FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_SER_BYTES_PUT)) THEN
         ASM_ARITH_TAC;
         MATCH_MP_TAC(el 1 (CONJUNCTS S2N_SER_BYTES_PUT)) THEN
         ASM_ARITH_TAC]);;

let S2N_SER_READ_WORD_OF = prove
 (`!(conn:int64) c k s.
     read (memory :> bytes(conn,4280)) s = c /\ k + 4 <= 4280
     ==> read (memory :> bytes32(word_add conn (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 c k 4)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SER_READ_WORDS] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_SER_READ_BYTES THEN EXISTS_TAC `4280` THEN
  ASM_REWRITE_TAC[]);;

let S2N_SER_READ_BYTE_OF = prove
 (`!(conn:int64) c k s.
     read (memory :> bytes(conn,4280)) s = c /\ k + 1 <= 4280
     ==> read (memory :> bytes8(word_add conn (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 c k 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SER_READ_WORDS] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_SER_READ_BYTES THEN EXISTS_TAC `4280` THEN
  ASM_REWRITE_TAC[]);;

(* The fields of the table after the call for the type iana0, from those of  *)
(* the table that s2n_extension_list_parse makes                             *)

let S2N_SER_MARKED = prove
 (`!pt iana0 es (bdata:int64) (rc:int32) (l:byte list).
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
                      s2n_elr_data_gcc13_O2 t es = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:int16` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:int16` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_SER_MARK_FIELDS; S2N_SER_MARK_PSIZE; MEM] THEN
  SUBGOAL_THEN
   `s2n_extension_id_gcc13_O2 t = s2n_extension_id_gcc13_O2 iana0 <=>
    t = iana0`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[S2N_SER_IDS]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `t:int16 = iana0` THEN
  ASM_REWRITE_TAC[S2N_SER_BIT0_OR1]);;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_extension_process for the supported_versions extension,   *)
(* for the table that s2n_extension_list_parse makes, by S2N_SER_CALL: its   *)
(* error is s2n_ser_error1_gcc13_O2, and on success the connection has the   *)
(* bytes s2n_ser_conn1_gcc13_O2 and the entry of iana0 is marked processed.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_PERT_TAC t =
  let memt = mk_comb(mk_comb(`MEM:int16->int16 list->bool`,t),
                     `MAP FST (es:tls_exts)`) in
  let datat = mk_comb(mk_comb(`s2n_elr_data_gcc13_O2`,t),`es:tls_exts`) in
  ASM_CASES_TAC memt THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = memt)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `val(word_add (word_add bdata (word(val(rc:int32)))) (word k):int64) =
        val bdata + val rc + k` SUBST1_TAC THENL
       [MATCH_MP_TAC S2N_SER_VAL_PTR THEN
        MAP_EVERY EXISTS_TAC [mk_comb(`LENGTH:byte list->num`,datat);
                              `val(wc:int32)`] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_SER_NONOVERLAPPING_SUB THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = mk_neg memt)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; S2N_SER_NONOVERLAPPING_0; VAL_BOUND_64]];;

let S2N_SER_SV_CALL_STMT =
 `!svx conn parsed iana0 resp0 minv0 recvf0 mfn0 wo0 wl0 b0 cw0' err0 mb0
   mw0' merr0 cc bdata rc wc l es pt pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf0 = word 0)
      ==> s2n_extension_recv_recv_contract_gcc13_O2 recvf0 512 pc
           tga mmf msf tlsb ea el ev conn cc (word_add conn (word wo0))
           wl0 (s2n_elp_bytes_gcc13_O2 cc wo0 wl0)
           (s2n_elr_data_gcc13_O2 iana0 es) b0 cw0' err0) /\
     (~(mfn0 = word 0)
      ==> s2n_extension_is_missing_if_missing_contract_gcc13_O2 mfn0
           256 pc tga mmf msf tlsb ea el ev conn cc
           (word_add conn (word wo0)) wl0
           (s2n_elp_bytes_gcc13_O2 cc wo0 wl0) mb0 mw0' merr0) /\
     MEM iana0 s2n_supported_extensions_gcc13_O2 /\
     ~(svx = word 0) /\ ~(conn = word 0) /\ ~(parsed = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     wo0 + wl0 <= s2n_connection_size /\
     (wo0 + wl0 <= s2n_connection__extension_requests_sent \/
      s2n_connection__extension_requests_sent + 9 <= wo0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 672),672))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (svx,40))
         [word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
          conn,s2n_connection_size; parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size] /\
     ~(bdata = word 0) /\ val bdata + val(wc:int32) < 2 EXP 64 /\
     val(rc:int32) <= val wc /\ LENGTH l = val wc - val rc /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 672),672; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size] /\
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
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if s2n_ser_error1_gcc13_O2 iana0 resp0 minv0 recvf0 mfn0 b0
                     err0 mb0 merr0 cc es = NONE
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes(conn,s2n_connection_size)) s =
                  s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0 wl0 cw0' mw0'
                   cc es /\
                  read (memory :> bytes(parsed,
                                        s2n_parsed_extensions_list_size)) s =
                  s2n_elp_mark_gcc13_O2 pt (s2n_extension_id_gcc13_O2 iana0)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_elp_code_gcc13_O2
                        (s2n_ser_error1_gcc13_O2 iana0 resp0 minv0 recvf0 mfn0
                          b0 err0 mb0 merr0 cc es))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 672),672);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SER_SV_CALL = prove
 (S2N_SER_SV_CALL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
     type_of(fst(dest_forall(concl th))) = `:int16`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `iana0:int16` th)
      (ASSUME `MEM (iana0:int16) s2n_supported_extensions_gcc13_O2`)))
    else NO_TAC) THEN
  SUBGOAL_THEN
   `s2n_elp_call_error_gcc13_O2 iana0 resp0 minv0 recvf0 mfn0 b0 err0 mb0
     merr0 cc pt =
    s2n_ser_error1_gcc13_O2 iana0 resp0 minv0 recvf0 mfn0 b0 err0 mb0 merr0
     cc es /\
    s2n_elp_call_conn_gcc13_O2 iana0 resp0 minv0 wo0 wl0 cw0' mw0' cc pt =
    s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0 wl0 cw0' mw0' cc es`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elp_call_error_gcc13_O2; s2n_elp_call_conn_gcc13_O2;
                s2n_ser_error1_gcc13_O2; s2n_ser_conn1_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_SER_TYOK THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`svx:int64`; `conn:int64`; `parsed:int64`; `iana0:int16`;
    `resp0:byte`; `minv0:int16`; `recvf0:int64`; `mfn0:int64`; `wo0:num`;
    `wl0:num`; `s2n_elr_data_gcc13_O2 iana0 es`; `b0:bool`; `cw0':num`;
    `err0:num`; `mb0:bool`; `mw0':num`; `merr0:num`; `cc:num`; `pt:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] S2N_SER_CALL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
    S2N_SER_PERT_TAC `iana0:int16`;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `MEM (iana0:int16) (MAP FST (es:tls_exts))` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `MEM (iana0:int16) (MAP FST (es:tls_exts))`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `k:num`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        rand(concl th) = `s2n_elr_data_gcc13_O2 (iana0:int16) es` &&
        can (find_term ((=) `SUB_LIST:num#num->byte list->byte list`))
            (concl th)
        then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
      MATCH_MP_TAC S2N_SER_BYTELIST_SUB THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) =
        `~MEM (iana0:int16) (MAP FST (es:tls_exts))`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[S2N_SER_BYTELIST_0]];
    REWRITE_TAC[subsumed];
    REPEAT GEN_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* The stack pointer (offset by the 1488 bytes of the stack), which does not *)
(* wrap around the end of the address space: the table at stackpointer + 784 *)
(* is not NULL; and the bytes at 24 and 36 that s2n_extension_list_parse may *)
(* change for a NULL stuffer.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_SP_FACTS = prove
 (`!sp:int64.
     1488 <= val(word_add sp (word 1488))
     ==> val sp + 1488 < 2 EXP 64 /\
         val(word_add sp (word 784)) = val sp + 784 /\
         ~(word_add sp (word 784) = word 0) /\
         val(word_add sp (word 784)) + 704 <= 2 EXP 64`,
  GEN_TAC THEN MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REPEAT STRIP_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SIMP_TAC[MOD_ADD_CASES; ARITH_RULE `1488 < 18446744073709551616`;
           ARITH_RULE `784 < 18446744073709551616`] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_SER_NULL_STUFFER_FACTS = REWRITE_RULE[WORD_ADD_0] (prove
 (`!X:int64 m.
     nonoverlapping (word 0,40) (X,m)
     ==> nonoverlapping (word_add (word 0) (word 24),4) (X,m) /\
         nonoverlapping (word_add (word 0) (word 36),1) (X,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_SER_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `40` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection after the call for the supported_versions     *)
(* extension outside its region and the bitmaps, the byte of the version,    *)
(* and the condition HI after CMP of a byte with #33.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_C1_BYTES = prove
 (`!iana0 resp0 minv0 wo0 wl0 cw0' mw0' cc es k m.
     (k + m <= wo0 \/ wo0 + wl0 <= k) /\ (k + m <= 83 \/ 89 <= k)
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0 wl0 cw0' mw0' cc es)
          k m =
         s2n_elp_bytes_gcc13_O2 cc k m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[s2n_ser_conn1_gcc13_O2] THEN
  MATCH_MP_TAC S2N_SER_TYPE_CONN_BYTES THEN ASM_REWRITE_TAC[]);;

let S2N_SER_VAL_BYTE = prove
 (`!c k. val(word(s2n_elp_bytes_gcc13_O2 c k 1):byte) =
         s2n_elp_bytes_gcc13_O2 c k 1`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; s2n_elp_bytes_gcc13_O2; MULT_CLAUSES;
              MOD_MOD_REFL]);;

let S2N_SER_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_SER_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SER_ZX8_64_32 = prove
 (`!b:byte. word_zx(word_zx b:int64):int32 = word_zx b`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SER_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SER_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The simulation: the callee theorems, the setup (the stack offset by the   *)
(* 1488 bytes, the contracts, the callee-saved registers), the start up to   *)
(* the call of s2n_extension_list_parse (memset of the table through the     *)
(* PLT), and the arguments of the parse.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_SER_EXEC, th);;

let S2N_SER_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`conn:int64`; `stuffer:int64`; `svx:int64`;
    `iana0:int16`; `resp0:byte`; `minv0:int16`; `recvf0:int64`;
    `mfn0:int64`; `wo0:num`; `wl0:num`; `b0:bool`; `cw0':num`; `err0:num`;
    `mb0:bool`; `mw0':num`; `merr0:num`;
    `n:num`; `arr:int64`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `recvf:num->int64`;
    `mfn:num->int64`; `wo:num->num`; `wl:num->num`; `b:num->bool`;
    `cw':num->num`; `err:num->num`; `mb:num->bool`; `mw':num->num`;
    `merr:num->num`; `cc:num`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `fl:byte`; `l:byte list`; `es:tls_exts`; `r:byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1488 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbound,rest = CONJ_PAIR rest in
    let nlt,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let dec,rest = CONJ_PAIR rest in
    let cts,rest = CONJ_PAIR rest in
    MAP_EVERY ASSUME_TAC [aligned; size; spal; spbound; nlt; contract; mmc;
                          msc; dec] THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    LABEL_TAC "contracts" cts THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SER_SP_FACTS o
    check (fun th -> concl th =
      `1488 <= val(word_add (stackpointer:int64) (word 1488))`));;

let S2N_SER_START_TAC extra =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN extra THEN
  ARM_STEPS_TAC S2N_SER_EXEC (1--12) THEN S2N_PLT_TAC S2N_SER_EXEC 12 THEN
  S2N_CALL_TAC "memset" S2N_SER_EXEC
   [`word_add stackpointer (word 784):int64`; `word 0:int64`;
    `word 704:int64`; `read X30 s`] 17 THEN
  ARM_STEPS_TAC S2N_SER_EXEC (18--20);;

let S2N_SER_PARSE_ARGS =
  [`stuffer:int64`; `word_add stackpointer (word 784):int64`;
   `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`;
   `l:byte list`];;

let S2N_SER_CALL_ARGS =
  [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

(* ------------------------------------------------------------------------- *)
(* The paths that end after the parse: a NULL stuffer (the parse fails, for  *)
(* the bytes that the stuffer would have) and bytes that are not decoded.    *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_NULL_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP S2N_SER_NULL_STUFFER_FACTS th)
    with Failure _ -> ALL_TAC) ths) THEN
  S2N_SER_START_TAC ALL_TAC THEN
  S2N_SER_SIM S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ([`word 0:int64`; `word_add stackpointer (word 784):int64`;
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
       s`] @ S2N_SER_CALL_ARGS) 21 THEN
  S2N_RUN_TAC (S2N_SER_EXEC, []) THEN S2N_FINAL_TAC;;

let S2N_SER_NONE_TAC =
  ASM_REWRITE_TAC[] THEN S2N_SER_START_TAC ALL_TAC THEN
  S2N_SER_SIM S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (S2N_SER_PARSE_ARGS @ S2N_SER_CALL_ARGS) 21 THEN
  S2N_RUN_TAC (S2N_SER_EXEC, []) THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* Decoded extensions: the constant data of the list at s0 for the list      *)
(* that the function chooses (as a value of s2n_ser_list_gcc13_O2), with the *)
(* frame lemmas for the three lists, the handshake fields of cc at s0 and at *)
(* the call of s2n_is_hello_retry_message (from the bytes c1 after the call  *)
(* for the supported_versions extension), and the path up to that call,      *)
(* split on the error of the supported_versions extension.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_VAL_LIST = prove
 (`!hrr c1. val(word(s2n_ser_list_gcc13_O2 hrr c1):int32) =
            s2n_ser_list_gcc13_O2 hrr c1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ser_list_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SER_LIST_ADDR k =
  parse_term("word(pc + data_extension_lists + s2n_extension_type_list_size *"^
             " val(word "^string_of_int k^":int32)):int64");;

let S2N_SER_FRAME_LEMMA_TAC k ltm =
  MP_TAC(REWRITE_RULE[WORD_RULE
   `word_sub (word_add (stackpointer:int64) (word 1488)) (word 1488) =
    stackpointer`]
   (SPECL [`pc:num`; mk_comb(`word:num->int32`,mk_small_numeral k); ltm;
    `arr:int64`; `n:num`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `recvf:num->int64`;
    `mfn:num->int64`; `word_add stackpointer (word 1488):int64`;
    `stuffer:int64`; `conn:int64`; `tlsb:int64`] S2N_SER_CDATA_PRESERVED)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      NONOVERLAPPING_TAC; NONOVERLAPPING_TAC; NONOVERLAPPING_TAC;
      NONOVERLAPPING_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         can (find_term ((=) `tys:num->int64`)) (concl th)
        then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `j:num` th)
          (ASSUME `j < n`)))
        else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC];;

let S2N_SER_HRR_TM =
  `s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32)) (val(mn:int32))
   = HELLO_RETRY_MSG`;;

let S2N_SER_HS_S0_TAC k =
  MP_TAC(SPECL [`conn:int64`; `cc:num`; mk_small_numeral k; `s0:armstate`]
    S2N_SER_READ_WORD_OF) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM);;

let S2N_SER_MENTIONS c t =
  can (find_term (fun u -> is_const u && fst(dest_const u) = c)) t;;

let S2N_SER_S0_TAC =
  SUBGOAL_THEN
   (subst [S2N_SER_HRR_TM,`hrr:bool`]
     `s2n_ser_cdata_gcc13_O2 pc (word(s2n_ser_list_gcc13_O2 hrr c1))
       (word(pc + data_extension_lists + s2n_extension_type_list_size *
             val(word(s2n_ser_list_gcc13_O2 hrr c1):int32)))
       arr n tys iana resp minv recvf mfn s0`) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_ser_cdata_gcc13_O2; S2N_SER_VAL_LIST] THEN
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      if S2N_SER_MENTIONS "s2n_ser_list_gcc13_O2" (concl th) &&
         can (find_term ((=) `s0:armstate`)) (concl th)
      then MP_TAC th else ALL_TAC) ths) THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC; ADD_CLAUSES] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SER_BYTELIST_LENGTH o
    check (fun th -> is_eq(concl th) && rand(concl th) = `l:byte list`)) THEN
  MAP_EVERY S2N_SER_HS_S0_TAC [2060; 2028; 2032];;

let S2N_SER_EXPAND_C1_TAC =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `c1:num` &&
       (match fst(strip_comb(lhand(concl th))) with
          Const(n,_) -> n = "s2n_ser_conn1_gcc13_O2" | _ -> false)
    then SUBST1_TAC(SYM th) else NO_TAC);;

let S2N_SER_C1_TAC k d =
  let tm = subst [mk_small_numeral k,`k:num`; mk_small_numeral d,`d:num`]
   `s2n_elp_bytes_gcc13_O2 c1 k d = s2n_elp_bytes_gcc13_O2 cc k d` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [S2N_SER_EXPAND_C1_TAC THEN MATCH_MP_TAC S2N_SER_C1_BYTES THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_ASSUM(fun th -> if is_disj(concl th) &&
      (let l,r = dest_disj(concl th) in
       try let _,b = dest_binary "<=" l in
           dest_small_numeral b <= k && k + d <= dest_small_numeral b + 8 &&
           b <> `80`
       with Failure _ -> false)
      then MP_TAC th THEN ARITH_TAC else NO_TAC);
    ALL_TAC];;

let S2N_SER_HS_S28_TAC k v =
  let tm = subst [mk_small_numeral k,`k:num`; v,`v:int32`]
   `read (memory :> bytes32 (word_add conn (word k))) s28 = v` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `c1:num`; mk_small_numeral k;
                  `s28:armstate`] S2N_SER_READ_WORD_OF) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC];;

let S2N_SER_SV_ARGS =
  [`svx:int64`; `conn:int64`; `word_add stackpointer (word 784):int64`;
   `iana0:int16`; `resp0:byte`; `minv0:int16`; `recvf0:int64`;
   `mfn0:int64`; `wo0:num`; `wl0:num`; `b0:bool`; `cw0':num`; `err0:num`;
   `mb0:bool`; `mw0':num`; `merr0:num`; `cc:num`; `bdata:int64`;
   `rc:int32`; `wc:int32`; `l:byte list`; `es:tls_exts`; `pt:num`];;

let S2N_SER_ERROR1_TM =
  `s2n_ser_error1_gcc13_O2 iana0 resp0 minv0 recvf0 mfn0 b0 err0 mb0 merr0
    cc es = NONE`;;

(* The path to the call of s2n_is_hello_retry_message, split on the error *)
(* of the supported_versions extension (the error path to the end)        *)

let S2N_SER_PREFIX_TAC =
  S2N_SER_START_TAC S2N_SER_S0_TAC THEN
  S2N_SER_SIM S2N_SER_PARSE_OK
   (S2N_SER_PARSE_ARGS @ [`es:tls_exts`; `r:byte list`] @
    S2N_SER_CALL_ARGS) 21 THEN
  ABBREV_TAC
   `pt = read (memory :> bytes(word_add stackpointer (word 784),704)) s21`
  THEN
  MP_TAC(SPECL [`word_add stackpointer (word 784):int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`; `es:tls_exts`;
    `r:byte list`; `pt:num`; `s21:armstate`] S2N_SER_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC S2N_SER_EXEC (22--23) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_SER_EXEC (24--27) THEN
  S2N_SER_DATA_REGION_TAC THEN
  S2N_SER_SIM S2N_SER_SV_CALL (S2N_SER_SV_ARGS @ S2N_SER_CALL_ARGS) 28 THEN
  ASM_CASES_TAC S2N_SER_ERROR1_TM THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC; S2N_RUN_TAC (S2N_SER_EXEC, []) THEN S2N_FINAL_TAC] THEN
  MAP_EVERY (fun k -> S2N_SER_C1_TAC k 4) [2060; 2028; 2032] THEN
  S2N_SER_HS_S28_TAC 2060 `sm:int32` THEN
  S2N_SER_HS_S28_TAC 2028 `htype:int32` THEN
  S2N_SER_HS_S28_TAC 2032 `mn:int32` THEN
  MP_TAC(SPECL [`conn:int64`; `c1:num`; `162`; `s28:armstate`]
    S2N_SER_READ_BYTE_OF) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ARM_STEPS_TAC S2N_SER_EXEC (29--31) THEN
  S2N_SER_SIM S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 32;;

let S2N_SER_SOME_PRE_TAC =
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  REMOVE_THEN "contracts" (fun th ->
    let th' = MP th
      (ASSUME `s2n_get_extension_list_gcc13_O2 l = SOME(es,r)`) in
    let c0,rest = CONJ_PAIR th' in
    let m0,lc = CONJ_PAIR rest in
    ASSUME_TAC c0 THEN ASSUME_TAC m0 THEN LABEL_TAC "lcontracts" lc) THEN
  ABBREV_TAC `c1 = s2n_ser_conn1_gcc13_O2 iana0 resp0 minv0 wo0 wl0 cw0' mw0'
                     cc es` THEN
  MAP_EVERY (fun k -> S2N_SER_FRAME_LEMMA_TAC k (S2N_SER_LIST_ADDR k))
    [1; 2; 3];;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_extension_list_process for the list k (the constant data  *)
(* at s0 for that list, then at the call; the fields of the table with the   *)
(* entry of iana0 marked; the contracts of the list), and the end by the     *)
(* result.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SER_TYS480_TM =
 `!j. j < n
      ==> ~((tys:num->int64) j = word 0) /\
          ALL (nonoverlapping (tys j,40))
           [word_sub (word_add (stackpointer:int64) (word 736)) (word 736),
            736;
            tlsb:int64,libs2n_tls_size; conn:int64,s2n_connection_size;
            word_add stackpointer (word 784),
            s2n_parsed_extensions_list_size] /\
          (wo:num->num) j + (wl:num->num) j <= s2n_connection_size /\
          (wo j + wl j <= s2n_connection__extension_requests_sent \/
           s2n_connection__extension_requests_sent + 9 <= wo j)`;;

let S2N_SER_TYS480_TAC =
  SUBGOAL_THEN S2N_SER_TYS480_TM ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
       can (find_term ((=) `tys:num->int64`)) (concl th) &&
       can (find_term ((=) `stuffer:int64`)) (concl th)
      then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < n`))
      else NO_TAC) THEN
    REWRITE_TAC[ALL; WORD_RULE
     `word_sub (word_add (sp:int64) (word 736)) (word 736) = sp`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `ty = (tys:num->int64) j` THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC];;

let S2N_SER_LIST_CALL_TAC k sn =
  let s = mk_var("s"^string_of_int(sn-1),`:armstate`) in
  let wk = mk_comb(`word:num->int32`,mk_small_numeral k) in
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    S2N_SER_MENTIONS "s2n_ser_cdata_gcc13_O2" (concl th) &&
    not(is_forall(concl th)) &&
    S2N_SER_MENTIONS "s2n_ser_list_gcc13_O2" (concl th))) THEN
  ASM_REWRITE_TAC[s2n_ser_list_gcc13_O2] THEN DISCH_TAC THEN
  S2N_SER_CDATA_NOW_TAC THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`read W0`,s),wk)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_SER_TYS480_TAC THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
     type_of(fst(dest_forall(concl th))) = `:int16` &&
     can (find_term ((=) `pt:num`)) (concl th)
    then ASSUME_TAC(MATCH_MP
      (REWRITE_RULE
        [ASSUME `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`]
        (SPECL [`pt:num`; `iana0:int16`; `es:tls_exts`; `bdata:int64`;
                `rc:int32`; `l:byte list`] S2N_SER_MARKED))
      (CONJ (ASSUME `MEM (iana0:int16) s2n_supported_extensions_gcc13_O2`)
            th))
    else NO_TAC) THEN
  REMOVE_THEN "lcontracts" (fun th ->
    ASSUME_TAC(MP th (ASSUME S2N_SER_ERROR1_TM))) THEN
  S2N_SER_SIM S2N_SER_PROCESS
   ([wk; `conn:int64`; `word_add stackpointer (word 784):int64`;
     `[iana0]:int16 list`; `n:num`; `arr:int64`; `tys:num->int64`;
     `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
     `recvf:num->int64`; `mfn:num->int64`; `wo:num->num`; `wl:num->num`;
     `b:num->bool`; `cw':num->num`; `err:num->num`; `mb:num->bool`;
     `mw':num->num`; `merr:num->num`; `c1:num`; `bdata:int64`;
     `rc:int32`; `wc:int32`; `l:byte list`; `es:tls_exts`;
     `s2n_elp_mark_gcc13_O2 pt (s2n_extension_id_gcc13_O2 iana0)`] @
    S2N_SER_CALL_ARGS) sn;;

let S2N_SER_LIST_END_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_RUN_TAC (S2N_SER_EXEC, []) THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_EXTENSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_EXTENSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SER_SETUP_TAC THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SER_NULL_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(stuffer:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(bdata:int64) + val(wc:int32) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_get_extension_list_gcc13_O2")) (concl th)))
  THENL [S2N_SER_NONE_TAC; ALL_TAC] THEN
  S2N_SER_SOME_PRE_TAC THEN S2N_SER_PREFIX_TAC THEN
  ASM_CASES_TAC S2N_SER_HRR_TM THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `read X0 s32`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [ARM_STEPS_TAC S2N_SER_EXEC (33--37) THEN
    S2N_SER_LIST_CALL_TAC 1 38 THEN S2N_SER_LIST_END_TAC;
    ARM_STEPS_TAC S2N_SER_EXEC (33--38) THEN
    ASM_CASES_TAC `33 < s2n_elp_bytes_gcc13_O2 c1 162 1` THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SER_ZX8_64_32; S2N_SER_HI33;
               S2N_SER_ZX8; S2N_SER_VAL_BYTE] THEN
    ARM_STEPS_TAC S2N_SER_EXEC (39--40) THENL
     [S2N_SER_LIST_CALL_TAC 3 41; S2N_SER_LIST_CALL_TAC 2 41] THEN
    S2N_SER_LIST_END_TAC]);;
