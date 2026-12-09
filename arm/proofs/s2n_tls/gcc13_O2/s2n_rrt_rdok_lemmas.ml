(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the lemmas of the outcome in *)
(* which the record is complete and the call succeeds (S2N_RRT_RDOK of       *)
(* s2n_rrt_outcomes_spec.ml) that have no code or invariant in them or only  *)
(* a part of the invariant at one state:                                     *)
(*  - the bytes of the record read (S2N_RRT_OK_REC), the pending bytes are   *)
(*    shorter than the record (S2N_RRT_REST_LT), the length of a window of   *)
(*    a list;                                                                *)
(*  - the fields of the ghost state after the record (S2N_RRT_G1_FIELDS),    *)
(*    the number of Finished messages of a trace (S2N_RRT_NFIN_LE2, _G), the *)
(*    ServerHello once the first Finished message is in the trace            *)
(*    (S2N_RRT_SENT_SH_OF_NFIN, from the extract secret type);               *)
(*  - the regions that the call keeps (S2N_RRT_SUB_KEPT, S2N_RRT_LIVE_KEPT:  *)
(*    a region of a block of the heap that the call keeps), a keyed HMAC     *)
(*    state whose bytes and digest relations are kept (S2N_RRT_HMAC_KEPT);   *)
(*  - the record in the stuffer in (S2N_RRT_INRECO) and the counter of the   *)
(*    bytes read (S2N_RRT_WB_ADD);                                           *)
(*  - the bytes of a kept region as a list (S2N_RRT_BYTELIST_KEPT), the      *)
(*    protected records of a list with one more (S2N_RRT_FILTER_APPEND,      *)
(*    S2N_RRT_NPROT_APPEND), and the parts s2n_int_blobs and s2n_int_bufs    *)
(*    for a heap with more live blocks (S2N_RRT_BLOBS_MONO, _BUFS_MONO).     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ok_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_blind_lemmas.ml";;
needs "common/tls13_server_nfin.ml";;

let S2N_RRT_LEN_SUBLIST = prove
 (`!(l:byte list) n. 5 + n <= LENGTH l ==> LENGTH (SUB_LIST (5,n) l) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
  SUBGOAL_THEN `n <= LENGTH (l:byte list) - 5` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MIN a b = a`]);;

(* the bytes of the record read, as a prefix of the stream *)

let S2N_RRT_OK_REC = prove
 (`!(rest:byte list) (inp:byte list) m n.
     m <= LENGTH inp /\ LENGTH rest + m = 5 + n /\
     n = tls_num [EL 3 (APPEND rest inp); EL 4 (APPEND rest inp)]
     ==> LENGTH (APPEND rest (SUB_LIST (0,m) inp)) = 5 + n /\
         tls_num [EL 3 (APPEND rest (SUB_LIST (0,m) inp));
                  EL 4 (APPEND rest (SUB_LIST (0,m) inp))] = n /\
         tls_rec_atmost_one (APPEND rest (SUB_LIST (0,m) inp)) /\
         APPEND rest (SUB_LIST (0,m) inp) =
         tls_record (EL 0 (APPEND rest (SUB_LIST (0,m) inp)),
                     word(tls_num [EL 1 (APPEND rest (SUB_LIST (0,m) inp));
                                   EL 2 (APPEND rest (SUB_LIST (0,m) inp))])
                       :int16,
                     SUB_LIST (5,n) (APPEND rest (SUB_LIST (0,m) inp)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (APPEND (rest:byte list) (SUB_LIST (0,m) inp)) = 5 + n`
    ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN
    MP_TAC(SPECL [`inp:byte list`; `m:num`] S2N_RRS_LENGTH_PREFIX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `EL 3 (APPEND (rest:byte list) (SUB_LIST (0,m) inp)) =
    EL 3 (APPEND rest inp) /\
    EL 4 (APPEND rest (SUB_LIST (0,m) inp)) = EL 4 (APPEND rest inp)`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_RRS_EL_PREFIX THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tls_num [EL 3 (APPEND (rest:byte list) (SUB_LIST (0,m) inp));
             EL 4 (APPEND rest (SUB_LIST (0,m) inp))] = n`
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th ->
        try lhs(concl th) = `n:num` with Failure _ -> false)) THEN
    REFL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RRT_ATMOST_COMPLETE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RRT_REC_OF_BYTES THEN ASM_REWRITE_TAC[]]);;

(* the pending bytes are not yet a record: their length is less than that of *)
(* the record that the stream starts with                                    *)

let S2N_RRT_REST_LT = prove
 (`!(rest:byte list) (inp:byte list) n.
     tls_rec_incomplete rest /\
     n = tls_num [EL 3 (APPEND rest inp); EL 4 (APPEND rest inp)]
     ==> LENGTH rest < 5 + n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_rec_incomplete] THEN STRIP_TAC THENL
   [ASM_ARITH_TAC;
    ASM_CASES_TAC `LENGTH (rest:byte list) < 5` THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `EL 3 (APPEND (rest:byte list) inp) = EL 3 rest /\
      EL 4 (APPEND rest inp) = EL 4 rest` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC TLS_EL_APPEND_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if (try lhs(concl th) = `n:num` with Failure _ -> false)
      then SUBST_ALL_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[]]);;

(* ======================================================================= *)
(* The ghost state after the record, the count of Finished messages, the   *)
(* ServerHello once the server's Finished is in the trace.                 *)
(* ======================================================================= *)

let S2N_RRT_G1_FIELDS = prove
 (`!(g:tls_ghost) ty d p k.
     tls_g_ss (s2n_rio_g1 g ty d p k) = tls_g_ss g /\
     tls_g_tr (s2n_rio_g1 g ty d p k) = tls_g_tr g /\
     tls_g_fl (s2n_rio_g1 g ty d p k) = [] /\
     tls_g_ri (s2n_rio_g1 g ty d p k) =
       APPEND (tls_g_ri g) [TlsRec ty d p] /\
     tls_g_ro (s2n_rio_g1 g ty d p k) = tls_g_ro g /\
     tls_g_R (s2n_rio_g1 g ty d p k) =
       APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_rest (s2n_rio_g1 g ty d p k) = [] /\
     tls_g_S (s2n_rio_g1 g ty d p k) = tls_g_S g /\
     tls_g_inp (s2n_rio_g1 g ty d p k) =
       SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)`,
  REWRITE_TAC[s2n_rio_g1; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_RRT_NFIN_LE2 = prove
 (`!P cfg ss tr st. tls_srv_trace P cfg ss tr st
                    ==> tls_nfin (tls_ev_msgs tr) <= 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP TLS_SRV_TRACE_NFIN) THEN
  SPEC_TAC(`st:tls_server_state`,`st:tls_server_state`) THEN
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[tls_st_nfin] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RRT_SENT_SH_OF_NFIN = prove
 (`!P (conn:int64) ss ms (s:armstate).
     s2n_int_secrets P conn ss ms s /\ tls_nfin ms = 1
     ==> tls_sent_sh ms`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_secrets; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_CASES_TAC `tls_sent_sh ms` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `val (read (memory :> bytes32 (word_add (conn:int64)
      (word s2n_connection__secrets__extract_secret_type))) (s:armstate)) = 0`
   ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `val (read (memory :> bytes32 (word_add (conn:int64)
      (word s2n_connection__secrets__extract_secret_type))) (s:armstate)) = 3`
   ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* the trace of the ghost state has at most two Finished messages, and, *)
(* when the server reads, not two                                       *)

let S2N_RRT_NFIN_G = prove
 (`!P cfg (g:tls_ghost).
     tls_inv_abs P cfg g /\ tls_g_fl g = []
     ==> tls_nfin (tls_ev_msgs (tls_g_tr g)) <= 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_inv_abs; tls_inv_st] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`;
                `APPEND (tls_g_tr g) (tls_g_fl g)`; `tls_g_ri g`;
                `tls_g_ro g`; `tls_g_R g`; `tls_g_rest g`; `tls_g_S g`;
                `[]:byte list`; `st:tls_server_state`;
                `~(tls_g_fl (g:tls_ghost) = [])`] S2N_RRS_VIEW_TRACE) THEN
  ASM_REWRITE_TAC[APPEND_NIL] THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_RRT_NFIN_LE2 THEN
  MAP_EVERY EXISTS_TAC [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`;
                        `st:tls_server_state`] THEN
  ASM_REWRITE_TAC[]);;

(* ======================================================================= *)
(* Regions that the call keeps: from the bytes, from a block that it keeps.*)
(* ======================================================================= *)

let S2N_RRT_REGION_OF_BYTES = prove
 (`!(x:int64) n (s:armstate) (s':armstate).
     (!i. i < n ==> read (memory :> bytes8 (word_add x (word i))) s' =
                    read (memory :> bytes8 (word_add x (word i))) s)
     ==> read (memory :> bytes(x,n)) s' = read (memory :> bytes(x,n)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  DISCH_THEN ACCEPT_TAC);;

(* the bytes of a region inside a block that is kept *)

let S2N_RRT_SUB_KEPT = prove
 (`!(x:int64) n (q:int64) sz (s:armstate) (s':armstate).
     contained (x,n) (q,sz) /\
     read (memory :> bytes(q,sz)) s' = read (memory :> bytes(q,sz)) s
     ==> read (memory :> bytes(x,n)) s' = read (memory :> bytes(x,n)) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_RRT_REGION_OF_BYTES THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_RRS_SUB_BYTES THEN
  EXISTS_TAC `q:int64` THEN EXISTS_TAC `sz:num` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN EXISTS_TAC `x:int64` THEN
  EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_BYTE THEN
  ASM_REWRITE_TAC[]);;

(* a live block that the call keeps (the live blocks of the carved heap    *)
(* other than the block of buffer_in keep their contents)                   *)

let S2N_RRT_LIVE_KEPT = prove
 (`!(L:(int64#num)list) (b:int64#num) (q:int64) sz (s:armstate)
    (s':armstate).
     ALL (\blk. read (memory :> bytes blk) s' = read (memory :> bytes blk) s)
         (FILTER (\x. ~(x = b)) L) /\
     MEM (q,sz) L /\ ~((q,sz) = b)
     ==> read (memory :> bytes(q,sz)) s' = read (memory :> bytes(q,sz)) s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> can (find_term (fun t -> is_const t &&
                            fst(dest_const t) = "ALL")) (concl th))) THEN
  DISCH_THEN(MP_TAC o SPEC `q:int64,sz:num`) THEN
  REWRITE_TAC[MEM_FILTER] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ACCEPT_TAC(CONV_RULE BETA_CONV th)));;

let S2N_RRT_WORD_NEST = prove
 (`!(c:int64) a b. word_add (word_add c (word a)) (word b) =
                   word_add c (word (a + b))`,
  REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;

(* ======================================================================= *)
(* A keyed HMAC state that the call keeps (the region of the state and the *)
(* relation of the digest contexts are the same).                          *)
(* ======================================================================= *)

let S2N_RRT_RD8 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read]);;
let S2N_RRT_RD16 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;
let S2N_RRT_RD32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)`,
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read]);;
let S2N_RRT_RD64 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)`,
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read]);;

(* a field of a region that is kept: contained, by the offset *)

let S2N_RRT_FIELD_KEPT = prove
 (`!(st:int64) sz c n (s:armstate) (s':armstate).
     c + n <= sz /\ sz < 2 EXP 64 /\
     read (memory :> bytes(st,sz)) s' = read (memory :> bytes(st,sz)) s
     ==> read (memory :> bytes(word_add st (word c),n)) s' =
         read (memory :> bytes(word_add st (word c),n)) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_RRT_SUB_KEPT THEN
  MAP_EVERY EXISTS_TAC [`st:int64`; `sz:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_REWRITE_TAC[]);;

(* the equation read at s' = read at s of a field read with the offset c   *)
(* of a region (st,sz) that is kept: the tactic that rewrites every such   *)
(* read in the goal                                                        *)

let rrt_kept_eq (rd:thm) (st:term) (sz:int) (c:int) (nb:int)
                (eqth:thm) : thm =
  let a = if c = 0 then st
          else mk_comb(mk_comb(`word_add:int64->int64->int64`,st),
                       mk_comb(`word:num->int64`,mk_small_numeral c)) in
  let fk = MP (SPECL [st; mk_small_numeral sz; mk_small_numeral c;
                      mk_small_numeral nb; `s:armstate`; `s':armstate`]
                 S2N_RRT_FIELD_KEPT)
              (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<=):num->num->bool`
                          (mk_binop `(+):num->num->num` (mk_small_numeral c)
                                    (mk_small_numeral nb))
                          (mk_small_numeral sz))))
                (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                         (mk_binop `(<):num->num->bool`
                            (mk_small_numeral sz) `2 EXP 64`))) eqth)) in
  let fk' = if c = 0 then REWRITE_RULE[WORD_ADD_0] fk else fk in
  let r1 = SPECL [a; `s':armstate`] rd and r0 = SPECL [a; `s:armstate`] rd in
  let f = rator (rhs (concl r1)) in
  TRANS r1 (TRANS (AP_TERM f fk') (SYM r0));;

(* all the reads at s' in a term that are fields of the region (st,sz) *)

let rrt_kept_eqs (st:term) (sz:int) (eqth:thm) (tm:term) : thm list =
  let pats = [8,"bytes8",S2N_RRT_RD8; 16,"bytes16",S2N_RRT_RD16;
              32,"bytes32",S2N_RRT_RD32; 64,"bytes64",S2N_RRT_RD64] in
  let rds = find_terms (fun t ->
    match t with
      Comb(Comb(Const("read",_),X),Var("s'",_)) ->
        (try let bk = rator (rand X) in
             is_const bk && mem (fst(dest_const bk))
               ["bytes8";"bytes16";"bytes32";"bytes64"]
         with Failure _ -> false)
    | _ -> false) tm in
  setify (mapfilter (fun t ->
    let comp = rand(rator t) in               (* memory :> bytesK a *)
    let bk_a = rand comp in
    let bk = rator bk_a and a = rand bk_a in
    let nm = fst(dest_const bk) in
    let (bits,_,rdth) = find (fun (_,n,_) -> n = nm) pats in
    let off =
      if a = st then 0
      else let (f,args) = strip_comb a in
           if is_const f && fst(dest_const f) = "word_add" &&
              hd args = st && is_comb (el 1 args)
           then Num.int_of_num(dest_numeral(rand(el 1 args)))
           else failwith "no" in
    rrt_kept_eq rdth st sz off (bits/8) eqth) rds);;

let rrt_hk_stmt =
 `!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m m' (st:int64) ictx ikctx octx okctx alg
    (key:byte list) (s:armstate) (s':armstate).
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s /\
     mdr m' = mdr m /\
     s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key s
     ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m' st ictx ikctx octx okctx alg
           key s'`;;

let rrt_hk_tac =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
    REWRITE_RULE[s2n_hmac_keyed_gcc13_O2;
     s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2; LET_DEF; LET_END_DEF;
     S2N_RRT_WORD_NEST])
  THEN REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
                   s2n_hash_state_gcc13_O2; LET_DEF; LET_END_DEF;
                   S2N_RRT_WORD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  (fun (asl,w) ->
    let eqth = snd(find (fun (_,th) ->
      concl th = `read (memory :> bytes(st:int64,432)) (s':armstate) =
                  read (memory :> bytes(st,432)) (s:armstate)`) asl) in
    let eqs = rrt_kept_eqs `st:int64` 432 eqth w in
    (REWRITE_TAC eqs THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]) (asl,w));;

let S2N_RRT_HMAC_KEPT = prove(rrt_hk_stmt,rrt_hk_tac);;

(* ======================================================================= *)
(* The parts of the invariant inside the call that read the fields of the  *)
(* stuffers, at the state after a call that succeeds with a record: the    *)
(* record in `in`, the empty input buffer, the counter of the bytes.       *)
(* ======================================================================= *)

let rrt_inreco_stmt =
 `!(conn:int64) (s':armstate) (ri:tls_rec list) ty (d:byte list) p
    (bd:int64) off.
     read (memory :> bytes32 (word_add conn (word 1660))) s' = word 5 /\
     read (memory :> bytes64 (word_add conn (word 1712))) s' =
       word_add bd (word off) /\
     read (memory :> bytes32 (word_add conn (word 1736))) s' = word 0 /\
     read (memory :> bytes32 (word_add conn (word 1740))) s' =
       word (LENGTH d) /\
     LENGTH d < 2 EXP 32 /\
     read (memory :> bytelist (word_add bd (word off),LENGTH d)) s' = d /\
     ~bit 0 (read (memory :> bytes8 (word_add conn (word 1748))) s')
     ==> s2n_drv_in_rec conn (APPEND ri [TlsRec ty d p]) d s'`;;
let rrt_inreco_tac = (
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_drv_in_rec; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_CONS_NIL; APPEND_EQ_NIL; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `LENGTH (d:byte list) MOD 2 EXP 32 = LENGTH d` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0; LAST_APPEND; NOT_CONS_NIL; LAST; s2n_rec_len] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[SUB_0; LE_0] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[]);;
let S2N_RRT_INRECO = prove(rrt_inreco_stmt,rrt_inreco_tac);;


(* the counter of the bytes read: wire_bytes_in + m *)

let S2N_RRT_WB_ADD = prove
 (`!(wb:int64) n m. val wb = n MOD 2 EXP 64
     ==> val (word_add wb (word m):int64) = (n + m) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `2 EXP 64`] MOD_ADD_MOD) THEN
  REWRITE_TAC[]);;

(* the handshake bytes of the ghost state are incomplete, and the wire of  *)
(* the records read with one record more (the bytes of the record are the *)
(* pending bytes and the bytes read)                                       *)

let S2N_RRT_HB_G = prove
 (`!P cfg (g:tls_ghost).
     tls_inv_abs P cfg g /\ tls_g_fl g = []
     ==> tls_hs_incomplete (tls_g_hb g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_inv_abs; tls_inv_st] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_RRT_HB_INCOMPLETE THEN
  MAP_EVERY EXISTS_TAC [`P:tls_prims`; `cfg:tls_cfg`;
                        `st:tls_server_state`] THEN
  UNDISCH_TAC `tls_srv_view P cfg (tls_g_ss g)
    (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ri g) (tls_g_ro g)
    (tls_g_R g) (tls_g_rest g) (tls_g_S g) [] st
    (~(tls_g_fl g = []))` THEN
  ASM_REWRITE_TAC[APPEND_NIL]);;

let S2N_RRT_WIRE_OK = prove
 (`!P cfg (g:tls_ghost) ty d p m.
     tls_inv_abs P cfg g /\ tls_g_fl g = [] /\
     s2n_rrt_rec_ok P (tls_ms_suite (tls_ev_msgs (tls_g_tr g)))
       (tls_g_ss g) (tls_sh_prefix (tls_ev_msgs (tls_g_tr g)))
       (LENGTH (FILTER tls_rec_prot (tls_g_ri g))) ty d p
       (APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))) /\
     (p ==> tls_sent_sh (tls_ev_msgs (tls_g_tr g))) /\
     (ty = word 21 ==> tls_sent_sh (tls_ev_msgs (tls_g_tr g)))
     ==> s2n_rio_wire P (s2n_rio_g1 g ty d p m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_inv_abs; tls_inv_st] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `tls_srv_view P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g) (tls_g_ro g)
      (tls_g_R g) (tls_g_rest g) (tls_g_S g) [] st F` MP_TAC THENL
   [UNDISCH_TAC `tls_srv_view P cfg (tls_g_ss g)
      (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ri g) (tls_g_ro g)
      (tls_g_R g) (tls_g_rest g) (tls_g_S g) [] st
      (~(tls_g_fl g = []))` THEN
    ASM_REWRITE_TAC[APPEND_NIL]; ALL_TAC] THEN
  REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[s2n_rio_wire; S2N_RRT_G1_FIELDS] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `tls_ms_suite (tls_ev_msgs (tls_g_tr g))`;
                  `tls_g_ss g`; `tls_sh_prefix (tls_ev_msgs (tls_g_tr g))`;
                  `tls_g_ri g`; `R0:byte list`; `0`; `ty:byte`; `d:byte list`;
                  `p:bool`; `APPEND (tls_g_rest g) (SUB_LIST (0,m)
                     (tls_g_inp g))`] S2N_RRT_WIRE_APPEND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    ASM_REWRITE_TAC[APPEND_ASSOC];
    MATCH_MP_TAC S2N_RRT_EPOCHS_APPEND THEN ASM_REWRITE_TAC[]]);;

(* the bytes of a region that is kept, as a list *)

let S2N_RRT_BYTELIST_KEPT = prove
 (`!(a:int64) n (s:armstate) (s':armstate).
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`;
                `read (memory :> bytelist(a:int64,n)) (s:armstate)`; `n:num`;
                `s:armstate`] READ_BYTELIST_EQ_BYTES) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[]);;

(* the number of the protected records of the records with one more *)

let S2N_RRT_FILTER_APPEND = prove
 (`!(ri:tls_rec list) ty d p.
     LENGTH (FILTER tls_rec_prot (APPEND ri [TlsRec ty d p])) =
     LENGTH (FILTER tls_rec_prot ri) + (if p then 1 else 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FILTER_APPEND; LENGTH_APPEND] THEN
  REWRITE_TAC[FILTER; tls_rec_prot] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let S2N_RRT_NPROT_APPEND = prove
 (`!(ri:tls_rec list) ty d p.
     s2n_rio_nprot (APPEND ri [TlsRec ty d p]) =
     s2n_rio_nprot ri + (if p then 1 else 0)`,
  REWRITE_TAC[GSYM S2N_RRT_NPROT_FILTER; S2N_RRT_FILTER_APPEND]);;

(* the parts of the invariant that say that the blobs of the stuffers are   *)
(* live blocks hold for a heap with more live blocks                        *)

let S2N_RRT_BLOBS_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h1)) /\ s2n_int_blobs conn live h s
     ==> s2n_int_blobs conn live h1 s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_blobs; ALL; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]]);;

let S2N_RRT_BUFS_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h1)) /\ s2n_int_bufs conn live h s
     ==> s2n_int_bufs conn live h1 s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]]);;
