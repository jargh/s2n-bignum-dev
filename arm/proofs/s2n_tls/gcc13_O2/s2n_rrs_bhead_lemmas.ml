(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE HEAD INVARIANT AT THE STATE AFTER A SHORT READ: the lemmas.           *)
(*                                                                           *)
(* After the call of s2n_read_full_record that returns before the header of  *)
(* the record is complete (fewer than five bytes: the callback blocked, the  *)
(* connection was closed or the callback failed) the connection differs from *)
(* that before the call in a few fields: the header_in stuffer (its bytes    *)
(* and its cursors), the cursors of buffer_in and, when the connection had   *)
(* no buffer_in block, its blob (data, size, allocated size, growable flag), *)
(* the counter wire_bytes_in and the flag read_closed. The parts of the head *)
(* invariant that read these fields (the shape, the blobs and the cursors of *)
(* the stuffers, the relation of in and buffer_in, the pending input) are    *)
(* proved here at the state after the call from their instances at the state *)
(* before and the new values of the fields.                                  *)
(*                                                                           *)
(* The tools are generic in the partition of the connection into the pieces  *)
(* that the call writes and the pieces that it keeps (the 20 pieces of       *)
(* s2n_rrs_blind_lemmas.ml with flags): a generator of the lemma that a byte *)
(* of the connection outside the written pieces is kept (rrs_bh_conn_part,   *)
(* rrs_bh_connk_of), the lemma for the bytes of a field                      *)
(* (S2N_RRS_FIELD_OF_CONNK) and the equations of the reads of the kept       *)
(* fields (rrs_bh_field_eq): an outcome with another partition (the record   *)
(* complete, the error blinding applied) uses the same tools.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_helpers.ml";;

(* ------------------------------------------------------------------------- *)
(* Regions of the connection at offsets.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_NOV_OFF = prove
 (`!(c:int64) off len wo wl.
     (off + len <= wo \/ wo + wl <= off) /\ wo + wl <= 4280 /\
     off + len <= 4280
     ==> nonoverlapping (word_add c (word off),len)
                        (word_add c (word wo),wl)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
  SUBGOAL_THEN
   `word_sub (word_add c (word off)) (word_add c (word wo)):int64 =
    word_sub (word off) (word wo)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `off MOD 2 EXP 64 = off /\ wo MOD 2 EXP 64 = wo`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_RRS_CONT_OFF_GEN = prove
 (`!(c:int64) off len poff plen.
     poff <= off /\ off + len <= poff + plen
     ==> contained (word_add c (word off),len)
                   (word_add c (word poff),plen)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `off - poff + i` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `off + i = poff + (off - poff + i)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[]);;

(* the bytes of a region of the connection that is apart from the written    *)
(* pieces are those of the state before                                      *)

let S2N_RRS_FIELD_OF_CONNK = prove
 (`!(c:int64) (s:armstate) (s':armstate) (W:(int64#num)list) off len.
     (!a:int64. contained (a,1) (c,4280) /\ ALL (nonoverlapping (a,1)) W
                ==> read (memory :> bytes8 a) s' =
                    read (memory :> bytes8 a) s) /\
     off + len <= 4280 /\
     ALL (\w. nonoverlapping (word_add c (word off),len:num) w) W
     ==> read (memory :> bytes(word_add c (word off),len)) s' =
         read (memory :> bytes(word_add c (word off),len)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `word_add (word_add c (word off)) (word i):int64 =
      word_add c (word (off + i))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
    MP_TAC(SPECL [`c:int64`; `off + i`; `1`; `0`; `4280`]
                 S2N_RRS_CONT_OFF_GEN) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    UNDISCH_TAC
     `ALL (\w. nonoverlapping (word_add (c:int64) (word off),len:num) w)
          W` THEN
    MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`w1:int64`; `w2:num`] THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_add (c:int64) (word off),len:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_BYTE THEN ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The partition of the connection into the pieces that are kept and those   *)
(* that are written: the terms, the generator of the lemma that a byte       *)
(* outside the written pieces is in a kept piece, and of the lemma that it   *)
(* is kept (from the equations on the kept pieces).                          *)
(* ------------------------------------------------------------------------- *)

let rrs_bh_pieces_flags (kept:int list) : (int*int*bool) list =
  map (fun (off,l,_) -> (off,l,mem off kept)) rrs_conn_pieces;;

let rrs_bh_kept_tm (flags:(int*int*bool) list) (c:term) : term =
  mk_list(map (fun (off,l,_) -> rrs_conn_piece_tm c off l)
              (filter (fun (_,_,k) -> k) flags), `:int64#num`);;

let rrs_bh_written_tm (flags:(int*int*bool) list) (c:term) : term =
  mk_list(map (fun (off,l,_) -> rrs_conn_piece_tm c off l)
              (filter (fun (_,_,k) -> not k) flags), `:int64#num`);;

let rrs_bh_all_c = `ALL:(int64#num->bool)->(int64#num)list->bool`;;
let rrs_bh_ex_c = `EX:(int64#num->bool)->(int64#num)list->bool`;;

let rrs_bh_conn_part (flags:(int*int*bool) list) : thm =
  let wr = rrs_bh_written_tm flags `c:int64`
  and kp = rrs_bh_kept_tm flags `c:int64` in
  let th = prove
   (mk_forall(`c:int64`,mk_forall(`a:int64`,
     mk_imp(mk_conj(`contained (a:int64,1) (c:int64,4280)`,
        mk_comb(mk_comb(rrs_bh_all_c,`nonoverlapping (a:int64,1)`),wr)),
       mk_comb(mk_comb(rrs_bh_ex_c,`contained (a:int64,1)`),kp)))),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `contained (a:int64,1) (c:int64,4280)`)) THEN
    REWRITE_TAC[CONTAINED] THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> is_eq(concl th)) o REWRITE_RULE[WORD_ADD_0]) THEN
    MP_TAC(SPECL [`c:int64`; `j:num`] S2N_RRS_EX_PIECE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[EX] THEN
    FIRST_X_ASSUM(MP_TAC o
      check (fun th -> rrs_bl_has_const "ALL" (concl th))) THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
    FIRST [ASM_MESON_TAC[S2N_RRS_CONT_NOT_NOV];
           REWRITE_TAC[EX] THEN
           REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC;
                          DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                          DISJ2_TAC])]) in
  REWRITE_RULE[WORD_ADD_0] th;;

let rrs_bh_connk_of (flags:(int*int*bool) list) : thm =
  let cp = rrs_bh_conn_part flags in
  let wr = rrs_bh_written_tm flags `c:int64`
  and kp = rrs_bh_kept_tm flags `c:int64` in
  let kp' = rand(concl(REWRITE_CONV[WORD_ADD_0] kp)) in
  prove
   (mk_forall(`c:int64`,mk_forall(`s:armstate`,mk_forall(`s':armstate`,
     mk_imp(mk_comb(mk_comb(rrs_bh_all_c,
       `\r:int64#num. read (memory :> bytes r) (s':armstate) =
                      read (memory :> bytes r) (s:armstate)`),kp'),
       mk_forall(`a:int64`,
         mk_imp(mk_conj(`contained (a:int64,1) (c:int64,4280)`,
                  mk_comb(mk_comb(rrs_bh_all_c,
                                  `nonoverlapping (a:int64,1)`),wr)),
           `read (memory :> bytes8 a) (s':armstate) =
            read (memory :> bytes8 a) (s:armstate)`)))))),
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `a:int64` THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`c:int64`; `a:int64`] cp) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
    ASM_MESON_TAC[S2N_RRS_SUB_BYTES]);;

(* ------------------------------------------------------------------------- *)
(* The equations of the reads of the kept fields (the states are s and s',   *)
(* the connection conn): from the premise that the bytes of the connection   *)
(* outside the written pieces are kept.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_B16 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RRS_B32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)`,
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read]);;

let rrs_bh_premise (flags:(int*int*bool) list) : term =
  mk_forall(`a:int64`,
    mk_imp(mk_conj(`contained (a:int64,1) (conn:int64,4280)`,
             mk_comb(mk_comb(rrs_bh_all_c,`nonoverlapping (a:int64,1)`),
                     rrs_bh_written_tm flags `conn:int64`)),
      `read (memory :> bytes8 a) (s':armstate) =
       read (memory :> bytes8 a) (s:armstate)`));;

let rrs_bh_typed_read (bits:int) (off:int) (st:string) : term =
  parse_term (Printf.sprintf
    "read (memory :> bytes%d (word_add (conn:int64) (word %d))) (%s:armstate)"
    bits off st);;

(* the bytes of the field (off,len) of conn: the equation s' = s, with the   *)
(* premise as an assumption                                                  *)

let rrs_bh_field_bytes (flags:(int*int*bool) list) (off:int) (len:int) : thm =
  let wr = rrs_bh_written_tm flags `conn:int64` in
  let th0 = SPECL [`conn:int64`; `s:armstate`; `s':armstate`; wr;
                   mk_small_numeral off; mk_small_numeral len]
                  S2N_RRS_FIELD_OF_CONNK in
  let (prem,rest) = dest_conj (fst(dest_imp(concl th0))) in
  let (arith,nov) = dest_conj rest in
  let arith_th = EQT_ELIM(NUM_REDUCE_CONV arith) in
  let nov_th = TAC_PROOF(([],nov),
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_RRS_NOV_OFF THEN
    CONV_TAC NUM_REDUCE_CONV) in
  MP th0 (CONJ (ASSUME prem) (CONJ arith_th nov_th));;

(* the equation s' = s of the read of the field (off,bits) of conn          *)

let rrs_bh_field_eq (flags:(int*int*bool) list) (off:int) (bits:int) : thm =
  let bt = rrs_bh_field_bytes flags off (bits / 8) in
  let rd = match bits with
      8 -> S2N_RRS_B8 | 16 -> S2N_RRS_B16 | 32 -> S2N_RRS_B32
    | _ -> S2N_RRS_B64 in
  TAC_PROOF(([],mk_eq(rrs_bh_typed_read bits off "s'",
                      rrs_bh_typed_read bits off "s")),
            REWRITE_TAC[rd; bt]);;

(* the definitions of a part of the invariant unfolded, with the reads at   *)
(* numeral offsets from the connection                                       *)

let rrs_bh_pred_conv (defs:thm list) : conv =
  REWRITE_CONV (defs @ [LET_DEF; LET_END_DEF]) THENC
  DEPTH_CONV BETA_CONV THENC
  REWRITE_CONV (defs @ [LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC;
                        GSYM WORD_ADD]) THENC
  DEPTH_CONV NUM_ADD_CONV;;

(* ------------------------------------------------------------------------- *)
(* The outcome of the short read: the callee writes the bytes of header_in   *)
(* and its cursors, the cursors and the blob of buffer_in, wire_bytes_in     *)
(* and read_closed, and keeps the rest of the connection, with the stuffer   *)
(* `in`, the status and the version bytes (the pieces 1712, 1792 and 3585).  *)
(* ------------------------------------------------------------------------- *)

let rrs_bh5_kept_offs =
  [0; 576; 584; 592; 1629; 1668; 1712; 1752; 1792; 1796; 2104; 2124; 3585;
   3587];;
let rrs_bh5_flags = rrs_bh_pieces_flags rrs_bh5_kept_offs;;
let rrs_bh5_premise = rrs_bh_premise rrs_bh5_flags;;

(* the fields that the parts of the invariant read, outside the written     *)
(* pieces                                                                    *)

let rrs_bh5_fields =
  map (fun off -> (off,8)) [1668; 1748; 1768; 1788; 1852; 1908] @
  map (fun off -> (off,32))
   [1640; 1644; 1720; 1724; 1736; 1740; 1744; 1760; 1764; 1776; 1780; 1784;
    1824; 1828; 1840; 1844; 1848; 1880; 1884; 1896; 1900; 1904; 2032; 2060;
    1792; 2760] @
  map (fun off -> (off,64))
   [1632; 1712; 1752; 1816; 1872; 2752; 1608; 1912; 168; 176];;

let rrs_bh5_field_eqs =
  map (fun (off,bits) -> rrs_bh_field_eq rrs_bh5_flags off bits)
      rrs_bh5_fields;;

(* the new values of the written fields: the blob of buffer_in is either the *)
(* one allocated by the call (case A: the connection had none) or unchanged  *)

let rrs_bh5_caseab_tm (extra_a:string) (extra_b:string) : term =
  parse_term (Printf.sprintf
 "(read (memory :> bytes64 (word_add (conn:int64) (word 1672))) (s:armstate) =
   word 0 /\\
   read (memory :> bytes32 (word_add conn (word 1680))) s = word 0 /\\
   read (memory :> bytes32 (word_add conn (word 1684))) s = word 0 /\\
   read (memory :> bytes64 (word_add conn (word 1712))) s = word 0 /\\
   ~((nd:int64) = word 0) /\\
   read (memory :> bytes64 (word_add conn (word 1672))) (s':armstate) = nd /\\
   read (memory :> bytes32 (word_add conn (word 1680))) s' = word 16384 /\\
   read (memory :> bytes32 (word_add conn (word 1684))) s' = word 16384 /\\
   bit 0 (read (memory :> bytes8 (word_add conn (word 1688))) s') /\\
   MEM (nd,16384) ((live:H->(int64#num)list) (h':H)) /\\
   val nd + 16384 < 2 EXP 64%s) \\/
  (read (memory :> bytes64 (word_add conn (word 1672))) s' =
   read (memory :> bytes64 (word_add conn (word 1672))) s /\\
   read (memory :> bytes32 (word_add conn (word 1680))) s' =
   read (memory :> bytes32 (word_add conn (word 1680))) s /\\
   read (memory :> bytes32 (word_add conn (word 1684))) s' =
   read (memory :> bytes32 (word_add conn (word 1684))) s /\\
   read (memory :> bytes8 (word_add conn (word 1688))) s' =
   read (memory :> bytes8 (word_add conn (word 1688))) s%s)"
   extra_a extra_b);;

(* with the bound of the high water mark of buffer_in (for the cursors)     *)
let rrs_bh5_caseab =
  rrs_bh5_caseab_tm " /\\ hq <= 16384"
   " /\\ hq <= val (read (memory :> bytes32 (word_add conn (word 1680))) s)";;

let rrs_bh5_f1708 =
 `read (memory :> bytes8 (word_add (conn:int64) (word 1708))) (s':armstate) =
  read (memory :> bytes8 (word_add conn (word 1708))) (s:armstate)`;;

let rrs_bh5_curs =
 [`read (memory :> bytes32 (word_add (conn:int64) (word 1656))) (s':armstate) =
   word 0`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1660))) (s':armstate) =
   word n1`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1664))) (s':armstate) =
   word hh`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1696))) (s':armstate) =
   word w`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1700))) (s':armstate) =
   word w`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1704))) (s':armstate) =
   word hq`];;

let rrs_bh5_arith =
 [`n1 <= hh /\ hh <= 5 /\ w <= hq /\ n1 < 5 /\
   val (read (memory :> bytes32 (word_add (conn:int64) (word 1660)))
          (s:armstate)) <= n1`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1640))) (s:armstate) =
   word 5`];;

let rrs_bh5_stmt (hyps:term list) (concl:term) : term =
  list_mk_forall([`conn:int64`; `s:armstate`; `s':armstate`; `nd:int64`;
                  `live:H->(int64#num)list`; `h':H`; `n1:num`; `hh:num`;
                  `w:num`; `hq:num`],
                 mk_imp(list_mk_conj hyps,concl));;

(* the hypotheses (in this order) and the part of the invariant at s as the *)
(* last hypothesis                                                          *)

let rrs_bh5_common =
  [rrs_bh5_premise; rrs_bh5_f1708; rrs_bh5_caseab] @ rrs_bh5_curs @
  rrs_bh5_arith;;

let rrs_bh5_setup (defs:thm list) : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let n = length cs in
    let p_s = el (n-1) cs in
    let others = map (fun i -> el i cs) (0 -- (n-2)) in
    let caseab = el 2 cs in
    MAP_EVERY ASSUME_TAC (filter (fun t -> not (t == caseab)) others) THEN
    ASSUME_TAC (CONV_RULE (rrs_bh_pred_conv defs) p_s) THEN
    DISJ_CASES_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) caseab);;

let rrs_val_word_small = prove
 (`!n. n < 2 EXP 32 ==> val (word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let rrs_val16384 = prove(`val (word 16384:int32) = 16384`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;
let rrs_val5 = prove(`val (word 5:int32) = 5`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* a fact of the assumptions, by its term, as an antecedent of the goal      *)

let rrs_bh5_use (t:term) : tactic =
  FIRST_ASSUM(fun th -> if concl th = t then MP_TAC th else NO_TAC);;

(* the values of the cursors as numbers (the facts about the size of the    *)
(* blob of buffer_in are those of the case)                                  *)

let rrs_bh5_val_facts : tactic =
  SUBGOAL_THEN `hq < 2 EXP 32 /\ n1 < 2 EXP 32 /\ hh < 2 EXP 32 /\
                w < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `read (memory :> bytes32
             (word_add (conn:int64) (word 1680))) (s:armstate)`
             VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
    rrs_bh5_use `n1 < 5` THEN rrs_bh5_use `hh <= 5` THEN
    rrs_bh5_use `w <= hq` THEN
    FIRST [rrs_bh5_use `hq <= 16384`;
           rrs_bh5_use `hq <= val (read (memory :> bytes32
              (word_add (conn:int64) (word 1680))) (s:armstate))`] THEN
    POP_ASSUM(fun d -> POP_ASSUM MP_TAC THEN MP_TAC d) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val (word n1:int32) = n1 /\ val (word hh:int32) = hh /\
                val (word w:int32) = w /\ val (word hq:int32) = hq`
    ASSUME_TAC THENL
   [POP_ASSUM(fun th ->
      match CONJUNCTS th with
        [bq; bn; bh; bw] ->
          ACCEPT_TAC(end_itlist CONJ
            (map (MATCH_MP rrs_val_word_small) [bn; bh; bw; bq]))
      | _ -> failwith "rrs_bh5_val_facts");
    ALL_TAC];;

let rrs_bh5_close : tactic =
  ASM_REWRITE_TAC[rrs_val16384; rrs_val5; VAL_WORD_0; LE_0; LE_REFL];;

(* ------------------------------------------------------------------------- *)
(* The parts.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_SHAPE5 = prove
 (rrs_bh5_stmt (rrs_bh5_common @
    [`s2n_int_shape (conn:int64) (s:armstate)`])
    `s2n_int_shape (conn:int64) (s':armstate)`,
  rrs_bh5_setup [s2n_int_shape; ALL] THEN
  CONV_TAC (rrs_bh_pred_conv [s2n_int_shape; ALL]) THEN
  REWRITE_TAC rrs_bh5_field_eqs THEN
  ASM_REWRITE_TAC[]);;

let S2N_RRS_BLOBS5 = prove
 (rrs_bh5_stmt (rrs_bh5_common @
    [`s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h':H)
        (s:armstate)`])
    `s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h':H)
        (s':armstate)`,
  rrs_bh5_setup [s2n_int_blobs; ALL] THEN
  CONV_TAC (rrs_bh_pred_conv [s2n_int_blobs; ALL]) THEN
  REWRITE_TAC rrs_bh5_field_eqs THEN
  rrs_bh5_close THEN ASM_MESON_TAC[]);;

let S2N_RRS_BUFS5 = prove
 (rrs_bh5_stmt (rrs_bh5_common @
    [`s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h':H)
        (s:armstate)`])
    `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h':H)
        (s':armstate)`,
  rrs_bh5_setup [s2n_int_bufs; s2n_int_stuffer; ALL] THEN
  rrs_bh5_val_facts THEN
  CONV_TAC (rrs_bh_pred_conv [s2n_int_bufs; s2n_int_stuffer; ALL]) THEN
  REWRITE_TAC rrs_bh5_field_eqs THEN
  rrs_bh5_close);;

(* D1b-xiv (D-U): while the header is incomplete the read cursor of          *)
(* buffer_in is the write cursor of header_in: the new cursors are equal     *)
(* (w = n1)                                                                  *)

let S2N_RRS_INREL5 = prove
 (rrs_bh5_stmt (rrs_bh5_common @
    [`w:num = n1`; `s2n_srv_in_rel (conn:int64) (s:armstate)`])
    `s2n_srv_in_rel (conn:int64) (s':armstate)`,
  rrs_bh5_setup [s2n_srv_in_rel] THEN
  rrs_bh5_val_facts THEN
  W(fun (asl,w) ->
    let lt5 = TAC_PROOF((asl,
      `val (read (memory :> bytes32 (word_add (conn:int64) (word 1660)))
             (s:armstate)) < 5`),
      rrs_bh5_use `n1 < 5` THEN
      rrs_bh5_use `val (read (memory :> bytes32
          (word_add (conn:int64) (word 1660))) (s:armstate)) <= n1` THEN
      ARITH_TAC) in
    RULE_ASSUM_TAC(REWRITE_RULE[EQT_INTRO lt5])) THEN
  CONV_TAC (rrs_bh_pred_conv [s2n_srv_in_rel]) THEN
  REWRITE_TAC rrs_bh5_field_eqs THEN
  rrs_bh5_close THEN
  REPEAT CONJ_TAC THEN
  DISCH_THEN(fun th ->
    rrs_bh5_use `n1 < 5` THEN TRY(rrs_bh5_use `w:num = n1`) THEN
    MP_TAC(if is_conj(concl th) then CONJUNCT2 th else th) THEN
    ARITH_TAC));;

let S2N_RRS_POSOK5 = prove
 (rrs_bh5_stmt (rrs_bh5_common @ [`s2n_srv_pos_ok (conn:int64) (s:armstate)`])
    `s2n_srv_pos_ok (conn:int64) (s':armstate)`,
  rrs_bh5_setup [s2n_srv_pos_ok] THEN
  CONV_TAC (rrs_bh_pred_conv [s2n_srv_pos_ok]) THEN
  REWRITE_TAC rrs_bh5_field_eqs THEN
  ASM_REWRITE_TAC[]);;

let S2N_RRS_STATUS5 = prove
 (rrs_bh5_stmt (rrs_bh5_common @
    [`s2n_srv_in_status (conn:int64) (s:armstate)`])
    `s2n_srv_in_status (conn:int64) (s':armstate)`,
  rrs_bh5_setup [s2n_srv_in_status] THEN
  CONV_TAC (rrs_bh_pred_conv [s2n_srv_in_status]) THEN
  REWRITE_TAC rrs_bh5_field_eqs THEN
  ASM_REWRITE_TAC[]);;

(* the pending input: the bytes of header_in, nothing in buffer_in (its     *)
(* cursors are equal)                                                        *)

let S2N_RRS_PENDING5 = prove
 (`!(conn:int64) (s':armstate) n1 w.
     read (memory :> bytes32 (word_add conn (word 1660))) s' = word n1 /\
     read (memory :> bytes32 (word_add conn (word 1696))) s' = word w /\
     read (memory :> bytes32 (word_add conn (word 1700))) s' = word w /\
     n1 < 5
     ==> s2n_srv_pending_in conn s' =
         read (memory :> bytelist (word_add conn (word 1624),n1)) s'`,
  REPEAT STRIP_TAC THEN
  CONV_TAC (rrs_bh_pred_conv [s2n_srv_pending_in]) THEN
  SUBGOAL_THEN `val (word n1:int32) = n1` ASSUME_TAC THENL
   [MATCH_MP_TAC rrs_val_word_small THEN
    MP_TAC(ASSUME `n1 < 5`) THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[SUB_REFL; S2N_RRS_BYTELIST_0; APPEND_NIL] THEN
  SUBGOAL_THEN `~(n1 = 5)` (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ASSUME `n1 < 5`) THEN ARITH_TAC; REWRITE_TAC[APPEND_NIL]]);;

(* ------------------------------------------------------------------------- *)
(* More lemmas for the head after the short read.                            *)
(* ------------------------------------------------------------------------- *)

(* a kept 32-bit field gives the bytes, and kept bytes give the bytes list  *)

let S2N_RRS_B32_KEEP = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s
     ==> read (memory :> bytes(a,4)) s' = read (memory :> bytes(a,4)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_RRS_B32] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(SPECL [`a:int64`; `4`; `s:armstate`] S2N_RRS_BYTES_BOUND) THEN
  MP_TAC(SPECL [`a:int64`; `4`; `s':armstate`] S2N_RRS_BYTES_BOUND) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun a0 ->
    if is_eq(concl a0) then MP_TAC a0 THEN ASM_SIMP_TAC[MOD_LT]
    else failwith "no"));;

let S2N_RRS_RDLIST = prove
 (`!(a:int64) n (s:armstate).
     read (memory :> bytelist(a,n)) s =
     bytelist_of_num n (read (memory :> bytes(a,n)) s)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; through; read]);;

let S2N_RRS_BYTELIST_OF_BYTES = prove
 (`!(a:int64) n (s:armstate) (s':armstate).
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RRS_RDLIST] THEN
  ASM_REWRITE_TAC[]);;

(* the count of the bytes read: wire_bytes_in modulo 2^64 *)

let S2N_RRS_MISC_WB5 = prove
 (`!(conn:int64) (g:tls_ghost) (m:num) (s:armstate) (s':armstate).
     s2n_rio_misc_wb conn g s /\
     read (memory :> bytes64 (word_add conn (word 2096))) s' =
     word_add (read (memory :> bytes64 (word_add conn (word 2096))) s)
              (word m) /\
     m <= LENGTH (tls_g_inp g)
     ==> s2n_rio_misc_wb conn (s2n_rio_gf g m) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rio_misc_wb; S2N_RRS_GF_FIELDS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (SUB_LIST (0,m) (tls_g_inp g)) = m` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_LENGTH_PREFIX THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

(* in the first read (buffer_in empty) the stuffer `in` has no data *)

let S2N_RRS_IND0 = prove
 (`!(conn:int64) live (h:H) (s:armstate).
     s2n_int_bufs conn live h s /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = word 0 /\
     read (memory :> bytes32 (word_add conn (word 1680))) s = word 0
     ==> read (memory :> bytes64 (word_add conn (word 1712))) s = word 0`,
  REPEAT GEN_TAC THEN
  CONV_TAC (LAND_CONV (LAND_CONV
    (rrs_bh_pred_conv [s2n_int_bufs; s2n_int_stuffer; ALL]))) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && can (find_term (fun t -> t = `5`)) (concl th)
    then DISJ_CASES_THEN2 ACCEPT_TAC
           (fun c2 -> MP_TAC(CONJUNCT2 c2) THEN
                      ASM_REWRITE_TAC[VAL_WORD_0] THEN
                      REWRITE_TAC[ARITH_RULE `~(n + 5 <= 0)`]) th
    else NO_TAC));;

(* the parts that mention the live blocks only by membership are kept when   *)
(* the allocator has more live blocks                                        *)

let S2N_RRS_MONO_BLOBS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_blobs conn live h s
     ==> s2n_int_blobs conn live h' s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_blobs; LET_DEF; LET_END_DEF; ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_RRS_MONO_BUFS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_bufs conn live h s
     ==> s2n_int_bufs conn live h' s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_bufs; s2n_int_stuffer; LET_DEF; LET_END_DEF; ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* a block of the allocator does not wrap around the address space *)

let S2N_RRS_NEWBLOCK_NOWRAP = prove
 (`!(b:int64) bn (regions:(int64#num)list).
     ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions /\
     ALL (nonoverlapping (word 0,1)) regions /\
     EX (contained (b,bn)) regions /\ 0 < bn
     ==> val b + bn < 2 EXP 64`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; EX] THEN
  X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
    (ISPEC `h:int64#num` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THENL
   [MP_TAC(SPECL [`b:int64`; `bn:num`; `a:int64`; `n:num`]
      ALLOC_IB_CONTAINED_SIMPLE) THEN
    ASM_REWRITE_TAC[GSYM ALLOC_IB_NOWRAP] THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The block that the call allocates for buffer_in: it does not wrap around  *)
(* the address space and it is apart from every live block of the heap       *)
(* before (including the connection, the configuration and the crypto        *)
(* parameters, which the model of the callee carves out), from the carved    *)
(* model of the callee.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_NOV_NEQ = prove
 (`!(a:int64) n (b:int64) m. nonoverlapping (a,n) (b,m) /\ ~(n = 0) /\
                             ~(m = 0)
     ==> ~(a = b)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    rrs_bl_has_const "nonoverlapping" (concl th))) THEN
  REWRITE_TAC[nonoverlapping; DIMINDEX_64; NONOVERLAPPING_MODULO_REFL] THEN
  ASM_REWRITE_TAC[]);;

let S2N_RRS_NEWBLOCK_APART = prove
 (`!(bl:(int64#num)list) (regions:(int64#num)list) (pb:int64) (b:int64) bn.
     s2n_hsee_carves_ok bl /\ ALL (nonoverlapping (word 0,1)) regions /\
     MEM (b,bn) bl /\ 0 < bn /\
     EX (contained (pb,16384)) (s2n_hsee_carves bl regions)
     ==> nonoverlapping (pb,16384) (b,bn) /\ ~(b = pb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (pb:int64,16384) (b:int64,bn)` ASSUME_TAC THENL
   [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `s2n_hsee_carves (bl:(int64#num)list) regions` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HSEE_CARVES_BLOCK THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`pb:int64`; `16384`; `b:int64`; `bn:num`] S2N_RRS_NOV_NEQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  MESON_TAC[]);;

let S2N_RRS_FRESH = prove
 (`!(l:(int64#num)list) (pb:int64) (conn:int64) (cfgp:int64) (p:int64).
     (!x m y n. MEM (x,m) l /\ MEM (y,n) l /\ x = y ==> m = n) /\
     MEM (conn,4280) l /\ MEM (cfgp,552) l /\ MEM (p,952) l /\
     (nonoverlapping (pb,16384) (conn,4280) /\ ~(conn = pb)) /\
     (nonoverlapping (pb,16384) (cfgp,552) /\ ~(cfgp = pb)) /\
     (nonoverlapping (pb,16384) (p,952) /\ ~(p = pb)) /\
     (!q1 q2. MEM (q1,q2) l /\ ~(q1 = conn) /\ ~(q1 = cfgp) /\ ~(q1 = p)
              ==> ~(q1 = pb) /\ nonoverlapping (pb,16384) (q1,q2))
     ==> ALL (\q:int64#num. ~(FST q = pb) /\ nonoverlapping (pb,16384) q) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q1:int64`; `q2:num`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `q1 = conn:int64` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `q2 = 4280` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o
        SPECL [`conn:int64`; `q2:num`; `conn:int64`; `4280`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> t = `x:int64`)) (concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  ASM_CASES_TAC `q1 = cfgp:int64` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `q2 = 552` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o
        SPECL [`cfgp:int64`; `q2:num`; `cfgp:int64`; `552`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> t = `x:int64`)) (concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  ASM_CASES_TAC `q1 = p:int64` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `q2 = 952` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`p:int64`; `q2:num`; `p:int64`; `952`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> t = `x:int64`)) (concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FST] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q1:int64`; `q2:num`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `q1:int64`)) (concl th))) THEN
  ASM_REWRITE_TAC[FST]);;

let rrs_nb_stmt = `!regions align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) alloc free (h:H) (s:armstate) (h1:H)
    (pb:int64) (conn:int64) (cfgp:int64) (p:int64).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     s2n_hsee_carves_ok [conn,4280; cfgp,552; p,952] /\
     ALL (nonoverlapping (word 0,1)) regions /\
     ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions /\
     MEM (conn,4280) (live h) /\ MEM (cfgp,552) (live h) /\
     MEM (p,952) (live h) /\
     allocator_model (s2n_hsee_carves [conn,4280; cfgp,552; p,952] regions)
       align (s2n_hsee_carves_repr heap_repr live
                [conn,4280; cfgp,552; p,952])
       (s2n_hsee_carves_live live [conn,4280; cfgp,552; p,952]) alloc free /\
     alloc h 16384 = (pb,h1) /\ ~(pb = word 0)
     ==> val pb + 16384 < 2 EXP 64 /\
         ALL (\q:int64#num. ~(FST q = pb) /\ nonoverlapping (pb,16384) q)
             (live h)`;;

let rrs_nb_bl = `[conn:int64,4280; cfgp:int64,552; p:int64,952]`;;

let rrs_nb_proof (th:thm) : thm =
  let cs = CONJUNCTS th in
  let am = el 0 cs and hr = el 1 cs and ok = el 2 cs and nz = el 3 cs
  and lt = el 4 cs and m1 = el 5 cs and m2 = el 6 cs and m3 = el 7 cs
  and amc = el 8 cs and al = el 9 cs and pnz = el 10 cs in
  let uniq = MP (SPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`]
        S2N_RRS_MODEL_UNIQ) (CONJ am hr) in
  let dist = MP (SPECL [`conn:int64`; `cfgp:int64`; `p:int64`;
        `(live:H->(int64#num)list) h`] S2N_RRS_DISTINCT)
        (end_itlist CONJ [uniq; m1; m2; m3]) in
  let iff = MP (SPECL [rrs_nb_bl; `heap_repr:H->armstate->bool`;
                       `live:H->(int64#num)list`; `h:H`; `s:armstate`]
                      S2N_HSEE_CARVES_REPR) dist in
  let allmem = rrs_pq_prove [("a",m1);("b",m2);("c",m3)]
    `ALL (\x:int64#num. MEM x ((live:H->(int64#num)list) (h:H)))
         [conn:int64,4280; cfgp:int64,552; p:int64,952]`
    (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     ASM_REWRITE_TAC[]) in
  let crep = EQ_MP (SYM iff) (CONJ hr allmem) in
  let clause = el 2 (CONJUNCTS (REWRITE_RULE [allocator_model] amc)) in
  let c3 = MP (SPECL [`h:H`; `s:armstate`; `16384`; `pb:int64`; `h1:H`] clause)
    (end_itlist CONJ [crep; al; pnz]) in
  let cs3 = CONJUNCTS c3 in
  let ex_c2 = el 1 cs3 in
  let ex_c = MP (SPECL [rrs_nb_bl; `regions:(int64#num)list`; `pb:int64`;
                        `16384`] S2N_HSEE_CARVES_EX)
    (end_itlist CONJ [nz; ok; ex_c2]) in
  let nowrap = MP (SPECL [`pb:int64`; `16384`; `regions:(int64#num)list`]
                         S2N_RRS_NEWBLOCK_NOWRAP)
    (end_itlist CONJ [lt; nz; ex_c; ARITH_RULE `0 < 16384`]) in
  let apart b bn =
    let memb = EQT_ELIM(REWRITE_CONV[MEM; PAIR_EQ]
      (mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                       mk_pair(b,mk_small_numeral bn)),rrs_nb_bl))) in
    MP (SPECL [rrs_nb_bl; `regions:(int64#num)list`; `pb:int64`; b;
               mk_small_numeral bn] S2N_RRS_NEWBLOCK_APART)
       (end_itlist CONJ [ok; nz; memb;
          EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` `0`
                                     (mk_small_numeral bn))); ex_c2]) in
  let a1 = apart `conn:int64` 4280 and a2 = apart `cfgp:int64` 552
  and a3 = apart `p:int64` 952 in
  let f2 = rrs_pq_prove [("f",el 2 cs3)]
    `!q1 q2. MEM (q1,q2) ((live:H->(int64#num)list) (h:H)) /\
             ~(q1 = conn:int64) /\ ~(q1 = cfgp:int64) /\ ~(q1 = p:int64)
             ==> ~(q1 = pb:int64) /\ nonoverlapping (pb,16384) (q1,q2)`
    (REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
     FIRST_X_ASSUM(MP_TAC o check (fun th ->
       can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "s2n_hsee_carves_live")) (concl th))) THEN
     REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
     DISCH_THEN(MP_TAC o SPECL [`q1:int64`; `q2:num`]) THEN
     REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; FST; MEM] THEN
     ASM_REWRITE_TAC[]) in
  let fresh = MP (SPECL [`(live:H->(int64#num)list) (h:H)`; `pb:int64`;
                         `conn:int64`; `cfgp:int64`; `p:int64`]
                        S2N_RRS_FRESH)
    (end_itlist CONJ [uniq; m1; m2; m3; a1; a2; a3; f2]) in
  CONJ nowrap fresh;;

let S2N_RRS_NEWBLOCK = prove(rrs_nb_stmt,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ACCEPT_TAC (rrs_nb_proof th)));;
