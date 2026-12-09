(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the parts of the invariant   *)
(* inside the call that read the fields of the stuffers, at the state after  *)
(* a call that succeeds with a complete record (S2N_RRT_RDOK).               *)
(*                                                                           *)
(* The call writes the cursors of header_in (read 0, written 5, high water   *)
(* mark 5), the blob and the cursors of buffer_in (the read cursor and the   *)
(* write cursor are those of the end of the record, off + n, the high water  *)
(* mark hF), the stuffer `in` (a view of the n bytes of the record from the  *)
(* offset off of the block: its read cursor is 0, its write cursor w2, the   *)
(* length of the content, its flags are 4), the status of the record (1),    *)
(* and keeps the other bytes of the connection that the parts read (the      *)
(* pieces that the call keeps, as for the head after a short read: the bytes *)
(* outside the pieces that it writes are those of the state before).         *)
(* The lemmas are generic in the connection, the two states, the new block   *)
(* of buffer_in (nd, when the connection had none) and the numbers: off the  *)
(* offset of the fragment (5), n the length of the record, w2 the length of  *)
(* the content, hF the high water mark of buffer_in.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_head5_proof.ml";;

(* the pieces of the connection that the call keeps: the first 576 bytes,    *)
(* the pointers client and server, the bytes up to header_in, the padding    *)
(* of header_in, the 4 bytes before the blob of buffer_in, the stuffer out,  *)
(* the bytes between in_status and wire_bytes_in, the bytes after it and     *)
(* before read_closed, and those after write_closed except the version bytes *)

let rrt_ok_kept_offs =
  [0; 576; 584; 592; 1629; 1668; 1752; 1796; 2104; 2124; 3587];;
let rrt_ok_flags = rrs_bh_pieces_flags rrt_ok_kept_offs;;
let rrt_ok_premise = rrs_bh_premise rrt_ok_flags;;

(* the hypotheses: the new values of the fields that the call writes *)

let rrt_ok_f1708 =
 `read (memory :> bytes8 (word_add (conn:int64) (word 1708))) (s':armstate) =
  word_or (read (memory :> bytes8 (word_add conn (word 1708))) (s:armstate))
          (word 4)`;;

let rrt_ok_caseab =
  rrs_bh5_caseab_tm
   " /\\ hF <= 16384"
   (" /\\ hF <= val (read (memory :> bytes32 (word_add conn (word 1680))) s)" ^
    " /\\ val (read (memory :> bytes64 (word_add conn (word 1672))) s) +" ^
    " val (read (memory :> bytes32 (word_add conn (word 1680))) s) <" ^
    " 2 EXP 64 /\\" ^
    " ~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)");;

let rrt_ok_news =
 [`read (memory :> bytes32 (word_add (conn:int64) (word 1656))) (s':armstate) =
   word 0`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1660))) (s':armstate) =
   word 5`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1664))) (s':armstate) =
   word 5`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1696))) (s':armstate) =
   word (off + n)`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1700))) (s':armstate) =
   word (off + n)`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1704))) (s':armstate) =
   word hF`;
  `read (memory :> bytes64 (word_add (conn:int64) (word 1712))) (s':armstate) =
   word_add (read (memory :> bytes64 (word_add conn (word 1672))) s')
            (word off)`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1720))) (s':armstate) =
   word n`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1724))) (s':armstate) =
   word 0`;
  `~bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1728)))
             (s':armstate))`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1736))) (s':armstate) =
   word 0`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1740))) (s':armstate) =
   word w2`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1744))) (s':armstate) =
   word n`;
  `read (memory :> bytes8 (word_add (conn:int64) (word 1748))) (s':armstate) =
   word 4`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1792))) (s':armstate) =
   word 1`];;

let rrt_ok_arith =
 [`off = 5 /\ w2 <= n /\ off + n <= hF /\ n <= 17535`;
  `read (memory :> bytes32 (word_add (conn:int64) (word 1640))) (s:armstate) =
   word 5`];;

let rrt_ok_stmt (hyps:term list) (concl:term) : term =
  list_mk_forall([`conn:int64`; `s:armstate`; `s':armstate`; `nd:int64`;
                  `live:H->(int64#num)list`; `h':H`; `off:num`; `n:num`;
                  `w2:num`; `hF:num`],
                 mk_imp(list_mk_conj hyps,concl));;

(* the common hypotheses, then the part at the state before as the last *)

let rrt_ok_common =
  [rrt_ok_premise; rrt_ok_f1708; rrt_ok_caseab] @ rrt_ok_news @ rrt_ok_arith;;

let rrt_ok_setup (defs:thm list) : tactic =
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

(* the reads of kept fields of the connection at s' in the goal are those   *)
(* at s (from the premise of the pieces)                                    *)

let rrt_ok_in_kept (off:int) (len:int) : bool =
  exists (fun (po,pl,k) -> k && po <= off && off + len <= po + pl)
         rrt_ok_flags;;

let rrt_ok_pats =
  map (fun bits -> (bits,
    parse_term (Printf.sprintf
      "read (memory :> bytes%d (word_add (conn:int64) (word k))) \
       (s':armstate)" bits))) [8;16;32;64];;

let rrt_ok_atom (t:term) : (int*int) option =
  try
    Some(tryfind (fun (bits,pat) ->
      let (_,tmi,_) = term_match [] pat t in
      let k = fst(find (fun (_,v) -> v = `k:num`) tmi) in
      (Num.int_of_num(dest_numeral k),bits)) rrt_ok_pats)
  with Failure _ -> None;;

let rrt_ok_field_eqs_of (t:term) : thm list =
  let atoms = setify(mapfilter (fun a -> match rrt_ok_atom a with
                  Some(k,bits) -> (k,bits) | None -> failwith "no")
                (find_terms (fun a -> rrt_ok_atom a <> None) t)) in
  mapfilter (fun (k,bits) ->
    if rrt_ok_in_kept k (bits/8) then rrs_bh_field_eq rrt_ok_flags k bits
    else failwith "written") atoms;;

let rrt_ok_field_rw : tactic = fun (asl,w) ->
  REWRITE_TAC (rrt_ok_field_eqs_of w) (asl,w);;

let S2N_RRT_BIT0_OR4 = prove
 (`!x:byte. bit 0 (word_or x (word 4)) <=> bit 0 x`, CONV_TAC WORD_BLAST);;

let S2N_RRT_ADD_NZ = prove
 (`!a:int64 k. 0 < k /\ val a + k < 2 EXP 64
               ==> ~(word_add a (word k) = word 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val (word_add a (word k):int64) = val a + k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `word_add a (word k) = word 0:int64`
    then MP_TAC(AP_TERM `val:int64->num` th) else NO_TAC) THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC);;

let S2N_RRT_VAL_ADD = prove
 (`!a:int64 k. val a + k < 2 EXP 64 ==> val (word_add a (word k)) = val a + k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* the arithmetic of the room: the block of buffer_in does not wrap around  *)
(* and holds the record (the facts of the two cases of the blob)             *)

let rrt_ok_facts_a =
 [`val (nd:int64) + 16384 < 2 EXP 64`; `hF <= 16384`; `5 + n <= hF`;
  `n <= 17535`];;
let rrt_ok_facts_b =
 [`val (read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
        (s:armstate)) +
   val (read (memory :> bytes32 (word_add conn (word 1680))) s) < 2 EXP 64`;
  `hF <= val (read (memory :> bytes32 (word_add (conn:int64) (word 1680)))
                  (s:armstate))`; `5 + n <= hF`; `n <= 17535`];;

let rrt_ok_arith_tac : tactic =
  FIRST [MAP_EVERY UNDISCH_TAC rrt_ok_facts_a THEN ARITH_TAC;
         MAP_EVERY UNDISCH_TAC rrt_ok_facts_b THEN ARITH_TAC];;

(* the nonzero address of the data of in, from the room of the block *)

let rrt_ok_nz_tac : tactic = fun (asl,w) ->
  let t = find_term (fun t ->
    match t with
      Comb(Comb(Const("word_add",_),_),Comb(Const("word",_),_)) -> true
    | _ -> false) w in
  let a = lhand t and k = rand(rand t) in
  (MP_TAC (SPECL [a; k] S2N_RRT_ADD_NZ) THEN
   ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; rrt_ok_arith_tac]; ALL_TAC] THEN
   DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The parts.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_BIT1_OR4 = prove
 (`!x:byte. bit 1 (word_or x (word 4)) <=> bit 1 x`, CONV_TAC WORD_BLAST);;
let S2N_RRT_NBIT0_4 = prove(`~bit 0 (word 4:byte)`, CONV_TAC WORD_BLAST);;

(* the values of the 32-bit words of the lemma, as numbers *)

let rrt_ok_val_facts : tactic =
  SUBGOAL_THEN `hF < 2 EXP 32` ASSUME_TAC THENL
   [FIRST
     [UNDISCH_TAC `hF <= 16384` THEN ARITH_TAC;
      MP_TAC(ISPEC `read (memory :> bytes32 (word_add (conn:int64)
                            (word 1680))) (s:armstate)` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN
      UNDISCH_TAC `hF <= val (read (memory :> bytes32
                     (word_add (conn:int64) (word 1680))) (s:armstate))` THEN
      ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `n < 2 EXP 32 /\ w2 < 2 EXP 32 /\ 5 + n < 2 EXP 32`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`n <= 17535`; `w2 <= n`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t rrs_val_word_small) THEN ANTS_TAC THENL
               [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC])
    [`n:num`; `w2:num`; `5 + n:num`; `hF:num`];;

(* the offset of the fragment is 5: substitute it, then the values of the    *)
(* words and the fields of the connection that are kept                      *)

let rrt_ok_start (defs:thm list) : tactic =
  rrt_ok_setup defs THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `off = 5`)) THEN
  rrt_ok_val_facts THEN
  CONV_TAC (rrs_bh_pred_conv defs) THEN rrt_ok_field_rw;;

let rrt_ok_rw =
  [S2N_RRT_BIT0_OR4; S2N_RRT_BIT1_OR4; S2N_RRT_NBIT0_4; rrs_val16384;
   rrs_val5; VAL_WORD_0];;

(* val (word_add a (word k)) = val a + k when there is room *)

let rrt_ok_valadd_tac : tactic = fun (asl,w) ->
  let ts = setify(find_terms (fun t ->
    match t with
      Comb(Const("val",_),Comb(Comb(Const("word_add",_),_),
                               Comb(Const("word",_),_))) -> true
    | _ -> false) w) in
  MAP_EVERY (fun t ->
    let wa = rand t in
    let a = lhand wa and k = rand(rand wa) in
    MP_TAC (SPECL [a; k] S2N_RRT_VAL_ADD) THEN
    ANTS_TAC THENL [rrt_ok_arith_tac; DISCH_TAC]) ts (asl,w);;

let S2N_RRT_BLOBSO = prove
 (rrt_ok_stmt
    (rrt_ok_common @
     [`s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h':H)
         (s:armstate)`])
    `s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h':H)
        (s':armstate)`,
  rrt_ok_start [s2n_int_blobs; ALL] THEN
  ASM_REWRITE_TAC rrt_ok_rw THEN rrt_ok_valadd_tac THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  REPEAT CONJ_TAC THEN FIRST [rrt_ok_arith_tac; ASM_MESON_TAC[]]);;

let S2N_RRT_SHAPEO = prove
 (rrt_ok_stmt (rrt_ok_common @ [`s2n_int_shape (conn:int64) (s:armstate)`])
    `s2n_int_shape (conn:int64) (s':armstate)`,
  rrt_ok_start [s2n_int_shape; ALL] THEN
  ASM_REWRITE_TAC rrt_ok_rw THEN
  rrt_ok_nz_tac);;

let S2N_RRT_BUFSO = prove
 (rrt_ok_stmt
    (rrt_ok_common @
     [`s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h':H)
         (s:armstate)`])
    `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h':H)
        (s':armstate)`,
  rrt_ok_start [s2n_int_bufs; s2n_int_stuffer; ALL] THEN
  ASM_REWRITE_TAC rrt_ok_rw THEN rrt_ok_valadd_tac THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [rrt_ok_arith_tac; DISJ2_TAC THEN rrt_ok_arith_tac;
         ASM_MESON_TAC[]]);;

let S2N_RRT_POSOKO = prove
 (rrt_ok_stmt (rrt_ok_common @ [`s2n_srv_pos_ok (conn:int64) (s:armstate)`])
    `s2n_srv_pos_ok (conn:int64) (s':armstate)`,
  rrt_ok_start [s2n_srv_pos_ok] THEN
  ASM_REWRITE_TAC[]);;

(* the count of the bytes read is that of the ghost states gf and g1 *)

let S2N_RRT_MISC_WB_G1 = prove
 (`!(conn:int64) (g:tls_ghost) ty d p k (s:armstate).
     s2n_rio_misc_wb conn (s2n_rio_gf g k) s
     ==> s2n_rio_misc_wb conn (s2n_rio_g1 g ty d p k) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_misc_wb; s2n_rio_g1; s2n_rio_gf; tls_g_R]);;
