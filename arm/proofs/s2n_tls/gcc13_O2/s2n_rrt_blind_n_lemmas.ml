(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the blindness premise of     *)
(* the outcomes in which the error blinding is applied or a record is        *)
(* opened (the statement of s2n_rrt_blind_lemmas.ml for the lemma            *)
(* S2N_RIO_KBLIND_N of s2n_rio_kblind_spec.ml).                              *)
(*                                                                           *)
(* The lemma S2N_RIO_KBLIND_N says that the part Kn of the head invariant    *)
(* holds at every state s' whose memory agrees with that of s on every byte  *)
(* outside the regions W that the read writes (the nine regions of the       *)
(* connection and the block of buffer_in, the write timer, the delay and     *)
(* write_closed that the blinding writes, the client's record MAC and        *)
(* sequence number of the two blocks of crypto parameters, the stack window  *)
(* of the driver, the thread-local block, the location of errno, the region  *)
(* of the callbacks and the region of AWS-LC), except the free bytes of the *)
(* allocator. S2N_RRT_BLIND_N25 and S2N_RRT_BLIND_N20 prove that agreement   *)
(* for the state after the call of T2, from its frame and the pieces of the  *)
(* connection that its postcondition keeps: the connection is in consecutive *)
(* pieces that the call keeps or writes. The outcomes in which the error     *)
(* blinding is applied (the header rejected, the record that does not parse) *)
(* keep 13 of 25 pieces (the blinding writes the timer and the delay inside  *)
(* the first 576 bytes, and write_closed after read_closed); the outcomes in *)
(* which a record is opened keep 11 of the 20 pieces of s2n_rrs_blind_       *)
(* lemmas.ml (the whole of the first 576 bytes). The sequence number and the *)
(* MAC state of the record parse are inside the regions of crypto parameters *)
(* of W (hypotheses). S2N_RRT_KBN25 and S2N_RRT_KBN20 apply S2N_RIO_KBLIND_N *)
(* to them: the part Kn at the state after the call.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* A partition of the connection into consecutive pieces, kept or written by *)
(* the call: the lemma that a byte is in a piece, and that a byte that is   *)
(* apart from the written pieces is in a kept piece.                        *)
(* ------------------------------------------------------------------------- *)

(* the 25 pieces of the outcomes in which the error blinding is applied (the *)
(* timer, the delay and write_closed are written inside the first 576 bytes  *)
(* and the last bytes after read_closed)                                     *)

let rrt_pc25 =
 [0,104,true; 104,8,false; 112,8,true; 120,8,false; 128,448,true;
  576,8,true; 584,8,true; 592,1032,true; 1624,5,false; 1629,27,true;
  1656,12,false; 1668,4,true; 1672,24,false; 1696,16,false; 1712,40,false;
  1752,40,true; 1792,4,false; 1796,300,true; 2096,8,false; 2104,16,true;
  2120,4,false; 2124,4,false; 2128,1457,true; 3585,2,false; 3587,693,true];;

let rrt_pc_all_tm (pcs:(int*int*bool) list) (c:term) =
  mk_list(map (fun (off,l,_) -> rrs_conn_piece_tm c off l) pcs,
          `:int64#num`);;
let rrt_pc_kept_tm (pcs:(int*int*bool) list) (c:term) =
  mk_list(map (fun (off,l,_) -> rrs_conn_piece_tm c off l)
              (filter (fun (_,_,k) -> k) pcs), `:int64#num`);;
let rrt_pc_written_tm (pcs:(int*int*bool) list) (c:term) =
  mk_list(map (fun (off,l,_) -> rrs_conn_piece_tm c off l)
              (filter (fun (_,_,k) -> not k) pcs), `:int64#num`);;

(* a byte of the connection is in one of the pieces *)

let rrt_pc_ex_piece (pcs:(int*int*bool) list) : thm = prove
 (mk_forall(`c:int64`,mk_forall(`j:num`,
   mk_imp(`j < 4280`,
     mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
        `contained (word_add (c:int64) (word j),1)`),
       rrt_pc_all_tm pcs `c:int64`)))),
  REPEAT STRIP_TAC THEN REWRITE_TAC[EX] THEN
  (let n = length pcs in
  let offs = Array.of_list (map (fun (off,_,_) -> off) pcs) in
  let rec leaf k =
    (let rec dj i = if i = 0 then ALL_TAC else DISJ2_TAC THEN dj (i-1) in
     dj k) THEN
    (if k < n - 1 then DISJ1_TAC else ALL_TAC) THEN
    MATCH_MP_TAC S2N_RRS_CONT_OFF THEN ASM_ARITH_TAC in
  let rec tree lo hi =
    if hi - lo = 1 then leaf lo else
    let mid = (lo + hi) / 2 in
    ASM_CASES_TAC (mk_binop `(<):num->num->bool` `j:num`
                            (mk_small_numeral offs.(mid))) THENL
     [tree lo mid; tree mid hi] in
  tree 0 n));;

(* a byte of the connection that the read does not write is in a kept piece *)

let rrt_pc_conn_part (pcs:(int*int*bool) list) : thm =
  let ex_piece = rrt_pc_ex_piece pcs in
  REWRITE_RULE[WORD_ADD_0] (prove
   (mk_forall(`c:int64`,mk_forall(`a:int64`,
     mk_imp(mk_conj(`contained (a:int64,1) (c:int64,4280)`,
        mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                        `nonoverlapping (a:int64,1)`),
                rrt_pc_written_tm pcs `c:int64`)),
       mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                       `contained (a:int64,1)`),
               rrt_pc_kept_tm pcs `c:int64`)))),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `contained (a:int64,1) (c:int64,4280)`)) THEN
    REWRITE_TAC[CONTAINED] THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> is_eq(concl th)) o REWRITE_RULE[WORD_ADD_0]) THEN
    MP_TAC(SPECL [`c:int64`; `j:num`] ex_piece) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[EX] THEN
    FIRST_X_ASSUM(MP_TAC o
                  check (fun th -> rrt_bl_has_const "ALL" (concl th))) THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
    FIRST [ASM_MESON_TAC[S2N_RRS_CONT_NOT_NOV];
           REWRITE_TAC[EX] THEN
           REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC;
                          DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                          DISJ2_TAC])]));;

(* a byte of a region of the list that it is apart from is not in a region *)
(* inside one of the list                                                  *)

let S2N_RRT_CONT_WCP = prove
 (`!(a:int64) (x:int64) (n:num) (l:(int64#num)list).
     contained (a,1) (x,n) /\ EX (contained (x,n)) l /\
     ALL (nonoverlapping (a,1)) l
     ==> F`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:int64`; `m:num`] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[CONTAINED_TRANS; S2N_RRS_CONT_NOT_NOV];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The blindness premise: the statement for a partition.                     *)
(* ------------------------------------------------------------------------- *)

let rrt_bn_bfh = rrt_kbf_bfh;;

let rrt_bn_wcp_seq =
 `EX (contained (seqp:int64,8)) (s2n_rio_wcp (conn:int64) (s:armstate))`;;
let rrt_bn_wcp_mac =
 `EX (contained (mac:int64,432)) (s2n_rio_wcp (conn:int64) (s:armstate))`;;

let rrt_bn_kept_tm (pcs:(int*int*bool) list) : term =
  let keptl = rand(concl(REWRITE_CONV[WORD_ADD_0]
                           (rrt_pc_kept_tm pcs `conn:int64`))) in
  rrt_bl_all_of `\r:int64#num. read (memory :> bytes r) (s':armstate) =
                               read (memory :> bytes r) (s:armstate)`
                keptl;;

let rrt_bn_stmt (pcs:(int*int*bool) list) : term =
  let vars = fst(strip_forall S2N_RRT_BLIND_F_STMT) in
  let concl_n =
   `!a:int64.
       ALL (nonoverlapping (a,1))
         (APPEND (s2n_rio_wrd (conn:int64) (s:armstate))
            (APPEND (s2n_rio_wcp conn s)
              [word_sub (stackpointer:int64) (word (sk + 130832)),
               sk + 130832;
               tlsb:int64,36; eloc:int64,4; io:int64,iol; ka:int64,kl])) /\
       (ALL (nonoverlapping (a,1)) (regions:(int64#num)list) \/
        EX (contained (a,1)) ((live:H->(int64#num)list) (h:H)))
       ==> read (memory :> bytes8 a) (s':armstate) =
           read (memory :> bytes8 a) s` in
  list_mk_forall(vars,
    mk_imp(list_mk_conj
      (map (fun i -> el i rrt_bn_bfh) (0 -- 11) @
       [rrt_bn_wcp_seq; rrt_bn_wcp_mac; rrt_bn_kept_tm pcs;
        el 13 rrt_bn_bfh]),
     concl_n));;

(* ------------------------------------------------------------------------- *)
(* The proof (the tactics of s2n_rrt_blind_lemmas.ml, with the pieces and    *)
(* the regions of W of the statement).                                       *)
(* ------------------------------------------------------------------------- *)

let rrt_bn_stage1_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:int64` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_rio_wrd; s2n_rio_wcp; s2n_fp_blko;
                              ALL_APPEND; ALL; APPEND]) THEN
  W(fun (asl,w) ->
    let conjs = filter (fun (_,th) -> is_conj(concl th)) asl in
    let apart_fixed = snd(find (fun (_,th) ->
      rrt_bl_has_const "s2n_srv_apart_fixed" (concl th)) asl) in
    MAP_EVERY ASSUME_TAC
      (List.concat (map (fun (_,th) -> rrt_bl_flatc th) conjs) @
       [MATCH_MP S2N_RRS_ZERO_APART apart_fixed])) THEN
  SUBGOAL_THEN
   `contained (word_sub (word_sub (stackpointer:int64) (word 112))
                 (word (sk + 4368 + cbw)),sk + 4368 + cbw)
      (word_sub stackpointer (word (sk + 130832)),sk + 130832)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_WIN_CONT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word 36),4)
      (word_sub stackpointer (word (sk + 130832)),sk + 130832)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word 37),1)
      (word_sub stackpointer (word (sk + 130832)),sk + 130832)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (a:int64,1)
      (word_sub (word_sub (stackpointer:int64) (word 112))
                (word (sk + 4368 + cbw)),sk + 4368 + cbw) /\
    nonoverlapping (a:int64,1) (word_sub (stackpointer:int64) (word 37),1) /\
    nonoverlapping (a:int64,1) (word_sub (stackpointer:int64) (word 36),4)`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_RRS_NOV_SUB THEN
    EXISTS_TAC `word_sub (stackpointer:int64) (word (sk + 130832))` THEN
    EXISTS_TAC `sk + 130832` THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* the byte is in the connection: in a piece that the call keeps *)

let rrt_bn_conn_tac (conn_part:thm) : tactic =
  MP_TAC (SPECL [`conn:int64`; `a:int64`] conn_part) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
  REWRITE_TAC[EX] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  (fun (asl,w) ->
    (* the case fact contained (a,1) (x,n) and the kept bytes of (x,n) *)
    let cases = filter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("contained",_),ar),_) -> ar = `(a:int64,1)`
      | _ -> false) asl in
    tryfind (fun (_,c) ->
      let reg = rand(concl c) in
      let kt = subst [reg,`r:int64#num`]
        `read (memory :> bytes r) (s':armstate) =
         read (memory :> bytes r) (s:armstate)` in
      let k = snd(find (fun (_,th) -> aconv (concl th) kt) asl) in
      ACCEPT_TAC (MATCH_MP S2N_RRS_SUB_BYTES (CONJ c k)) (asl,w)) cases);;

(* the hypothesis EX (contained x) l, after the unfolding of the list *)

let rrt_bn_is_ex (x:term) (th:thm) : bool =
  let c = concl th in
  is_comb c && is_comb (rator c) &&
  (let (h,_) = strip_comb c in is_const h && fst(dest_const h) = "EX") &&
  aconv (rand (rator c)) x;;

(* the byte is not in the connection, nor in the region of AWS-LC, nor in    *)
(* the sequence number, nor in the MAC state: apart from the frame           *)

let rrt_bn_apart_tac : tactic =
  ASM_CASES_TAC `contained (a:int64,1) (ka:int64,kl:num)` THENL
   [ASM_MESON_TAC[S2N_RRS_CONT_NOT_NOV]; ALL_TAC] THEN
  ASM_CASES_TAC `contained (a:int64,1) (seqp:int64,8)` THENL
   [FIRST_ASSUM(fun th ->
      if rrt_bn_is_ex `contained (seqp:int64,8)` th then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[EX] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
    ASM_MESON_TAC[CONTAINED_TRANS; S2N_RRS_CONT_NOT_NOV];
    ALL_TAC] THEN
  ASM_CASES_TAC `contained (a:int64,1) (mac:int64,432)` THENL
   [FIRST_ASSUM(fun th ->
      if rrt_bn_is_ex `contained (mac:int64,432)` th then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[EX] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
    ASM_MESON_TAC[CONTAINED_TRANS; S2N_RRS_CONT_NOT_NOV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (a:int64,1) (conn:int64,4280) /\
    nonoverlapping (a:int64,1) (ka:int64,kl:num) /\
    nonoverlapping (a:int64,1) (seqp:int64,8) /\
    nonoverlapping (a:int64,1) (mac:int64,432)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (fun (asl,w) ->
      let (x,n) = dest_pair (rand w) in
      (MP_TAC(SPECL [`a:int64`; x; n] S2N_RRS_NOV1) THEN
       ASM_REWRITE_TAC[]) (asl,w));
    ALL_TAC] THEN
  SUBGOAL_THEN (rrt_bl_all_of `nonoverlapping (a:int64,1)` rrt_bl_ll_tm)
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let rrt_bn_prove (pcs:(int*int*bool) list) : thm =
  let conn_part = rrt_pc_conn_part pcs in
  prove(rrt_bn_stmt pcs,
    rrt_bn_stage1_tac THEN
    ASM_CASES_TAC `contained (a:int64,1) (conn:int64,4280)` THENL
     [rrt_bn_conn_tac conn_part;
      rrt_bn_apart_tac THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
        rrt_bl_has_const "EX" (concl th))) THENL
       [SUBGOAL_THEN
         `ALL (nonoverlapping (a:int64,1))
            (s2n_hsee_carves [conn:int64,4280; cfgp:int64,552; p:int64,952]
                             (regions:(int64#num)list))` ASSUME_TAC THENL
         [MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        rrt_bl_k0g_tac;
        rrt_bl_block_tac]]);;

(* ------------------------------------------------------------------------- *)
(* The part Kn of the head invariant at the state after the call.            *)
(* ------------------------------------------------------------------------- *)

let rrt_kbn_vars0,rrt_kbn_body0 = strip_forall S2N_RIO_KBLIND_N_STMT;;
let rrt_kbn_hy,rrt_kbn_r = dest_imp rrt_kbn_body0;;
let rrt_kbn_ante,rrt_kbn_c = dest_imp rrt_kbn_r;;
let rrt_kbn_j = el 0 (snd (strip_comb rrt_kbn_c));;
let rrt_kbn_sv,rrt_kbn_jb = dest_abs rrt_kbn_j;;
let rrt_kbn_bits,rrt_kbn_concl = dest_imp rrt_kbn_jb;;

let rrt_kbn_frame_eq = REWRITE_CONV[MAP] (el 11 rrt_bn_bfh);;
let rrt_kbn_frame = rhs(concl rrt_kbn_frame_eq);;

let rrt_kbn_stmt (pcs:(int*int*bool) list) : term =
  list_mk_forall(rrt_kbn_vars0 @ [`cfgp:int64`; `p:int64`; `seqp:int64`;
                                  `mac:int64`; rrt_kbn_sv],
    mk_imp(list_mk_conj
      ([rrt_kbn_hy] @ conjuncts rrt_kbn_ante @
       map (fun i -> el i rrt_bn_bfh) [4;5;6;7;8;9] @ [rrt_kbn_frame] @
       [rrt_bn_wcp_seq; rrt_bn_wcp_mac; rrt_bn_kept_tm pcs;
        el 13 rrt_bn_bfh] @
       [rrt_kbn_bits]),
     rrt_kbn_concl));;

let rrt_kbn_prove (pcs:(int*int*bool) list) (blind:thm) : thm =
  prove(rrt_kbn_stmt pcs,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let cs = rrt_kbf_flatc (CONJUNCT2 th) in
    let get = rrt_kbf_get cs in
    let envf = rrt_kbf_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
    let cbw_le = rrt_cbw_le_of hy in
    let hrepr = get (el 0 (conjuncts rrt_kbn_ante)) in
    let pw = MP (SPECL [`regions:(int64#num)list`; `align:num`;
                        `heap_repr:H->armstate->bool`;
                        `live:H->(int64#num)list`;
                        `alloc:H->num->int64#H`; `free:H->int64->H`;
                        `h:H`; `s:armstate`] S2N_RRS_MODEL_PW)
                (CONJ (el 3 envf) hrepr) in
    let bfh = [el 0 envf; el 1 envf; el 2 envf; cbw_le] @
              map (fun i -> get (el i rrt_bn_bfh)) [4;5;6;7;8;9] @
              [pw; EQ_MP (SYM rrt_kbn_frame_eq) (get rrt_kbn_frame)] @
              [get rrt_bn_wcp_seq; get rrt_bn_wcp_mac;
               get (rrt_bn_kept_tm pcs); get (el 13 rrt_bn_bfh)] in
    let bf = MP (SPEC_ALL blind) (end_itlist CONJ bfh) in
    let kb = MP (MP (SPEC_ALL S2N_RIO_KBLIND_N) hy)
                (end_itlist CONJ (map get (conjuncts rrt_kbn_ante))) in
    let kb' = CONV_RULE (DEPTH_CONV BETA_CONV)
                (REWRITE_RULE [s2n_rio_blind] kb) in
    let j = MP (SPEC rrt_kbn_sv kb') bf in
    ACCEPT_TAC (MP j (get rrt_kbn_bits))));;

(* the family of the 25 pieces (the outcomes with the error blinding) *)

let S2N_RRT_BLIND_N25_STMT = rrt_bn_stmt rrt_pc25;;
let S2N_RRT_BLIND_N25 = rrt_bn_prove rrt_pc25;;
let S2N_RRT_KBN25_STMT = rrt_kbn_stmt rrt_pc25;;
let S2N_RRT_KBN25 = rrt_kbn_prove rrt_pc25 S2N_RRT_BLIND_N25;;

(* the family of the 20 pieces (the outcomes with an opened record) *)

let S2N_RRT_BLIND_N20_STMT = rrt_bn_stmt rrs_conn_pieces;;
let S2N_RRT_BLIND_N20 = rrt_bn_prove rrs_conn_pieces;;
let S2N_RRT_KBN20_STMT = rrt_kbn_stmt rrs_conn_pieces;;
let S2N_RRT_KBN20 = rrt_kbn_prove rrs_conn_pieces S2N_RRT_BLIND_N20;;
