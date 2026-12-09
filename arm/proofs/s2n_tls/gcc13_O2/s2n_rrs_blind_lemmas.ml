(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS PREMISE OF THE CALL OF s2n_read_full_record IN THE READ     *)
(* DRIVER s2n_handshake_read_io: the bytes of the state after the call that  *)
(* the lemmas of blindness of s2n_rio_kblind_spec.ml ask to be those of the  *)
(* state before.                                                             *)
(*                                                                           *)
(* The lemmas S2N_RIO_KBLIND_F and S2N_RIO_KBLIND_N say that a part of the   *)
(* head invariant holds at every state s' whose memory agrees with that of s *)
(* on every byte outside the regions W that the read writes (the connection  *)
(* in nine regions and the block of buffer_in, the stack window of the       *)
(* driver, the thread-local block, the location of errno, the region of the  *)
(* callbacks), except the bytes of the allocator's regions that are in no    *)
(* live block (s2n_rio_blind). S2N_RRS_BLIND_F proves that agreement for the *)
(* state after the call of the callee of the call, from its frame and the    *)
(* facts that its postcondition keeps: the pieces of the connection that     *)
(* the call does not write, the region of AWS-LC, the sequence number and    *)
(* the MAC state of the record parse, and the contents of the live blocks    *)
(* other than the connection, the configuration, the crypto parameters and   *)
(* the block of buffer_in.                                                   *)
(*                                                                           *)
(* The argument is by cases on where the byte a is: in the connection (then  *)
(* not in the nine written regions, so in one of the eleven pieces that the  *)
(* call keeps: S2N_RRS_CONN_PART); in the region of AWS-LC or the sequence   *)
(* number or the MAC state (kept); or in none of these, so apart from the    *)
(* whole frame of the callee, apart from the regions of the allocator with   *)
(* the carved blocks, or inside a live block (the configuration and the      *)
(* crypto parameters are apart from the carved regions; the other live       *)
(* blocks are kept).                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_lemmas.ml";;

let rrs_bl_has_const name t =
  can (find_term (fun u -> is_const u && fst(dest_const u) = name)) t;;

let rec rrs_bl_flatc th =
  if is_conj(concl th) then
    rrs_bl_flatc(CONJUNCT1 th) @ rrs_bl_flatc(CONJUNCT2 th)
  else [th];;

let rrs_bl_asm_of t asl = snd(find (fun (_,th) -> concl th = t) asl);;

(* ----------------------------------------------------------------------- *)
(* A byte against a region.                                                *)
(* ----------------------------------------------------------------------- *)

let S2N_RRS_NOV1 = prove
 (`!(a:int64) (x:int64) n.
     nonoverlapping (a,1) (x,n) \/ contained (a,1) (x,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; CONTAINED] THEN
  ASM_CASES_TAC
   `?i j. i < 1 /\ j < n /\
          word_add (a:int64) (word i) = word_add (x:int64) (word j)` THENL
   [DISJ2_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `i':num` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC) o check (fun th -> is_exists(concl th))) THEN
    SUBGOAL_THEN `i = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `i' = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
    DISJ1_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RRS_CONT_NOT_NOV = prove
 (`!(a:int64) (x:int64) n.
     contained (a,1) (x,n) ==> ~nonoverlapping (a,1) (x,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; CONTAINED] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`0`; `j:num`] THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 1`]);;

(* a byte inside a region whose bytes are kept is kept *)

let S2N_RRS_SUB_BYTES = prove
 (`!(a:int64) (x:int64) n (s:armstate) (s':armstate).
     contained (a,1) (x,n) /\
     read (memory :> bytes(x,n)) s' = read (memory :> bytes(x,n)) s
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED; READ_MEMORY_BYTES_EQ_BYTES8] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> is_exists t)) (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
                check (fun th -> is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     can (find_term (fun t -> t = `word 0:int64`)) (concl th))) THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let S2N_RRS_CONT_OFF = prove
 (`!(c:int64) j off len.
     off <= j /\ j < off + len
     ==> contained (word_add c (word j),1) (word_add c (word off),len)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `j - off` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `off + (j - off) = j` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ASM_REWRITE_TAC[ADD_0]);;

let S2N_RRS_B8 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read]);;

(* ----------------------------------------------------------------------- *)
(* The connection in pieces: eleven that the call keeps and nine that      *)
(* it writes, consecutive.                                                 *)
(* ----------------------------------------------------------------------- *)

(* offset, length, kept by the read: the connection is the 20 consecutive    *)
(* pieces, 11 that the callee keeps and 9 that the read writes               *)

let rrs_conn_pieces =
 [0,576,true; 576,8,true; 584,8,true; 592,1032,true; 1624,5,false;
  1629,27,true; 1656,12,false; 1668,4,true; 1672,24,false; 1696,16,false;
  1712,40,false; 1752,40,true; 1792,4,false; 1796,300,true; 2096,8,false;
  2104,16,true; 2120,4,false; 2124,1461,true; 3585,2,false; 3587,693,true];;

let rrs_conn_piece_tm (c:term) (off:int) (len:int) : term =
  mk_pair(mk_comb(mk_comb(`word_add:int64->int64->int64`,c),
                  mk_comb(`word:num->int64`,mk_small_numeral off)),
          mk_small_numeral len);;

let rrs_pieces_tm (c:term) =
  mk_list(map (fun (of0,l,_) -> rrs_conn_piece_tm c of0 l) rrs_conn_pieces,
          `:int64#num`);;
let rrs_kept_tm (c:term) =
  mk_list(map (fun (of0,l,_) -> rrs_conn_piece_tm c of0 l)
              (filter (fun (_,_,k) -> k) rrs_conn_pieces), `:int64#num`);;
let rrs_written_tm (c:term) =
  mk_list(map (fun (of0,l,_) -> rrs_conn_piece_tm c of0 l)
              (filter (fun (_,_,k) -> not k) rrs_conn_pieces), `:int64#num`);;

(* a byte of the connection is in one of the pieces *)

let S2N_RRS_EX_PIECE = prove
 (mk_forall(`c:int64`,mk_forall(`j:num`,
   mk_imp(`j < 4280`,
     mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
        `contained (word_add (c:int64) (word j),1)`),
       rrs_pieces_tm `c:int64`)))),
  REPEAT STRIP_TAC THEN REWRITE_TAC[EX] THEN
  (let n = length rrs_conn_pieces in
  let offs = Array.of_list (map (fun (of0,_,_) -> of0) rrs_conn_pieces) in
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

let S2N_RRS_CONN_PART0 = prove
 (mk_forall(`c:int64`,mk_forall(`a:int64`,
   mk_imp(mk_conj(`contained (a:int64,1) (c:int64,4280)`,
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                      `nonoverlapping (a:int64,1)`),
              rrs_written_tm `c:int64`)),
     mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                     `contained (a:int64,1)`),
             rrs_kept_tm `c:int64`)))),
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
                        DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC])]);;

let S2N_RRS_CONN_PART = REWRITE_RULE[WORD_ADD_0] S2N_RRS_CONN_PART0;;

(* ----------------------------------------------------------------------- *)
(* The block of a pointer is unique among blocks with distinct pointers.   *)
(* ----------------------------------------------------------------------- *)

let S2N_RRS_PAIRWISE_UNIQ = prove
 (`!(l:(int64#num)list).
     PAIRWISE (\(x:int64,m:num) (y:int64,n:num). ~(x = y)) l
     ==> !x m y n. MEM (x,m) l /\ MEM (y,n) l /\ x = y ==> m = n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`hx:int64`; `hm:num`] THEN
  REWRITE_TAC[PAIR_EQ; FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:int64`; `m:num`; `y:int64`; `n:num`] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM; FORALL_PAIR_THM]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The blindness premise: the statement.                                     *)
(* ------------------------------------------------------------------------- *)

(* the regions that the frame of the callee changes (besides those of the   *)
(* allocator: the window of the callee below the frame of the driver, the   *)
(* thread-local block, the connection, the sequence number and the MAC       *)
(* state of the record parse, the region of AWS-LC, the callbacks' region,   *)
(* the location of errno, the flag isSSLv2)                                  *)

let rrs_bl_ll_tm =
 `[word_sub (word_sub (stackpointer:int64) (word 112))
        (word (sk + 4368 + cbw)),sk + 4368 + cbw;
   tlsb:int64,36; conn:int64,4280; seqp:int64,8; mac:int64,432;
   ka:int64,kl; io:int64,iol; eloc:int64,4;
   word_sub stackpointer (word 36),4]`;;

(* the regions that the callee keeps: eleven pieces of the connection, the  *)
(* region of AWS-LC, the sequence number and the MAC state                   *)

let rrs_bl_keptl_tm =
  let tm = mk_list(map (fun (off,len,_) ->
                         rrs_conn_piece_tm `conn:int64` off len)
                       (filter (fun (_,_,k) -> k) rrs_conn_pieces) @
                   [`ka:int64,kl:num`; `seqp:int64,8`; `mac:int64,432`],
                   `:int64#num`) in
  rand(concl(REWRITE_CONV[WORD_ADD_0] tm));;

let rrs_bl_bl_tm = `[conn:int64,4280; cfgp:int64,552; p:int64,952]`;;

let rrs_bl_r2_tm =
 `s2n_hsee_carves [conn:int64,4280; cfgp:int64,552; p:int64,952]
                  (regions:(int64#num)list)`;;

let rrs_bl_all_of (pred:term) (l:term) : term =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,pred),l);;

let S2N_RRS_BLIND_F_STMT =
  list_mk_forall([`pc:num`; `conn:int64`; `stackpointer:int64`; `sk:num`;
     `cbw:num`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
     `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
     `regions:(int64#num)list`; `live:H->(int64#num)list`; `h:H`;
     `cfgp:int64`; `p:int64`; `seqp:int64`; `mac:int64`; `s:armstate`;
     `s':armstate`],
   mk_imp(list_mk_conj
    [`s2n_srv_apart_stack pc sk 130832 stackpointer tlsb ea el ka kl blocked
        io iol eloc regions`;
     `s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions`;
     `sk + 130832 <= val (stackpointer:int64)`;
     `(256 <= cbw /\ cbw <= 120000)`;
     `s2n_hsee_carves_ok [conn:int64,4280; cfgp:int64,552; p:int64,952]`;
     `contained (seqp:int64,8) (p:int64,952)`;
     `contained (mac:int64,432) (p:int64,952)`;
     `MEM (conn:int64,4280) ((live:H->(int64#num)list) (h:H))`;
     `MEM (cfgp:int64,552) ((live:H->(int64#num)list) (h:H))`;
     `MEM (p:int64,952) ((live:H->(int64#num)list) (h:H))`;
     `PAIRWISE (\(x:int64,m:num) (y:int64,n:num). ~(x = y))
        ((live:H->(int64#num)list) (h:H))`;
     subst [rrs_bl_ll_tm,`LL:(int64#num)list`]
       `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
         (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) LL)) ,,
         MAYCHANGE (MAP (\r. memory :> bytes r)
           (s2n_hsee_carves [conn:int64,4280; cfgp:int64,552; p:int64,952]
                            (regions:(int64#num)list))))
        (s:armstate) (s':armstate)`;
     rrs_bl_all_of `\r:int64#num. read (memory :> bytes r) (s':armstate) =
                                  read (memory :> bytes r) (s:armstate)`
                   rrs_bl_keptl_tm;
     `ALL (\blk:int64#num. read (memory :> bytes blk) (s':armstate) =
                           read (memory :> bytes blk) (s:armstate))
        (FILTER (\b. ~(b = (read (memory :> bytes64
                              (word_add conn (word 1672))) s,
                            val(read (memory :> bytes32
                              (word_add conn (word 1684))) s))))
           (s2n_hsee_carves_live (live:H->(int64#num)list)
              [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H)))`],
    `!a:int64.
       ALL (nonoverlapping (a,1))
         (APPEND (s2n_rio_wrd conn s)
            [word_sub (stackpointer:int64) (word (sk + 130832)),sk + 130832;
             tlsb,36; eloc,4; io,iol]) /\
       (ALL (nonoverlapping (a,1)) regions \/
        EX (contained (a,1)) ((live:H->(int64#num)list) (h:H)))
       ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`));;

let () = if frees S2N_RRS_BLIND_F_STMT <> [] then
  failwith "S2N_RRS_BLIND_F_STMT has frees";;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

(* the byte is unchanged when it is apart from the frame of the callee and   *)
(* from the carved regions of the allocator                                  *)

let rrs_bl_k0g_tac : tactic = W(fun (asl,w) ->
  let ll_th = rrs_bl_asm_of
    (rrs_bl_all_of `nonoverlapping (a:int64,1)` rrs_bl_ll_tm) asl in
  let r2_th = rrs_bl_asm_of
    (rrs_bl_all_of `nonoverlapping (a:int64,1)` rrs_bl_r2_tm) asl in
  let frame = snd(find (fun (_,th) ->
    rrs_bl_has_const "MAYCHANGE" (concl th)) asl) in
  let k0 = MP (ISPECL [`a:int64`; `1`; rrs_bl_ll_tm; rrs_bl_r2_tm]
                      S2N_RRS_K0G) (CONJ ll_th r2_th) in
  let kept = MP (SPECL [`s:armstate`; `s':armstate`] k0) frame in
  REWRITE_TAC[S2N_RRS_B8; kept]);;

(* the byte is inside a carved block: apart from the carved regions *)

let rrs_bl_carved_tac (blk:term) (len:int) : tactic =
  SUBGOAL_THEN
   (rrs_bl_all_of
     (mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
              mk_pair(blk,mk_small_numeral len)))
     rrs_bl_r2_tm) ASSUME_TAC THENL
   [MP_TAC(SPECL [rrs_bl_bl_tm; `regions:(int64#num)list`; blk;
                  mk_small_numeral len] S2N_HSEE_CARVES_BLOCK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MEM; PAIR_EQ]; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (a:int64,1))
      (s2n_hsee_carves [conn:int64,4280; cfgp:int64,552; p:int64,952]
                       (regions:(int64#num)list))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_ALL_SUB THEN
    MAP_EVERY EXISTS_TAC [blk; mk_small_numeral len] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  rrs_bl_k0g_tac;;

(* the facts of the byte a: the written regions, the window *)

let rrs_bl_stage1_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:int64` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_rio_wrd; ALL_APPEND; ALL; APPEND]) THEN
  W(fun (asl,w) ->
    let conjs = filter (fun (_,th) -> is_conj(concl th)) asl in
    let apart_fixed = snd(find (fun (_,th) ->
      rrs_bl_has_const "s2n_srv_apart_fixed" (concl th)) asl) in
    MAP_EVERY ASSUME_TAC
      (List.concat (map (fun (_,th) -> rrs_bl_flatc th) conjs) @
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
   `nonoverlapping (a:int64,1)
      (word_sub (word_sub (stackpointer:int64) (word 112))
                (word (sk + 4368 + cbw)),sk + 4368 + cbw) /\
    nonoverlapping (a:int64,1) (word_sub (stackpointer:int64) (word 36),4)`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_RRS_NOV_SUB THEN
    EXISTS_TAC `word_sub (stackpointer:int64) (word (sk + 130832))` THEN
    EXISTS_TAC `sk + 130832` THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* the byte is in the connection: in a piece that the call keeps *)

let rrs_bl_conn_tac : tactic =
  MP_TAC (SPECL [`conn:int64`; `a:int64`] S2N_RRS_CONN_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
  REWRITE_TAC[EX] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  ASM_MESON_TAC[S2N_RRS_SUB_BYTES];;

(* the byte is not in the connection, nor in the region of AWS-LC, nor in    *)
(* the sequence number, nor in the MAC state: apart from the frame           *)

let rrs_bl_apart_tac : tactic =
  ASM_CASES_TAC `contained (a:int64,1) (ka:int64,kl:num)` THENL
   [ASM_MESON_TAC[S2N_RRS_SUB_BYTES]; ALL_TAC] THEN
  ASM_CASES_TAC `contained (a:int64,1) (seqp:int64,8)` THENL
   [ASM_MESON_TAC[S2N_RRS_SUB_BYTES]; ALL_TAC] THEN
  ASM_CASES_TAC `contained (a:int64,1) (mac:int64,432)` THENL
   [ASM_MESON_TAC[S2N_RRS_SUB_BYTES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (a:int64,1) (conn:int64,4280) /\
    nonoverlapping (a:int64,1) (ka:int64,kl:num) /\
    nonoverlapping (a:int64,1) (seqp:int64,8) /\
    nonoverlapping (a:int64,1) (mac:int64,432)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_MESON_TAC[S2N_RRS_NOV1]; ALL_TAC] THEN
  SUBGOAL_THEN (rrs_bl_all_of `nonoverlapping (a:int64,1)` rrs_bl_ll_tm)
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* the byte is inside a live block that is not carved: it is kept *)

let rrs_bl_live_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if concl th = `~MEM (b:int64,bn:num)
                    [conn:int64,4280; cfgp:int64,552; p:int64,952]`
    then ASSUME_TAC (REWRITE_RULE[MEM; PAIR_EQ] th) else NO_TAC) THEN
  W(fun (asl,w) ->
    let pw = snd(find (fun (_,th) ->
      rrs_bl_has_const "PAIRWISE" (concl th)) asl) in
    ASSUME_TAC (MP (SPEC `(live:H->(int64#num)list) (h:H)`
                         S2N_RRS_PAIRWISE_UNIQ) pw)) THEN
  SUBGOAL_THEN
   `MEM (b:int64,bn:num)
      (s2n_hsee_carves_live (live:H->(int64#num)list)
         [conn:int64,4280; cfgp:int64,552; p:int64,952] (h:H))`
   ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; FST; MEM] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((b:int64,bn:num) =
      (read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
            (s:armstate),
       val(read (memory :> bytes32 (word_add conn (word 1684))) s)))`
   ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC) THEN REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    ASM_MESON_TAC[S2N_RRS_CONT_NOT_NOV]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if rrs_bl_has_const "FILTER" (concl th) &&
       rrs_bl_has_const "ALL" (concl th)
    then ASSUME_TAC (REWRITE_RULE[GSYM ALL_MEM] th) else NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(b:int64,bn:num)` o check (fun th ->
    is_forall(concl th) && rrs_bl_has_const "FILTER" (concl th))) THEN
  REWRITE_TAC[MEM_FILTER] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_MESON_TAC[S2N_RRS_SUB_BYTES];;

(* the byte is inside a live block *)

let rrs_bl_block_tac : tactic =
  FIRST_X_ASSUM(MP_TAC o
                check (fun th -> rrs_bl_has_const "EX" (concl th))) THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int64` (X_CHOOSE_THEN `bn:num`
    STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `MEM (b:int64,bn:num) [conn:int64,4280; cfgp:int64,552;
                                      p:int64,952]` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `MEM (b:int64,bn:num)
                    [conn:int64,4280; cfgp:int64,552; p:int64,952]`)) THEN
    REWRITE_TAC[MEM; PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
     [ASM_MESON_TAC[];
      rrs_bl_carved_tac `cfgp:int64` 552;
      rrs_bl_carved_tac `p:int64` 952];
    rrs_bl_live_tac];;

let S2N_RRS_BLIND_F = prove(S2N_RRS_BLIND_F_STMT,
  rrs_bl_stage1_tac THEN
  ASM_CASES_TAC `contained (a:int64,1) (conn:int64,4280)` THENL
   [rrs_bl_conn_tac;
    rrs_bl_apart_tac THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
      rrs_bl_has_const "EX" (concl th))) THENL
     [SUBGOAL_THEN
       `ALL (nonoverlapping (a:int64,1))
          (s2n_hsee_carves [conn:int64,4280; cfgp:int64,552; p:int64,952]
                           (regions:(int64#num)list))` ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      rrs_bl_k0g_tac;
      rrs_bl_block_tac]]);;
