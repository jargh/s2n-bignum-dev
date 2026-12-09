(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the blindness premise of     *)
(* the outcomes that fail or block (the statement of s2n_rrs_blind_lemmas.ml *)
(* for the frame of the heap-aware callee T2).                               *)
(*                                                                           *)
(* The lemma S2N_RIO_KBLIND_F of s2n_rio_kblind_spec.ml says that a part of  *)
(* the head invariant holds at every state s' whose memory agrees with that  *)
(* of s on every byte outside the regions W that the read writes (nine       *)
(* regions of the connection, the stack window of the driver, the            *)
(* thread-local block, the location of errno, the region of the callbacks), *)
(* except the bytes of the allocator's regions that are in no live block.    *)
(* S2N_RRT_BLIND_F proves that agreement for the state after the call of T2, *)
(* from its frame and the facts that its postcondition keeps: the eleven     *)
(* pieces of the connection that the read does not write, the region of      *)
(* AWS-LC, the sequence number and the MAC state of the record parse, and    *)
(* the contents of the live blocks other than the connection, the            *)
(* configuration, the crypto parameters and the block of buffer_in. The      *)
(* argument is by cases on where the byte a is (as in s2n_rrs_blind_         *)
(* lemmas.ml, whose lemmas about the pieces it uses).                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_frame_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_blind_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_helpers.ml";;

let rrt_bl_has_const = rrt_pq_has_const;;
let rrt_bl_flatc = rrt_pq_flatc;;
let rrt_bl_asm_of = rrt_pq_asm_of;;

(* ------------------------------------------------------------------------- *)
(* The blindness premise: the statement.                                     *)
(* ------------------------------------------------------------------------- *)

(* the regions that the frame of the callee changes (besides those of the   *)
(* allocator: the window of the callee below the frame of the driver, the   *)
(* thread-local block, the connection, the sequence number and the MAC       *)
(* state of the record parse, the region of AWS-LC, the callbacks' region,   *)
(* the location of errno, the flag isSSLv2)                                  *)

let rrt_bl_ll_tm =
 `[word_sub (word_sub (stackpointer:int64) (word 112))
        (word (sk + 4368 + cbw)),sk + 4368 + cbw;
   tlsb:int64,36; conn:int64,4280; seqp:int64,8; mac:int64,432;
   ka:int64,kl; io:int64,iol; eloc:int64,4;
   word_sub stackpointer (word 37),1;
   word_sub stackpointer (word 36),4]`;;

(* the regions that the callee keeps: eleven pieces of the connection, the  *)
(* region of AWS-LC, the sequence number and the MAC state                   *)

let rrt_bl_keptl_tm =
  let tm = mk_list(map (fun (off,len,_) ->
                         rrs_conn_piece_tm `conn:int64` off len)
                       (filter (fun (_,_,k) -> k) rrs_conn_pieces) @
                   [`ka:int64,kl:num`; `seqp:int64,8`; `mac:int64,432`],
                   `:int64#num`) in
  rand(concl(REWRITE_CONV[WORD_ADD_0] tm));;

let rrt_bl_bl_tm = `[conn:int64,4280; cfgp:int64,552; p:int64,952]`;;

let rrt_bl_r2_tm =
 `s2n_hsee_carves [conn:int64,4280; cfgp:int64,552; p:int64,952]
                  (regions:(int64#num)list)`;;

let rrt_bl_all_of (pred:term) (l:term) : term =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,pred),l);;

let S2N_RRT_BLIND_F_STMT =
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
     subst [rrt_bl_ll_tm,`LL:(int64#num)list`]
       `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) LL) ,,
         MAYCHANGE (MAP (\r. memory :> bytes r)
           (s2n_hsee_carves [conn:int64,4280; cfgp:int64,552; p:int64,952]
                            (regions:(int64#num)list))))
        (s:armstate) (s':armstate)`;
     rrt_bl_all_of `\r:int64#num. read (memory :> bytes r) (s':armstate) =
                                  read (memory :> bytes r) (s:armstate)`
                   rrt_bl_keptl_tm;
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

let () = if frees S2N_RRT_BLIND_F_STMT <> [] then
  failwith "S2N_RRT_BLIND_F_STMT has frees";;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

(* the byte is unchanged when it is apart from the frame of the callee and   *)
(* from the carved regions of the allocator                                  *)

let rrt_bl_k0g_tac : tactic = W(fun (asl,w) ->
  let ll_th = rrt_bl_asm_of
    (rrt_bl_all_of `nonoverlapping (a:int64,1)` rrt_bl_ll_tm) asl in
  let r2_th = rrt_bl_asm_of
    (rrt_bl_all_of `nonoverlapping (a:int64,1)` rrt_bl_r2_tm) asl in
  let frame = snd(find (fun (_,th) ->
    rrt_bl_has_const "MAYCHANGE" (concl th)) asl) in
  let k0 = MP (ISPECL [`a:int64`; `1`; rrt_bl_ll_tm; rrt_bl_r2_tm]
                      S2N_RRT_K0G) (CONJ ll_th r2_th) in
  let kept = MP (SPECL [`s:armstate`; `s':armstate`] k0) frame in
  REWRITE_TAC[S2N_RRS_B8; kept]);;

(* the byte is inside a carved block: apart from the carved regions *)

let rrt_bl_carved_tac (blk:term) (len:int) : tactic =
  SUBGOAL_THEN
   (rrt_bl_all_of
     (mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
              mk_pair(blk,mk_small_numeral len)))
     rrt_bl_r2_tm) ASSUME_TAC THENL
   [MP_TAC(SPECL [rrt_bl_bl_tm; `regions:(int64#num)list`; blk;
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
  rrt_bl_k0g_tac;;

(* the facts of the byte a: the written regions, the window *)

let rrt_bl_stage1_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:int64` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_rio_wrd; ALL_APPEND; ALL; APPEND]) THEN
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

let rrt_bl_conn_tac : tactic =
  MP_TAC (SPECL [`conn:int64`; `a:int64`] S2N_RRS_CONN_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
  REWRITE_TAC[EX] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  ASM_MESON_TAC[S2N_RRS_SUB_BYTES];;

(* the byte is not in the connection, nor in the region of AWS-LC, nor in    *)
(* the sequence number, nor in the MAC state: apart from the frame           *)

let rrt_bl_apart_tac : tactic =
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
  SUBGOAL_THEN (rrt_bl_all_of `nonoverlapping (a:int64,1)` rrt_bl_ll_tm)
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* the byte is inside a live block that is not carved: it is kept *)

let rrt_bl_live_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if concl th = `~MEM (b:int64,bn:num)
                    [conn:int64,4280; cfgp:int64,552; p:int64,952]`
    then ASSUME_TAC (REWRITE_RULE[MEM; PAIR_EQ] th) else NO_TAC) THEN
  W(fun (asl,w) ->
    let pw = snd(find (fun (_,th) ->
      rrt_bl_has_const "PAIRWISE" (concl th)) asl) in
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
    if rrt_bl_has_const "FILTER" (concl th) &&
       rrt_bl_has_const "ALL" (concl th)
    then ASSUME_TAC (REWRITE_RULE[GSYM ALL_MEM] th) else NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(b:int64,bn:num)` o check (fun th ->
    is_forall(concl th) && rrt_bl_has_const "FILTER" (concl th))) THEN
  REWRITE_TAC[MEM_FILTER] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_MESON_TAC[S2N_RRS_SUB_BYTES];;

(* the byte is inside a live block *)

let rrt_bl_block_tac : tactic =
  FIRST_X_ASSUM(MP_TAC o
                check (fun th -> rrt_bl_has_const "EX" (concl th))) THEN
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
      rrt_bl_carved_tac `cfgp:int64` 552;
      rrt_bl_carved_tac `p:int64` 952];
    rrt_bl_live_tac];;

let S2N_RRT_BLIND_F = prove(S2N_RRT_BLIND_F_STMT,
  rrt_bl_stage1_tac THEN
  ASM_CASES_TAC `contained (a:int64,1) (conn:int64,4280)` THENL
   [rrt_bl_conn_tac;
    rrt_bl_apart_tac THEN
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
