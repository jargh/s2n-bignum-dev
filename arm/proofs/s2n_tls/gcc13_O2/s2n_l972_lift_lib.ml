(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TACTICS OF THE LIFTS OF THE TAIL L972 OF THE WRITE PASS OF            *)
(* s2n_negotiate_impl FOR A MESSAGE OF THE SERVER THAT IS NOT A SERVERHELLO  *)
(* (the cases A0 and A1 of s2n_l972_cases.ml; the files s2n_l972_a0_lift.ml  *)
(* and s2n_l972_a1_lift.ml use them).                                        *)
(*                                                                           *)
(* The glue theorem (s2n_l972_glue_spec.ml) says what the six calls of the   *)
(* tail do for the facts of the state that it has as hypotheses; a lift      *)
(* instantiates it at the ghost values of the entry state and proves two     *)
(* goals: the hypotheses of the glue from the invariant at the entry (the    *)
(* ENTRY goal), and the invariant and the frame of the label lemma from the  *)
(* postcondition and the frame of the glue (the goal AFTER the call). This   *)
(* file has the tactics of both, built on those of the lift of s2n_finish_   *)
(* read (s2n_hsl_finish_read_entry.ml, _after.ml):                           *)
(*                                                                           *)
(*  - the carving of the six blocks of the connection, of the hashes, of the *)
(*    secure parameters, of the configuration and of the blobs of            *)
(*    handshake.io and out from the model of the allocator, and the          *)
(*    closers of the disjointness of regions that the hypotheses of the glue *)
(*    and the frame need (containers of a region, the blocks of the          *)
(*    connection, the stack window, the regions of the image);               *)
(*  - the facts of the invariant at the entry: the position in the tables    *)
(*    and the kind of the message (s2n_l972_abs.ml), the fields of the       *)
(*    connection, the stuffers, the trace with the message appended;         *)
(*  - the exits of the glue: the error exits (the failed step of the         *)
(*    abstract machine), the exit of the loop (registers, heap, the          *)
(*    position fields, the measure);                                         *)
(*  - the invariant of the absorbed message at the final state: the facts of *)
(*    the kept parts (the blindness lemmas), the fields and the position,    *)
(*    the transcript hashes, the stuffers out and handshake.io, the          *)
(*    records of the layer below, the secrets and keys that the tail leaves  *)
(*    as they are, and the dispatcher of the atoms of the invariant.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_entry.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_after.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_cases.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_glue_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972k_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_abs.ml";;

(* the progress of the lift is not printed: a name for each stage *)
let l972_named (name:string) (tac:tactic) : tactic = tac;;

(* ---- l972_a0_defs_part1.ml ---- *)
(* a trace that ends with a message of the server has items to write *)
let S2N_L972_ITEMS_NE = prove
 (`!(tr:tls_ev list) b d (m:byte list).
     ~(m = []) ==> ~(tls_items b d (APPEND tr [EvMsg F m]) = [])`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[APPEND; tls_items; tls_flush] THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL; APPEND_EQ_NIL] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL; APPEND_EQ_NIL];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun ih -> ASSUME_TAC(GENL [`b':bool`; `d':byte list`]
      (MP (SPECL [`b':bool`; `d':byte list`; `m:byte list`] ih)
          (ASSUME `~(m:byte list = [])`)))) THEN
    STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    REWRITE_TAC[APPEND; tls_items] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; tls_flush]]);;

let S2N_L972_RO_OK_NE = prove
 (`!(items:tls_item list) (ro:tls_rec list).
     ~(items = []) /\ tls_ro_ok F items ro ==> ~(ro = [])`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `items:tls_item list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_item` (cases "tls_item")) THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` list_CASES) THEN
  REWRITE_TAC[tls_ro_ok; NOT_CONS_NIL]);;

let S2N_L972_RO_NE = prove
 (`!(tr:tls_ev list) (m:byte list) (ro:tls_rec list).
     ~(m = []) /\ tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F m])) ro
     ==> ~(ro = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_L972_RO_OK_NE THEN
  EXISTS_TAC `tls_items T [] (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])`
    THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_L972_ITEMS_NE THEN ASM_REWRITE_TAC[]);;

let S2N_L972_WIRE_NE = prove
 (`!P (tr:tls_ev list) ss (ro:tls_rec list).
     ~(ro = []) ==> ~(tls_srv_wire P tr ss ro = [])`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_srv_wire; tls_wire_out] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[tls_protect; tls_plain; tls_record; APPEND; NOT_CONS_NIL]);;

let S2N_L972_VAL2 = prove
 (`!sm:int32. sm = word 2 ==> val sm = 2`,
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_L972_A0_HD = prove
 (`!m:byte list. (HD m = tls_msg_encrypted_extensions \/ HD m =
   tls_msg_certificate \/
                  HD m = tls_msg_certificate_verify)
        ==> ~(HD m = tls_msg_server_hello) /\ ~(HD m = tls_msg_finished) /\
            ~(HD m = tls_msg_client_hello)`,
  GEN_TAC THEN
  REWRITE_TAC[tls_msg_encrypted_extensions; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_server_hello;
              tls_msg_finished; tls_msg_client_hello] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_L972_STYPE0 = prove
 (`!x eds. (x = 16 \/ x = 2 \/ x = 17)
           ==> 0 = s2n_tsu_stype_gcc13_O2 x eds /\ ~(x = CLIENT_FINISHED)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV);;


let S2N_L972_MSGS_NE = prove
 (`!(tr:tls_ev list) (m:byte list).
     ~(tls_ev_msgs (APPEND tr [EvMsg F m]) = [])`,
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; APPEND_EQ_NIL; NOT_CONS_NIL]);;
let S2N_L972_MSGS_NE2 = prove
 (`!(tr:tls_ev list) (m:byte list).
     ~(APPEND (tls_ev_msgs tr) (tls_ev_msgs [EvMsg F m]) = [])`,
  REWRITE_TAC[tls_ev_msgs; APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_L972_CH_NE = prove
 (`!tr (m:byte list).
     ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
         (tls_ev_msgs tr) = [])
     ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
             (tls_ev_msgs (APPEND tr [EvMsg F m])) = [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; FILTER_APPEND; FILTER] THEN
  REWRITE_TAC[APPEND_EQ_NIL] THEN MESON_TAC[]);;


let S2N_L972_BIT8 = prove
 (`!(conn:int64) s.
     bit 0 (read (memory :> bytes8 (word_add conn (word 1))) s) <=>
     bit 8 (read (memory :> bytes32 conn) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `read (bytes(word_add conn (word 1),1)) (read memory s) =
                (read (bytes(conn,4)) (read memory s) DIV 2 EXP 8) MOD 2 EXP 8`
    SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_DIV;
                READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[ODD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_1] THEN
  SPEC_TAC(`read (bytes(conn:int64,4)) (read memory (s:armstate)) DIV 256`,
           `z:num`) THEN
  GEN_TAC THEN
  SUBGOAL_THEN `(z MOD 256) MOD 2 = z MOD 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`z:num`; `2`; `8`; `1`] MOD_MOD_EXP_MIN) THEN
    REWRITE_TAC[MIN] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[]]);;

let S2N_L972_KEYS0 = prove
 (`!x early md. (x = 16 \/ x = 2 \/ x = 17)
      ==> s2n_server_key_schedule_keys_gcc13_O2 x early md = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_server_key_schedule_keys_gcc13_O2] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_L972_MT_NE = prove
 (`!x:num. (x = 16 \/ x = 2 \/ x = 17)
      ==> ~(x = 0) /\ ~(x = 1) /\ ~(x = 11) /\ ~(x = 13) /\ ~(x = 14) /\
          ~(x = 15) /\ ~(x = 18) /\ ~(x = 19)`,
  GEN_TAC THEN ARITH_TAC);;


(* ---- lift1_defs.ml ---- *)
(* the carve lemma for the six blocks of the tail: the five blocks of     *)
(* S2N_HFR_CARVE and the blob of out                                       *)
let l972_blk_sizes = hfr_blk_sizes @ [`osz:num`];;
let l972_blk_ptrs = hfr_blk_ptrs @ [`obdata:int64`];;
let l972_blk_list6 =
  mk_list(map2 (fun p n -> mk_pair(p,n)) l972_blk_ptrs l972_blk_sizes,
          `:int64#num`);;

let S2N_L972_CARVE_STMT =
  let vs,body = strip_forall S2N_HFR_CARVE_STMT in
  let ant,conc = dest_imp body in
  let sub = subst [l972_blk_list6, hfr_blk_list] in
  let n = length vs in
  let v1,v2 = chop_list (n - 2) vs in
  let vs' = v1 @ [`obdata:int64`; `osz:num`] @ v2 in
  let pwc = `PAIRWISE:(int64#num->int64#num->bool)->(int64#num)list->bool` in
  let pw = mk_comb(mk_comb(pwc,
    `nonoverlapping:int64#num->int64#num->bool`), l972_blk_list6) in
  let ant' = mk_conj(mk_conj(mk_conj(sub ant,
    `MEM (obdata:int64,osz:num) ((live:H->(int64#num)list) h)`),
    `22 <= osz`), pw) in
  let cs = conjuncts (sub conc) in
  let carved = sub (list_mk_icomb "s2n_hsee_carves"
    [hfr_blk_list; `regions:(int64#num)list`]) in
  let mkall = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `nonoverlapping (obdata:int64,osz:num)`), carved) in
  let ex6 = `EX (contained (obdata:int64,osz:num)) (regions:(int64#num)list)`
    in
  let c1,c2 = chop_list 14 cs in
  let cs' = c1 @ [mkall] @ c2 @ [ex6] in
  list_mk_forall(vs', mk_imp(ant', list_mk_conj cs'));;

let S2N_L972_NOV_NE = prove
 (`!c cn b bn. 0 < cn /\ 0 < bn /\ nonoverlapping (c:int64,cn) (b,bn)
               ==> ~(c = b)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `nonoverlapping (b:int64,cn) (b,bn)` THEN
  REWRITE_TAC[nonoverlapping; NONOVERLAPPING_MODULO_REFL] THEN
  ASM_ARITH_TAC);;

let l972_carve_env =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`];;

let l972_carve_pairs =
  let rec pairs l = match l with
      [] -> []
    | x::t -> map (fun y -> (x,y)) t @ pairs t in
  pairs (zip l972_blk_ptrs l972_blk_sizes);;

let l972_blk_nov (b,bn) =
  MP_TAC(SPECL [l972_blk_list6; `regions:(int64#num)list`; b; bn]
          S2N_HSEE_CARVES_BLOCK) THEN ASM_REWRITE_TAC[MEM; PAIR_EQ];;

let S2N_L972_CARVE_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the facts of each live block *)
  MAP_EVERY (fun (b,bn) ->
    MP_TAC(SPECL (l972_carve_env @ [`h:H`; `s:armstate`; b; bn])
                 ALLOC_IB_LIVE_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC) (zip l972_blk_ptrs l972_blk_sizes) THEN
  (* the blocks are apart (hypothesis), hence different *)
  (FIRST_X_ASSUM(fun th ->
     if hfr_is_app "PAIRWISE" (concl th) then
       MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[PAIRWISE; ALL] th))
     else NO_TAC)) THEN
  MAP_EVERY (fun ((c,cn),(b,bn)) ->
    MP_TAC(SPECL [c; cn; b; bn] S2N_L972_NOV_NE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = mk_neg(mk_eq(c,b)) then
        ASSUME_TAC(MATCH_MP S2N_HFR_NE_SYM th) else NO_TAC)) l972_carve_pairs
          THEN
  SUBGOAL_THEN
   (subst [l972_blk_list6,`bl:(int64#num)list`] `s2n_hsee_carves_ok bl`)
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsee_carves_ok; FST; SND] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [l972_blk_list6,`bl:(int64#num)list`]
      `ALL (nonoverlapping (ea:int64,el:num)) bl`)
  ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL ([l972_blk_list6; `f:int64`; `g:int64`; `ea:int64`; `el:num`;
                 `ev:num`; `sk:num`; `regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`])
         S2N_HSEE_CARVES_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   ([ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_MALLOC_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FREE_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972_blk_list6; `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `h:H`; `s:armstate`]
            S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ALL]];
    MP_TAC(SPECL [l972_blk_list6; `regions:(int64#num)list`]
            S2N_HSEE_CARVES_ALL_EX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `a:int64`; `l:num`]
            S2N_HFR_EX_BOUND) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972_blk_list6; `regions:(int64#num)list`; `word 0:int64`;
                  `1`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972_blk_list6; `regions:(int64#num)list`; `ea:int64`;
                  `el:num`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[]] @
    map l972_blk_nov (zip l972_blk_ptrs l972_blk_sizes) @
   [REWRITE_TAC[PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[PAIRWISE; ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[]] @
    [REWRITE_TAC[GSYM VAL_EQ_0] THEN
     FIRST_ASSUM(MP_TAC o check (fun th ->
       concl th = `0 < val (config:int64)`)) THEN ARITH_TAC] @
    map (fun _ -> ASM_REWRITE_TAC[]) (1--7));;

let S2N_L972_CARVE = prove(S2N_L972_CARVE_STMT, S2N_L972_CARVE_TAC);;

let l972_intro_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPEC `gS:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri;
                              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                              tls_g_inp]);;

(* the case: the event is the message m, the record type 22 *)
let l972_case_tac (case_def:thm) (case_name:string) =
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = case_name))
         (concl th)
    then MP_TAC (REWRITE_RULE[case_def] th) else NO_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC)
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try is_eq(concl th) && lhs(concl th) = `fl:tls_ev list` with _ -> false));;

let l972_env_unfold_tac =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

let l972_ghost_pairs =
  hfr_ghost_pairs @
  [`obdata:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__out)))`;
   `ohwm:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__out__high_water_mark)))`;
   `ofl:byte`, `read (memory :> bytes8 (word_add conn
     (word s2n_connection__out__alloced)))`;
   `osize:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__out__blob__size)))`];;
let l972_ghost_tac : tactic =
  MAP_EVERY (fun (v,f) -> GHOST_INTRO_TAC v f) l972_ghost_pairs;;

let l972_blocks =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`;;
let l972_carve_regions =
  list_mk_icomb "s2n_hsee_carves" [l972_blocks; `regions:(int64#num)list`];;
let l972_carve_repr =
  list_mk_icomb "s2n_hsee_carves_repr"
    [`heap_repr:H->armstate->bool`; `live:H->(int64#num)list`; l972_blocks];;
let l972_carve_live =
  list_mk_icomb "s2n_hsee_carves_live"
    [`live:H->(int64#num)list`; l972_blocks];;

let l972_inst_terms (ik:term) (pa:term) (q:term) (nl:term) (wsl:term) =
  [`conn:int64`; `actual:byte`; `cmode:int32`; `cv:byte`; `sv:byte`;
   `word 0:int32`; `sec:int64`; `cs:int64`; `alg:int32`; `est:int32`;
   `hs:int64`; `sb:byte list`;
   `tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])`;
   `ctx:num->int64`;
   `\a. if a = val(alg:int32) /\ ~(tls_ev_msgs (tr:tls_ev list) = [])
        then s2n_absorbed ((H:tls_hashf) a) (tls_ev_msgs tr)
               [EvMsg F (m:byte list)] else []`;
   `val(wa32:int32)`; `~(wrb:byte = word 0)`;
   `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `sm12:num`;
   `flen:byte`; `fips:byte`; `mds:num->int64`; `H:tls_hashf`;
   `HL:num->num`; `mreg:num`; `pc:num`;
   `word_sub (stackpointer:int64) (word 96)`;
   `imp "__tls_get_addr":int64`; `imp "EVP_MD_CTX_new":int64`;
   `imp "EVP_MD_CTX_free":int64`; `imp "EVP_DigestInit_ex":int64`;
   `imp "EVP_MD_CTX_md":int64`; `imp "EVP_DigestUpdate":int64`;
   `imp "EVP_MD_CTX_size":int64`; `imp "EVP_DigestFinal_ex":int64`;
   `imp "EVP_DigestFinalXOF":int64`; `imp "EVP_MD_CTX_copy_ex":int64`;
   `imp "memmove":int64`; `imp "memset":int64`;
   `sk:num`; `sk + 1888`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `mo:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`; `qflags:byte`; `scb:int64`;
   `scbctx:int64`; `config:int64`; `fflags:byte`; `u:byte`; `kcb:int64`;
   `kctx:int64`; `cr:byte list`; `h1:H`; `cont:int64#num->num`;
   l972_carve_regions; `align:num`;
   l972_carve_repr;
   l972_carve_live;
   `alloc:H->num->int64#H`; `free:H->int64->H`;
   `imp "malloc":int64`; `imp "free":int64`; `word 0:int64`; `0`;
   `eds:int32`; `iodata:int64`; `wc:int32`; `hwm:int32`; `flb:byte`;
   `obdata:int64`; `ohwm:int32`; `ofl:byte`;
   `m:byte list`; `rq:num->byte`; nl; wsl; ik; pa; q; `cfl:int32`;
   `sendf:int64`; `sctx:int64`; `rctx:int64`;
   `imp "setsockopt":int64`; `eloc:int64`];;

let l972_inv_defs =
  [s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_drv_int_core;
   s2n_srv_io_state; s2n_srv_io_sending; s2n_srv_io_ro; s2n_srv_fl_pos;
   s2n_srv_fl_nc; s2n_int_noprot; s2n_srv_pos_ok; s2n_srv_in_status;
     s2n_srv_in_rel; s2n_srv_pending_in;
   s2n_cfg_rel; ALL] @ hfr_inv_defs;;
let l972_facts_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let inv = snd (find (fun (_,th) -> hsl_is_app "s2n_drv_inv" th) asl) in
    let th1 = REWRITE_RULE l972_inv_defs inv in
    let th2 = REWRITE_RULE (geqs @ [WORD_ADD_0]) th1 in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th2) (asl,w);;

let flat_str (s:string) =
  let b = Buffer.create (String.length s) in
  let sp = ref false in
  String.iter (fun c ->
    if c = '\n' || c = ' ' || c = '\t' then
      (if not !sp then Buffer.add_char b ' '; sp := true)
    else (Buffer.add_char b c; sp := false)) s;
  Buffer.contents b;;

(* ---- l972_a0_defs_part2.ml ---- *)
let l972_abs_unfold_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "tls_inv_abs" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[tls_inv_abs; tls_inv_st; tls_srv_view;
        tls_srv_trace; tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro;
        tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] th)
    else NO_TAC);;
let l972_derive_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_derive: no assumption " ^ name) in
  let step name f = try f () with Failure s ->
    failwith ("l972_derive " ^ name ^ ": " ^ s) in
  let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
  let sm2 = MP (SPEC `sm:int32` S2N_L972_VAL2) smw in
  let htw = fnd "htype" (fun c -> c = `htype = word t0:int32`) in
  let mnw = fnd "mn" (fun c -> c = `mn = word m0:int32`) in
  let fields = step "fields" (fun () ->
    CONJUNCTS (MP (fnd "fields" (fun c -> is_imp c &&
         lhand c = `val (sm:int32) = 2` &&
         can (find_term (fun x -> x = `35`)) c)) sm2)) in
  let tdisj = el 0 fields and lt = el 4 fields in
  let entry = step "entry" (fun () ->
    REWRITE_RULE [s2n_l972_entry; GSYM htw; GSYM mnw]
      (fnd "entry" (fun c -> is_disj c &&
         lhand c = `s2n_l972_entry t0 m0 = 16`))) in
  let prog0 = fnd "prog0" (fun c -> c = `s2n_rel_progress (val (sm:int32))
     (val (htype:int32)) (val (mn:int32)) (tr:tls_ev list)`) in
  let flpos_full = step "flpos" (fun () ->
    REWRITE_RULE [NOT_CONS_NIL]
      (fnd "flpos" (fun c -> is_imp c &&
         lhand c = `~([EvMsg F (m:byte list)] = [])`))) in
  (* D1b-xv: the position fact comes with the clause of the flight (s2n_srv_
     fl_nc), the message without a cookie when it is a HelloRetryRequest *)
  let flpos,flnc =
    if is_conj (concl flpos_full)
    then CONJUNCT1 flpos_full, [CONJUNCT2 flpos_full]
    else flpos_full, [] in
  let prog0' = REWRITE_RULE [sm2] prog0 and flpos' = REWRITE_RULE [sm2] flpos
    in
  let mapev = fnd "mapev" (fun c -> c = `MAP tls_ev_event (APPEND tr
     [EvMsg F (m:byte list)]) = MAP SOME (rs:tls_server_record_event list)`) in
  let facts = step "A0_FACTS" (fun () ->
    MP (SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
               `m:byte list`; `rs:tls_server_record_event list`]
         S2N_L972_A0_FACTS)
       (CONJ tdisj (CONJ lt (CONJ entry (CONJ mapev (CONJ prog0' flpos'))))))
         in
  let fs = CONJUNCTS facts in
  let hd3 = CONJUNCTS (MATCH_MP S2N_L972_A0_HD (el 1 fs)) in
  let mne = el 0 fs in
  let nohrr = MATCH_MP S2N_HFR_NOT_HRR (CONJ mne (el 0 hd3)) in
  let nfin = el 3 fs in
  let nfin2 = MP (SPEC `tls_nfin (tls_ev_msgs (tr:tls_ev list))`
    (ARITH_RULE `!x. x = 0 ==> ~(x = 2)`)) nfin in
  let msgsne = SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE in
  let msgsne2 = REWRITE_RULE[tls_ev_msgs] (SPECL [`tr:tls_ev list`; `m:byte
    list`] S2N_L972_MSGS_NE2) in
  ignore msgsne2;
  MAP_EVERY ASSUME_TAC (sm2 :: fields @ [entry; prog0'; flpos'] @ flnc @ fs @
    hd3 @ [nohrr; nfin2; msgsne]) (asl,w);;
let l972_regs_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_imw_regs" th then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_imw_regs] th))
    else NO_TAC);;
let S2N_L972_SUB_LIST_ALL = prove
 (`!(l:A list) n. n = LENGTH l ==> SUB_LIST(0,n) l = l`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SUB_LIST_LENGTH]);;
let l972_out_facts_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_out_facts: no assumption " ^ name) in
  let refl = REFL `[EvMsg F (m:byte list)]` in
  let sending = fnd "sending" (fun c -> is_forall c &&
    can (find_term (fun x -> x = `LENGTH:byte list->num`)) c &&
    can (find_term (fun x -> x = `iodata:int64`)) c) in
  let ro_ok = fnd "ro_ok" (fun c -> is_forall c &&
    can (find_term (fun x -> x = `tls_ro_ok`)) c) in
  let sg = CONJUNCTS (MP (SPEC `m:byte list` sending) refl) in
  let wcl = el 1 sg in           (* val wc = LENGTH m *)
  let rk = MP (SPEC `m:byte list` ro_ok) refl in
  let rk' = REWRITE_RULE[MATCH_MP S2N_L972_SUB_LIST_ALL wcl] rk in
  let mne = fnd "m<>[]" (fun c -> c = `~(m:byte list = [])`) in
  let rne = MP (SPECL [`tr:tls_ev list`; `m:byte list`; `ro:tls_rec list`]
                  S2N_L972_RO_NE) (CONJ mne rk') in
  let wire = fnd "wire" (fun c -> is_eq c && lhs c = `S:byte list` &&
    has_const_named "tls_g_wire" c) in
  let wire' = REWRITE_RULE[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro]
    wire in
  let sne = REWRITE_RULE[GSYM wire'] (SPECL [`P:tls_prims`;
      `APPEND (tr:tls_ev list) [EvMsg F (m:byte list)]`; `ss:byte list`]
      (MATCH_MP S2N_L972_WIRE_NE rne)) in
  MAP_EVERY ASSUME_TAC (sg @ [rk'; rne; sne]) (asl,w);;
let l972_obnz_tac : tactic =
  SUBGOAL_THEN `~(obdata = word 0:int64)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun imp ->
      if is_imp(concl imp) && lhand(concl imp) = `obdata = word 0:int64` then
        (let cs = CONJUNCTS(MP imp (ASSUME `obdata = word 0:int64`)) in
         let seq = find (fun th -> concl th = `S = []:byte list`) cs in
         FIRST_ASSUM(fun sne ->
           if concl sne = `~(S = []:byte list)` then CONTR_TAC(MP (NOT_ELIM
             sne) seq)
           else NO_TAC))
      else NO_TAC);
    ALL_TAC];;
let l972_has_nest (th:thm) =
  can (find_term (fun t -> match t with
    Comb(Comb(Const("word_add",_),Comb(Comb(Const("word_add",_),c),
      Comb(Const("word",_),a))),Comb(Const("word",_),b)) -> is_numeral a &&
        is_numeral b
  | _ -> false)) (concl th);;
let l972_nest_norm_tac : tactic =
  RULE_ASSUM_TAC(fun th ->
    if l972_has_nest th then
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[S2N_WORD_ADD_NEST] th)
    else th);;
let l972_owned_facts (asl:(string*thm) list) (extra:thm list) : thm list * thm
  list =
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_blocks: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let hsnz = fnd "hs" (fun c -> c = `~(hs = word 0:int64)`)
  and secnz = fnd "sec" (fun c -> c = `~(sec = word 0:int64)`)
  and ionz = fnd "iodata" (fun c -> c = `~(iodata = word 0:int64)`)
  and obnz = fnd "obdata" (fun c -> c = `~(obdata = word 0:int64)`)
  and ofl3 = fnd "ofl" (fun c -> c = `ofl = word 3:byte`) in
  let bit0 = EQT_INTRO(CONV_RULE (RAND_CONV (REWRITE_CONV[BIT_WORD; DIMINDEX_8]
    THENC NUM_REDUCE_CONV))
      (REFL `bit 0 (word 3:byte)`)) in
  ignore bit0;
  let b0 = prove(`bit 0 (word 3:byte)`,
    REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV) in
  let b0' = REWRITE_RULE[GSYM ofl3] b0 in
  let owned = fnd "owned" (fun c -> try fst(dest_const(rator(rator c))) =
    "PAIRWISE" &&
    can (find_term (fun t -> t = `s2n_owned`)) c with _ -> false) in
  let cfgo = fnd "cfgowned" (fun c -> try fst(dest_const(rator(rator c))) =
    "ALL" &&
    can (find_term (fun t -> t = `s2n_owned`)) c &&
    can (find_term (fun t -> t = `config:int64`)) c with _ -> false) in
  let rw = geqs @ extra @ [hsnz; secnz; ionz; obnz; b0'; WORD_ADD_0] in
  let defs = [s2n_owned; LET_DEF; LET_END_DEF; s2n_fp_blk; PAIRWISE; ALL;
              COND_CLAUSES; NOT_CLAUSES] in
  let cvt th =
    let th1 = REWRITE_RULE (rw @ defs) th in
    let th2 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                (REWRITE_RULE [S2N_WORD_ADD_NEST] th1) in
    REWRITE_RULE (rw @ [COND_CLAUSES]) th2 in
  (CONJUNCTS (cvt owned), CONJUNCTS (cvt cfgo));;
let l972_blocks_list =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`;;

let l972_blocks_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_blocks: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let hsz17 = fnd "17413" (fun c -> c = `17413 <= val (hsize:int32)`) in
  let hszne = MP (SPEC `val (hsize:int32)`
    (ARITH_RULE `!x. 17413 <= x ==> ~(x = 0)`)) hsz17 in
  let minf = fnd "MIN" (fun c -> is_comb c &&
    can (find_term (fun t -> t = `MIN`)) c && can (find_term (fun t -> t =
      `22`)) c) in
  let osz22 = MP (SPECL [`val (read (memory :> bytes16 (word_add conn
      (word 2064))) (s:armstate))`; `16384`; `val (osize:int32)`]
    (ARITH_RULE `!a b c. MIN a b + 22 <= c ==> 22 <= c`))
    (REWRITE_RULE geqs minf) in
  let oszne = MP (SPEC `val (osize:int32)`
    (ARITH_RULE `!x. 22 <= x ==> ~(x = 0)`)) osz22 in
  let (own,cfg) = l972_owned_facts asl [hszne; oszne] in
  let cfg' = map (REWRITE_RULE[ARITH_EQ]) cfg in
  let memob = REWRITE_RULE (geqs @ [fnd "alc=size" (fun c -> is_eq c &&
      is_comb (lhs c) && can (find_term (fun t -> t = `1764`)) c)])
     (fnd "MEM out" (fun c -> try fst(dest_pair(rand(rator c))) =
       `obdata:int64` &&
       fst(dest_const(rator(rator c))) = "MEM" with _ -> false)) in
  let g6 = `PAIRWISE nonoverlapping [conn:int64,s2n_connection_size;
    hs:int64,s2n_handshake_hashes_size; sec:int64,s2n_crypto_parameters_size;
    config:int64,s2n_config_size; iodata:int64,val(hsize:int32);
    obdata:int64,val(osize:int32)]` in
  let asl2 = map (fun th -> ("",th)) (own @ cfg') @ asl in
  let pw = TAC_PROOF((asl2, g6),
    REWRITE_TAC[PAIRWISE; ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC)]) in
  MAP_EVERY ASSUME_TAC [osz22; memob; pw] (asl,w);;
let l972_carve_tac : tactic =
  hfr_have `ALL (nonoverlapping (word 0:int64,1)) regions`
    (FIRST_ASSUM(MP_TAC o check (fun th ->
       concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions`)) THEN
     MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN MATCH_ACCEPT_TAC S2N_HFR_W01) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `imp "malloc":int64`; `imp "free":int64`; `ea:int64`;
                `el:num`; `ev:num`; `sk:num`; `conn:int64`; `hs:int64`;
                `sec:int64`; `config:int64`; `iodata:int64`;
                `val(hsize:int32)`; `obdata:int64`; `val(osize:int32)`;
                `h1:H`; `s:armstate`] S2N_L972_CARVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;
(* ---- hfrx.ml ---- *)
let S2N_L972_SLOT_WIN = prove
 (`!(sp:int64) k sk. 8 <= k /\ k <= 128 /\ sk <= 24576
     ==> nonoverlapping (word_sub sp (word k),8)
           (word_sub (word_sub sp (word 96)) (word (sk + 2080)), sk + 2048)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let l972x_blk_inst = l972_blocks_list;;

let S2N_L972_SUBSUB = prove
 (`!(sp:int64) a b. word_sub (word_sub sp (word a)) (word b) =
                   word_sub sp (word (a + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_SUB; WORD_ADD] THEN CONV_TAC
    WORD_RULE);;

let l972x_big_win = `(word_sub stackpointer (word (sk + 130960)),sk +
  130960):int64#num`;;

(* a window below the stack pointer with numeral offsets nested *)
let rec l972x_is_stackwin (x:term) =
  x = `stackpointer:int64` ||
  (match x with
     Comb(Comb(Const("word_sub",_),y),Comb(Const("word",_),_)) ->
       l972x_is_stackwin y
   | _ -> false);;

let l972x_container (a:term) : (term * tactic) =
  if (match a with
        Comb(Comb(Const(",",_),(Comb(Comb(Const("word_sub",_),y),_) as w)),_)
          ->
          l972x_is_stackwin y && w <> `word_sub stackpointer (word (sk +
            130960)):int64`
      | _ -> false) then
    (l972x_big_win,
     REWRITE_TAC[S2N_L972_SUBSUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_win_small then
    (hfr_win_big,
     MATCH_MP_TAC S2N_HFR_SUBWIN THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
  else if a = hfr_w01 then
    (hfr_w4096, MATCH_MP_TAC S2N_HFR_CONT_PREFIX THEN ARITH_TAC)
  else if a = hfr_cs_prf then
    (hfr_data,
     MATCH_MP_TAC CONTAINED_TRANS THEN
     MAP_EVERY EXISTS_TAC [`cs:int64`; `104`] THEN CONJ_TAC THENL
      [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THEN ARITH_TAC;
       FIRST_ASSUM ACCEPT_TAC])
  else if (match a with
       Comb(Comb(Const(",",_),Comb(Comb(Const("word_sub",_),spv),
             Comb(Const("word",_),d))),_) -> spv = `sp:int64` && is_numeral d
     | _ -> false) then
    (`(word_sub sp (word (sk + 1888)),sk + 1888):int64#num`,
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_ksw then
    (hfr_win_big,
     REWRITE_TAC[S2N_HFR_SUB_SUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN THEN REPEAT CONJ_TAC THENL
      [ARITH_TAC;
       FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `2080 <= n`)) THEN
       ARITH_TAC;
       FIRST_ASSUM ACCEPT_TAC])
  else if a <> hfr_data && (match a with
       Comb(Comb(Const(",",_),Comb(Const("word",_),
         Comb(Comb(Const("+",_),pcv),c))),_) -> pcv = `pc:num` && is_numeral c
     | _ -> false) then
    (hfr_data,
     MATCH_MP_TAC S2N_HFR_CONT_PCDATA THEN REPEAT CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_iodata_hwm then (hfr_iodata_blk, hfr_cont_leaf)
  else if a = `(obdata:int64,val(ohwm:int32))` then
    (`(obdata:int64,val(osize:int32))`, hfr_cont_leaf)
  else if a = hfr_cs104 || a = hfr_ra24 || a = hfr_ciph104 then
    (hfr_data, FIRST_ASSUM ACCEPT_TAC)
  else
    let (b,l) = dest_pair a in
    let base = (match b with
        Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),k))
          when is_numeral k -> x
      | _ -> b) in
    (try
      let sz = (try assoc base hfr_blk_sz
                with Failure _ -> assoc base !hfr_blk_extra) in
      (mk_pair(base,sz), hfr_cont_leaf)
     with Failure _ -> (a, MATCH_ACCEPT_TAC CONTAINED_REFL));;

let rec l972x_nov_close : tactic =
  fun (asl,w) ->
    let (f,b) = dest_comb w in
    let a = rand f in
    (FIRST
      [FIRST_ASSUM ACCEPT_TAC;
       (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
       (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC);
       hfr_samebase;
       (MATCH_MP_TAC S2N_L972_SLOT_WIN THEN REPEAT CONJ_TAC THEN
        FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
       (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
        MATCH_MP_TAC S2N_L972_SLOT_WIN THEN REPEAT CONJ_TAC THEN
        FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
       (fun g ->
          let (ca,ta) = l972x_container a and (cb,tb) = l972x_container b in
          if ca = a && cb = b then failwith "l972x_nov_close" else
          let (ba,la) = dest_pair ca and (bb,lb) = dest_pair cb in
          (MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
           MAP_EVERY EXISTS_TAC [ba; la; bb; lb] THEN
           REPEAT CONJ_TAC THENL
            [FIRST [FIRST_ASSUM ACCEPT_TAC;
                    (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                     FIRST_ASSUM ACCEPT_TAC);
                    l972x_nov_close];
             ta; tb]) g);
       NONOVERLAPPING_TAC]) (asl,w);;

let rec l972x_all_carves_for (a:term) : tactic =
  let (ba,la) = dest_pair a in
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (if la = `0` then MATCH_ACCEPT_TAC S2N_HFR_ALL_EMPTY else NO_TAC);
    (MP_TAC(SPECL [l972x_blk_inst; `regions:(int64#num)list`; ba; la]
             S2N_HSEE_CARVES_APART) THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (fun g ->
       let (cb,tb) = l972x_container a in
       if cb = a then failwith "l972x_all_carves_for" else
       let (bb,lb) = dest_pair cb in
       (MATCH_MP_TAC S2N_HFR_ALL_CONT THEN
        MAP_EVERY EXISTS_TAC [bb; lb] THEN CONJ_TAC THENL
         [tb; l972x_all_carves_for cb]) g)];;

let l972x_all_carves_close : tactic =
  fun (asl,w) ->
    let (f,l) = dest_comb w in
    let a = rand (rand f) in
    l972x_all_carves_for a (asl,w);;

let l972x_nov_one : tactic =
  fun (asl,w) ->
    if hfr_is_app "ALL" w then l972x_all_carves_close (asl,w)
    else l972x_nov_close (asl,w);;

(* the goals ALL (nonoverlapping x) l, ALLPAIRS, and the lists of regions *)

let l972x_nov_all : tactic =
  REWRITE_TAC[ALL; ALLPAIRS; ALL_APPEND; MAP; s2n_tls13_secret_slot_gcc13_O2;
              VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT CONJ_TAC THEN l972x_nov_one;;

(* the same, leaving the goals that fail *)

let l972x_bounds_tm =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `\(a:int64,n:num). val a + n <= 2 EXP 64`), l972x_blk_inst);;

(* the bounds of the blocks, the state of handshake.io, the updated hashes *)

let l972x_more_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_more: no assumption " ^ name) in
    let bnd = CONJUNCTS (CONV_RULE (DEPTH_CONV GEN_BETA_CONV)
      (REWRITE_RULE [ALL] (fnd "bounds" (fun c -> c = l972x_bounds_tm)))) in
    let io = CONJUNCTS (REWRITE_RULE (geqs @ [LET_DEF; LET_END_DEF])
      (REWRITE_RULE [s2n_srv_io_sending] (fnd "io" (hfr_is_app
        "s2n_srv_io_sending")))) in
    let vt = MATCH_MP S2N_HFR_VIEW_TRACE (fnd "view" (hfr_is_app
      "tls_view_mid")) in
    MAP_EVERY ASSUME_TAC (vt :: bnd @ io) (asl,w);;

(* the hash state of the suite is the one updated *)

let l972x_entry_close_base : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
   [FIRST_ASSUM ACCEPT_TAC;
    REFL_TAC;
    hfr_cl_stack_arith;
    ARITH_TAC;
    hfr_cl_mn32;
    hfr_cl_zx;
    hfr_cl_sctx;
    hfr_cl_version;
    hfr_cl_nz;
    hfr_cl_len;
    hfr_cl_bss58;
    hfr_cl_bss34;
    hfr_cl_cs;
    hfr_cl_est;
    hfr_cl_stype;
    hfr_cl_fips;
    hfr_cl_xcontract;
    hfr_cl_hashes;
    hfr_cl_io;
    hfr_cl_lambda;
    hfr_cl_cont;
    hfr_cl_conj;
    hfr_rw [`scb = word 0:int64`];
    hfr_rw [`kcb = word 0:int64`];
    l972x_nov_all]);;

(* ------------------------------------------------------------------------- *)
(* Predicates of the bytes outside the frames are kept: the frames of the    *)
(* secrets update and of the advance of the message (the registers x18,      *)
(* x19, x20, x29, x30, sp and a list of regions), and of the key schedule *)
(* update (sp, x19, x29, x30 and the 32 bytes of its frame). *)
(* ------------------------------------------------------------------------- *)

let l972x_agree_eq (flem:thm) (fr:thm) (asl:(string*thm) list) (rd:term) : thm
  =
  let sv' = rand rd in
  let compo = rand (rator rd) in
  let cmp = rand compo in
  let (a0,k) = hfr_region_of_cmp cmp in
  let an_th = hfr_addr_norm a0 in
  let a = rhs(concl an_th) in
  let w = hfr_frame_regions fr in
  let sv = (match concl fr with Comb(Comb(_,s),s') -> s | _ -> failwith
    "frame") in
  let nov = TAC_PROOF((hfr_nov_asl asl,
    mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k))), w)),
                      l972x_nov_all) in
  let nov0 = if a = a0 then nov else
    TAC_PROOF(([],
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k))), w)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov) in
  let inst = SPECL [w; a0; k; sv; sv'] flem in
  let inst' = REWRITE_RULE [MAP] inst in
  let agree = (try MP inst (CONJ nov0 fr)
               with Failure _ -> MP inst' (CONJ nov0 fr)) in
  let goal = mk_eq(rd, subst [sv,sv'] rd) in
  (* an address with reads of memory is rewritten by the unfolding of bytes64
     and the composition of components too: so are the agreement equations *)
  let agree1 = REWRITE_RULE[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE] agree in
  TAC_PROOF((asl,goal),
    REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; agree;
                REWRITE_RULE [READ_COMPONENT_COMPOSE] agree; agree1]);;

(* the frame fact between the two states of the frame (u0 and u1, or s and
   s' when the postcondition of a lift is shown) *)

let l972x_keep_rw_tac (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let sv' = (match concl fr with Comb(Comb(_,_),s') -> s' | _ -> failwith
      "frame") in
    let reads = setify (find_terms (hfr_is_mem_read sv') w) in
    if !hfr_debug then Printf.printf "@@ keep: %d reads\n%!" (length reads);
    let eqs = map (fun r ->
      let t1 = Sys.time() in
      if !hfr_debug then Printf.printf "@@ keep read: %s\n%!" (string_of_term
        r);
      let e = l972x_agree_eq flem fr asl r in
      if !hfr_debug then Printf.printf "@@ keep read %.1fs\n%!" (Sys.time() -.
        t1);
      e) reads in
    GEN_REWRITE_TAC DEPTH_CONV eqs (asl,w);;

let l972x_keep_tac (flem:thm) : tactic =
  l972x_keep_rw_tac flem THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The bytes outside the frame of a callee with its window and regions ws.   *)
(* ------------------------------------------------------------------------- *)

let l972x_agree_eq_ks (flem:thm) (fr:thm) (asl:(string*thm) list) (rd:term) :
  thm
  =
  let sv' = rand rd in
  let compo = rand (rator rd) in
  let cmp = rand compo in
  let (a0,k) = hfr_region_of_cmp cmp in
  let an_th = hfr_addr_norm a0 in
  let a = rhs(concl an_th) in
  let (w,bn) = hfr_ks_frame_parts fr in
  let (b,n) = dest_pair bn in
  let sv = (match concl fr with Comb(Comb(_,s),s') -> s | _ -> failwith
    "frame") in
  let nova = hfr_nov_asl asl in
  let nov1 = TAC_PROOF((nova,
    mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k))), w)), l972x_nov_all) in
  let nov2 = TAC_PROOF((nova,
    mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k)), bn)), l972x_nov_close) in
  let conv_back g = if a = a0 then g else
    TAC_PROOF(([], rand(concl g) |> (fun _ -> failwith "x")), ALL_TAC) in
  ignore conv_back;
  let nov1' = if a = a0 then nov1 else
    TAC_PROOF(([],
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k))), w)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov1) in
  let nov2' = if a = a0 then nov2 else
    TAC_PROOF(([], mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k)), bn)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov2) in
  let inst = SPECL [w; a0; k; b; n; sv; sv'] flem in
  let agree = MP inst (CONJ nov1' (CONJ nov2' fr)) in
  let goal = mk_eq(rd, subst [sv,sv'] rd) in
  TAC_PROOF((asl,goal),
    REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; agree;
                REWRITE_RULE [READ_COMPONENT_COMPOSE] agree]);;

let l972x_keep_rw_ks_tac2 (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let sv' = (match concl fr with Comb(Comb(_,_),s') -> s' | _ -> failwith
      "frame") in
    let reads = filter (fun r -> not (hfr_is_region_read r))
                  (setify (find_terms (hfr_is_mem_read sv') w)) in
    let eqs = map (fun r -> l972x_agree_eq_ks flem fr asl r) reads in
    GEN_REWRITE_TAC DEPTH_CONV eqs (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The closers of the conjuncts about the key schedule: PA, the kept         *)
(* predicates.                                                               *)
(* ------------------------------------------------------------------------- *)

let l972x_cl_kept (flem:thm) : tactic =
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  hfr_expand_all_tac THEN l972x_keep_tac flem;;

(* the kept conjuncts stated for the frames of the first three steps:
   !s s'. J s /\ frame s s' ==> J s', with a conditional frame *)

let l972x_cl_kept2 (flem:thm) : tactic =
  hfr_rw [`sm = word 2:int32`] THEN
  TRY(FIRST
   [hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 13`];
    hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 0`]]) THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let (vs,_) = strip_forall w in
    (match vs with
       [_;_] -> MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`]
     | [_;_;_] -> MAP_EVERY X_GEN_TAC [`rr:int32`; `u0:armstate`;
                                       `u1:armstate`]
     | _ -> failwith "l972x_cl_kept2: variables") (asl,w)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  hfr_expand_all_tac THEN l972x_keep_tac flem;;

let l972x_cl_kept3 (flem:thm) : tactic =
  GEN_TAC THEN l972x_cl_kept flem;;

(* The repaired terms of the glue instance: the key schedule contract
   needs the handshake hashes struct apart from its window (nl) and from the
   regions that it writes (a pure conjunct of Ik), the empty ws for the
   message types without keys, and the postcondition Q with the region state
   at the call as a witness. *)

let l972x_cipher_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972x_cipher_tac: no assumption " ^ name) in
    let env = fnd "env" (fun c -> c = `s2n_srv_env pc imp hs12 sm12 s`) in
    let exsu = fnd "exsu" (fun c -> is_comb c &&
      hfr_is_app "EX" c &&
      can (find_term (fun t -> t = `s2n_static_suites_gcc13_O2`)) c &&
      can (find_term (fun t -> t = `cs:int64`)) c) in
    let r1 = fnd "r1" (fun c -> c = `read (memory :> bytes64 (word_add cs (word
      48))) s = ra`) in
    let r2 = fnd "r2" (fun c -> c = `contained (ra:int64,24) (word (pc +
      1016080),205832)`) in
    let r4 = fnd "r4" (fun c -> c = `read (memory :> bytes64 (word_add ra (word
      0))) s = ciph`) in
    let nov0 = TAC_PROOF((hfr_nov_asl asl, `nonoverlapping (word 0:int64,1)
      (word (pc + 1016080),205832)`),
                         l972x_nov_close) in
    let th = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                    `s:armstate`; `cs:int64`; `ra:int64`; `ciph:int64`]
                   S2N_HFR_RA_CIPHER in
    ASSUME_TAC (MP th (end_itlist CONJ [env; exsu; r1; r2; nov0; r4]))
      (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The terms for the variables of the statements of the server key schedule. *)
(* ------------------------------------------------------------------------- *)

(* the terms for the variables of the ws statements (the contract and the
   theorem): the ghost values of the lift; m is the region content *)

let l972x_ks_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; hfr_ks_keys_tac; hfr_cl_cmode;
      l972x_entry_close_base]);;

let l972x_close_hyp : tactic = TRY DISCH_TAC THEN REPEAT CONJ_TAC THEN
  l972x_ks_close;;

(* the theorem for conn not NULL, as the premise of S2N_HFR_ENS_CONV *)

let l972x_ch_post : tactic =
  X_GEN_TAC `u0:armstate` THEN X_GEN_TAC `u1:armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_hfr_q] THEN
  SUBGOAL_THEN `read W0 u1 = word 0:int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `read W0 u1 = word 0:int32` then REWRITE_TAC[th] else NO_TAC)
      THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `read (memory :> bytes(ka:int64,kl:num)) u1` THEN
    REWRITE_TAC[] THEN l972x_keep_tac S2N_HFR_FRAME_BYTES_R1;
    ALL_TAC] THEN
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 0`] THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REWRITE_TAC hfr_fin_defs THEN REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let fnd p = snd (find (fun (_,th) -> p (concl th)) asl) in
    let th_sm = fnd (fun c -> c = `sm = word 2:int32`) in
    let th_mt = fnd (fun c -> c = `s2n_conn_message_type_gcc13_O2 (word 2) hs12
      (val (htype:int32)) (val (mn:int32)) = 0`) in
    FIRST_X_ASSUM(fun th ->
      if hfr_is_app "s2n_hfr_fin_hashes" (concl th) then
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE ([th_sm; th_mt] @ hfr_fin_defs @
                                    [ARITH_EQ; COND_CLAUSES]) th))
      else NO_TAC) (asl,w)) THEN
  l972x_keep_rw_tac S2N_HFR_FRAME_BYTES_R1 THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* frame subsumption with leaves of symbolic length (as the proof of the
   server key schedule ws theorem does) *)

let l972x_cl_ks_ch : tactic =
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`rt:int64`; `sp:int64`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "nv")) THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL; MAP] th)))
      THEN
  MP_TAC hfr_wsth_ch THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN l972x_close_hyp; ALL_TAC] THEN
  hfr_conn_ne THEN
  CONJ_TAC THENL [hfr_ch_pre; CONJ_TAC] THENL [l972x_ch_post; hfr_ch_frame];;

(* ------------------------------------------------------------------------- *)
(* The contract of the key schedule for the client's Finished: from the      *)
(* contract of the ws theorem (S2N_HFR_KSWS_CONTRACT) at the region of the   *)
(* call.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* the instance of the ws contract at the region content mc, for conn not
   NULL *)

let l972x_cf_all_tac : tactic =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV)
    THEN
  REWRITE_TAC[COND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun t -> t THEN NO_TAC)
   [ACCEPT_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
                 (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
                   (SPECL [`pc:num`; `conn:int64`; `word 3:int32`; `word
                     1:int32`;
                           `imp "__tls_get_addr":int64`; `tlsb:int64`;
                             `ea:int64`;
                           `el:num`; `ev:num`] S2N_HFR_SECRETS_GET)));
    hfr_rw [`val (est:int32) = 3`] THEN REWRITE_TAC[LE_REFL];
    hfr_cf_aead_tac;
    l972x_nov_all]);;

let l972x_cf_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; hfr_ks_keys13_tac; hfr_cf_cmode; l972x_cf_all_tac;
     l972x_entry_close_base]);;

let l972x_cf_p1 : tactic =
  X_GEN_TAC `mc:num` THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC hfr_wsc_mc THEN REPEAT CONJ_TAC THEN l972x_cf_close;;

let l972x_cf_p3 : tactic =
  MAP_EVERY X_GEN_TAC [`sp:int64`; `u0:armstate`; `u1:armstate`; `rr:int32`]
    THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nv")
    (CONJUNCTS_THEN2 (LABEL_TAC "pm")
      (CONJUNCTS_THEN2 (LABEL_TAC "qw") (LABEL_TAC "fr")))) THEN
  USE_THEN "pm" STRIP_ASSUME_TAC THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
        (CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
          (REWRITE_RULE[ALL_APPEND; ALL; MAP; s2n_tls13_secret_slot_gcc13_O2;
                        VAL_WORD; DIMINDEX_32] th))))) THEN
  REWRITE_TAC[s2n_hfr_q] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `read (memory :> bytes(ka:int64,kl:num)) u0` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "qw" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  USE_THEN "qw" (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC) THEN
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 13`] THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REWRITE_TAC hfr_cf_fin_defs THEN REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let fnd p = snd (find (fun (_,th) -> p (concl th)) asl) in
    let th_sm = fnd (fun c -> c = `sm = word 2:int32`) in
    let th_mt = fnd (fun c -> c = `s2n_conn_message_type_gcc13_O2 (word 2) hs12
      (val (htype:int32)) (val (mn:int32)) = 13`) in
    FIRST_X_ASSUM(fun th ->
      if hfr_is_app "s2n_hfr_fin_hashes" (concl th) then
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE ([th_sm; th_mt] @ hfr_cf_fin_defs @
                                    [ARITH_EQ; COND_CLAUSES]) th))
      else NO_TAC) (asl,w)) THEN
  l972x_keep_rw_ks_tac2 S2N_HFR_FRAME_BYTES_KS THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  FIRST_X_ASSUM(fun th ->
    if (try lhand(concl th) = `read (memory :> bytes(ka:int64,kl:num)) u1` with
      Failure _ -> false)
    then REWRITE_TAC[th] else NO_TAC) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun clause ->
           if is_forall(concl clause) &&
              (try is_imp(snd(strip_forall(concl clause))) with Failure _ ->
                false) &&
              hfr_has_var "mdr" (concl clause)
           then MATCH_MP_TAC clause THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
           else NO_TAC)];;

let l972x_cl_ks_cf : tactic =
  hfr_cl_ks_cf_start THENL [hfr_cf_p0; l972x_cf_p1; hfr_cf_p2; l972x_cf_p3];;

(* ------------------------------------------------------------------------- *)
(* The suite structs of TLS 1.3 from the IANA value: a suite of the static   *)
(* table whose stored value is one of 0x1301, 0x1302, 0x1303 is the struct   *)
(* of that suite (the values of the table are distinct).                     *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["data_s2n_tls13_aes_128_gcm_sha256"; "data_s2n_tls13_aes_256_gcm_sha384";
   "data_s2n_tls13_chacha20_poly1305_sha256";
   "data_s2n_tls13_record_alg_aes128_gcm";
   "data_s2n_tls13_record_alg_aes256_gcm";
   "data_s2n_tls13_record_alg_chacha20_poly1305";
   "data_s2n_tls13_aes128_gcm"; "data_s2n_tls13_aes256_gcm";
   "data_s2n_chacha20_poly1305";
   "s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13";
   "s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13";
   "s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13";
   "s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13";
   "s2n_aead_chacha20_poly1305_set_encryption_key";
   "s2n_aead_chacha20_poly1305_set_decryption_key";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm__cipher";
   "s2n_cipher__key_material_size"; "s2n_cipher__set_decryption_key";
   "s2n_cipher__set_encryption_key"];;

let l972x_cl_h4 : tactic =
  fun (asl,w) ->
    let (vs,b) = strip_forall w in
    let hd = hfr_head_name b in
    if hd = "s2n_key_schedule_contract_gcc13_O2" then
      (let (_,args) = strip_comb b in
       if el 5 args = `[]:(int64#num)list` then l972x_cl_ks_ch (asl,w)
       else l972x_cl_ks_cf (asl,w))
    else if hd = "s2n_hfr_pa" then hfr_cl_pa_refl (asl,w)
    else if hd = "s2n_key_schedule_update_kept_gcc13_O2" then
      (if vs = [] then l972x_cl_kept S2N_HFR_FRAME_BYTES_R4 (asl,w)
       else l972x_cl_kept3 S2N_HFR_FRAME_BYTES_R4 (asl,w))
    else if vs <> [] && is_imp b then begin
      let (a,_) = dest_imp b in
      if hfr_head_name a = "s2n_handshake_hashes_frame_gcc13_O2" then
        (if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_handshake_hashes_ctxs_gcc13_O2")) a
         then hfr_cl_pa_tu (asl,w) else hfr_cl_pa_su (asl,w))
      else l972x_cl_kept2 S2N_HFR_FRAME_BYTES_R6 (asl,w)
    end
    else failwith "l972x_cl_h4";;

(* ------------------------------------------------------------------------- *)
(* The dispatcher of the closers of the ENTRY goal.                          *)
(* ------------------------------------------------------------------------- *)

(* the dispatcher with the conjuncts about the key schedule first *)

let l972x_entry_close : tactic =
  FIRST [l972x_cl_h4 THEN NO_TAC; l972x_entry_close_base];;

(* ------------------------------------------------------------------------- *)
(* The preparation of the entry and the after goals of the two kinds.        *)
(* ------------------------------------------------------------------------- *)

(* the preparation of the entry goal: the facts, the kind of the message, *)
(* the blocks                                                            *)

(* ---- l972_a0_defs_part3.ml ---- *)
(* extra preparation of the entry, part 1: the stuffers and the bounds *)
let l972_stuffer_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let sts = filter (fun (_,th) -> hfr_is_app "s2n_int_stuffer" (concl th))
      asl in
    let ths = map (fun (_,th) ->
      REWRITE_RULE geqs (hsl_norm_stuffer_rule th)) sts in
    MAP_EVERY ASSUME_TAC (List.concat (map CONJUNCTS ths)) (asl,w);;

let l972_bounds_tac : tactic =
  fun (asl,w) ->
    let bnd = snd (find (fun (_,t) -> concl t = l972x_bounds_tm) asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS (CONV_RULE (DEPTH_CONV GEN_BETA_CONV)
      (REWRITE_RULE [ALL] bnd))) (asl,w);;


let l972_ch_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_ch: no assumption " ^ name) in
  let th = SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
                  `m:byte list`; `rs:tls_server_record_event list`]
                 S2N_L972_A0_FACTS in
  let ante = fst (dest_imp (concl th)) in
  let ths = map (fun c ->
    snd (find (fun (_,t) -> concl t = c) asl)) (conjuncts ante) in
  let facts = MP th (end_itlist CONJ ths) in
  let chne = el 4 (CONJUNCTS facts) in
  let chne2 = MP (SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_CH_NE) chne
    in
  let imp34 = fnd "actual34" (fun c -> is_imp c && rand c = `actual = word
    34:byte` &&
    can (find_term (fun x -> is_const x && fst (dest_const x) = "FILTER")) c)
      in
  let a34 = MP imp34 chne2 in
  MAP_EVERY ASSUME_TAC [chne; chne2; a34] (asl,w);;

(* F4: the bit 8 of the flags *)
let l972_bit8_tac : tactic = fun (asl,w) ->
  let b0 = snd (find (fun (_,t) -> concl t =
    `~bit 0 (read (memory :> bytes8 (word_add conn (word 1))) s)`) asl) in
  let th = REWRITE_RULE[S2N_L972_BIT8] b0 in
  ASSUME_TAC (REWRITE_RULE (hfr_geqs asl) th) (asl,w);;

(* F5: the hash of the suite is updated *)
let l972_upd_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_upd: no assumption " ^ name) in
  let rqf = TAC_PROOF((asl,
    `ALL (\a. ~(rq a = word 0:byte) <=> a = tls_suite_prf cst)
      [1;2;3;4;5;6;7]`),
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let pvf = fnd "prf" (fun c -> c = `val (alg:int32) = tls_suite_prf cst`) in
  let p45 = fnd "prf45" (fun c -> c = `val (alg:int32) = 4 \/ val alg = 5`) in
  let p45' = REWRITE_RULE [pvf] p45 in
  let upd = MATCH_MP (SPECL [`rq:num->byte`; `tls_suite_prf cst`;
                             `val (alg:int32)`] S2N_HFR_HASH_UPDATED)
              (CONJ p45' rqf) in
  ASSUME_TAC (EQ_MP (SYM upd) pvf) (asl,w);;

(* F6: the trace with the message in flight *)
let l972_trace_tac : tactic = fun (asl,w) ->
  let th = TAC_PROOF((asl,
    `tls_srv_trace P cfg ss (APPEND tr [EvMsg F m]) st`),
    REWRITE_TAC[tls_srv_trace] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `rs:tls_server_record_event list` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC])  in
  ASSUME_TAC th (asl,w);;

let l972_bounds7_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_bounds7: no assumption " ^ name) in
  let trth = fnd "trace" (fun c -> c = `tls_srv_trace P cfg ss (APPEND tr
    [EvMsg F m]) st`) in
  let hl = fnd "hlaw" (fun c -> c = `s2n_hfr_hlaw H HL`) in
  let sz = fnd "sizes" (fun c -> c = `s2n_hash_sizes_law HL`) in
  let ph = fnd "ph" (fun c -> c = `tls_p_H P = (H:tls_hashf)`) in
  let mk a =
    let an = mk_small_numeral a in
    let inst = SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
      `APPEND (tr:tls_ev list) [EvMsg F (m:byte list)]`; `st:tls_server_state`;
      `H:num->byte list->byte list`; `HL:num->num`; an; `wc:int32`]
      S2N_HFR_BSS_LEN in
    let ant = fst (dest_imp (concl inst)) in
    let cs = conjuncts ant in
    let pf c = if c = concl trth then trth else if c = concl hl then hl
      else if c = concl sz then sz else if c = concl ph then ph
      else EQT_ELIM(NUM_REDUCE_CONV c) in
    REWRITE_RULE[TLS_EV_MSGS_APPEND_MSG] (MP inst (end_itlist CONJ (map pf
      cs))) in
  MAP_EVERY ASSUME_TAC (map mk [1;2;3;4;5;6;7]) (asl,w);;


let l972_mt_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_mt: no assumption " ^ name) in
  let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
  let entry = fnd "entry" (fun c -> is_disj c &&
    (try lhs(lhand c) = `EL (val (mn:int32)) (tls13_handshake_row_gcc13_O2 (val
      (htype:int32)))`
     with Failure _ -> false)) in
  let mtt smt =
    let c = `s2n_conn_message_type_gcc13_O2` in
    mk_comb(mk_comb(mk_comb(mk_comb(c,smt),`hs12:num`),
      `val (htype:int32)`),`val (mn:int32)`) in
  let mk smt =
    let g = mk_comb(mk_comb(`(\/):bool->bool->bool`, mk_eq(mtt smt,`16`)),
      mk_comb(mk_comb(`(\/):bool->bool->bool`, mk_eq(mtt smt,`2`)),
        mk_eq(mtt smt,`17`))) in
    let th = TAC_PROOF((asl,g), REWRITE_TAC[s2n_conn_message_type_gcc13_O2;
      smw] THEN
                       ACCEPT_TAC entry) in
    th :: CONJUNCTS (MATCH_MP S2N_L972_MT_NE th) in
  MAP_EVERY ASSUME_TAC (mk `sm:int32` @ mk `word 2:int32`) (asl,w);;

let l972_cl_aligned : tactic =
  MATCH_MP_TAC ALIGNED_WORD_SUB THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[aligned; WORD_VAL] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_DIVIDES_CONV];;

(* the secrets atom of the drivers' invariant, with no Finished in the trace *)
let l972_secrets_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_secrets: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let sd = fnd "secrets" (fun c -> hfr_is_app "s2n_drv_secrets" c) in
  let nf0 = fnd "nfin0" (fun c -> c = `tls_nfin (tls_ev_msgs (tr:tls_ev list))
    = 0`) in
  let th1 = REWRITE_RULE [s2n_drv_secrets] sd in
  let th2 = REWRITE_RULE [nf0; ARITH_EQ; AND_CLAUSES; OR_CLAUSES] th1 in
  let th3 = REWRITE_RULE (geqs @ [s2n_int_secrets; LET_DEF; LET_END_DEF]) th2
    in
  MAP_EVERY ASSUME_TAC (CONJUNCTS th3) (asl,w);;

let l972_after_start_tac : tactic =
  X_GEN_TAC `s:armstate` THEN X_GEN_TAC `s':armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else
      NO_TAC));;

(* ---- l972_a0_defs_part4.ml ---- *)
(* the closers of the entry conjuncts of the case A0 *)

let S2N_L972_ABS_LEN = prove
 (`!H ms (m:byte list) wc.
     ~(m = []) /\
     (~(tls_hello_retry_request m) \/
      LENGTH ms = 1 /\ tls_hello_retry_request m) /\
     LENGTH (tls_transcript H (APPEND ms [m])) + wc < 2 EXP 64
     ==> LENGTH (s2n_absorbed H ms [EvMsg F m]) + wc < 2 EXP 64`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`H:byte list->byte list`; `ms:(byte list)list`;
                `m:byte list`] S2N_L972_BSS_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
  REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC);;

let l972_has_head (name:string) (w:term) =
  try fst(dest_const(fst(strip_comb(snd(strip_forall w))))) = name
  with Failure _ -> false;;

(* ALL (\a. LENGTH (if ... absorbed ... ) + val wc < 2 EXP 64) [1;...;7] *)
let l972_cl_len : tactic =
  W(fun (asl,w) ->
    if not (can (find_term (fun x -> is_const x && fst(dest_const x) =
                              "s2n_absorbed")) w) then NO_TAC
    else
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN
    (COND_CASES_TAC THENL
     [MATCH_MP_TAC S2N_L972_ABS_LEN THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32; LENGTH] THEN ARITH_TAC]));;

(* the transcript after the message is the bytes absorbed and the message *)
let l972_cl_bss : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
    let upd = fnd (fun c -> c = `s2n_conn_hash_updated_gcc13_O2 (rq:num->byte)
                                  (val (alg:int32))`) in
    let msgsne = fnd (fun c -> c = `~(tls_ev_msgs (tr:tls_ev list) = [])`) in
    (REWRITE_TAC[upd; msgsne; TLS_EV_MSGS_APPEND_MSG] THEN
     MATCH_MP_TAC S2N_L972_BSS_EQ THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC])
    (asl,w);;

(* the secrets type of the message type of the entry *)
let l972_cl_stype : tactic =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_disj c &&
       can (find_term (fun x -> x = `sm:int32`)) c &&
       can (find_term (fun x -> is_const x &&
              fst(dest_const x) = "s2n_conn_message_type_gcc13_O2")) c
    then ACCEPT_TAC (CONJUNCT1 (SPEC `val (eds:int32)`
                          (MATCH_MP S2N_L972_STYPE0 th)))
         THEN NO_TAC
    else NO_TAC);;

(* the extract secret type is at most 3 *)
let l972_cl_est : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
    let sent = `tls_sent_sh (tls_ev_msgs (tr:tls_ev list))` in
    let nf = `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0` in
    let nfin0 = fnd (fun c -> c = nf) in
    let i1 = fnd (fun c -> c = mk_imp(mk_neg sent, `val (est:int32) = 0`)) in
    let i2 = fnd (fun c -> is_imp c && lhand c = mk_conj(sent, nf)) in
    (ASM_CASES_TAC sent THENL
      [MP_TAC (CONJUNCT1 (MP i2 (CONJ (ASSUME sent) nfin0))) THEN ARITH_TAC;
       MP_TAC (MP i1 (ASSUME (mk_neg sent))) THEN ARITH_TAC]) (asl,w);;

let l972_cl_sp : tactic =
  FIRST_ASSUM(fun th ->
    if (try lhs(concl th) = `read SP s` with Failure _ -> false)
    then REWRITE_TAC[th] THEN CONV_TAC WORD_RULE THEN NO_TAC else NO_TAC);;

let l972_cl_sk : tactic =
  hfr_mp_asm `sk <= 24576` THEN ARITH_TAC;;

let l972_cl_bit8 : tactic =
  hfr_mp_asm `~bit 8 (cfl:int32)` THEN CONV_TAC TAUT;;

(* the key schedule contract of the message types without keys *)
let l972_ks_keys_tac : tactic =
  MATCH_MP_TAC S2N_L972_KEYS0 THEN FIRST_ASSUM ACCEPT_TAC;;
let l972_ks_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; l972_ks_keys_tac; hfr_cl_cmode;
      l972x_entry_close_base]);;
let l972_close_hyp : tactic = TRY DISCH_TAC THEN REPEAT CONJ_TAC THEN
  l972_ks_close;;

let l972_ch_post_rest : tactic =
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_hfr_q] THEN
  SUBGOAL_THEN `read W0 u1 = word 0:int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `read W0 u1 = word 0:int32` then REWRITE_TAC[th] else NO_TAC)
      THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `read (memory :> bytes(ka:int64,kl:num)) u1` THEN
    REWRITE_TAC[] THEN l972x_keep_tac S2N_HFR_FRAME_BYTES_R1;
    ALL_TAC] THEN
  REWRITE_TAC hfr_fin_defs THEN REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    FIRST_X_ASSUM(fun th ->
      if hfr_is_app "s2n_hfr_fin_hashes" (concl th) then
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE (hfr_fin_defs @
                                    [ARITH_EQ; COND_CLAUSES]) th))
      else NO_TAC) (asl,w)) THEN
  l972x_keep_rw_tac S2N_HFR_FRAME_BYTES_R1 THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let l972_ch_post : tactic =
  X_GEN_TAC `u0:armstate` THEN X_GEN_TAC `u1:armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN l972_ch_post_rest;;

let l972_cl_ks_ch : tactic =
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`rt:int64`; `sp:int64`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "nv")) THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL; MAP] th)))
      THEN
  MP_TAC hfr_wsth_ch THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN l972_close_hyp; ALL_TAC] THEN
  hfr_conn_ne THEN
  CONJ_TAC THENL [hfr_ch_pre; CONJ_TAC] THENL [l972_ch_post; hfr_ch_frame];;

let l972_cl_h4 : tactic =
  fun (asl,w) ->
    let (vs,b) = strip_forall w in
    let hd = hfr_head_name b in
    if hd = "s2n_key_schedule_contract_gcc13_O2" then
      l972_cl_ks_ch (asl,w)
    else if hd = "s2n_hfr_pa" then hfr_cl_pa_refl (asl,w)
    else if hd = "s2n_key_schedule_update_kept_gcc13_O2" then
      (if vs = [] then l972x_cl_kept S2N_HFR_FRAME_BYTES_R4 (asl,w)
       else l972x_cl_kept3 S2N_HFR_FRAME_BYTES_R4 (asl,w))
    else if vs <> [] && is_imp b then begin
      let (a,_) = dest_imp b in
      if hfr_head_name a = "s2n_handshake_hashes_frame_gcc13_O2" then
        (if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_handshake_hashes_ctxs_gcc13_O2")) a
         then hfr_cl_pa_tu (asl,w) else hfr_cl_pa_su (asl,w))
      else l972x_cl_kept2 S2N_HFR_FRAME_BYTES_R6 (asl,w)
    end
    else failwith "l972_cl_h4";;

let l972_entry_close : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         l972_cl_aligned THEN NO_TAC;
         l972_cl_sp;
         l972_cl_stype;
         l972_cl_h4 THEN NO_TAC;
         l972_cl_bss THEN NO_TAC;
         l972_cl_len THEN NO_TAC;
         l972_cl_est THEN NO_TAC;
         l972_cl_bit8 THEN NO_TAC;
         l972_cl_sk THEN NO_TAC;
         l972x_entry_close_base];;

(* the glue instance with the repaired terms of the key schedule *)
let l972_gth0 () =
  let args = l972_inst_terms (hfr_ik2 false) hfr_pa (hfr_q2 false)
                (hfr_nl2 false) (hfr_ws2 false) in
  SPECL args S2N_L972_GLUE0;;

(* ---- l972_after_lemmas1.ml ---- *)
let S2N_L972_BSS = prove
 (`!P (rq:num->byte) (ms:(byte list)list) (m:byte list) prf.
     (prf = 4 \/ prf = 5) /\
     ALL (\a. ~(rq a = word 0) <=> a = prf) [1; 2; 3; 4; 5; 6; 7] /\
     ~(ms = []) /\ ~(m = []) /\
     (~(tls_hello_retry_request m) \/
      LENGTH ms = 1 /\ tls_hello_retry_request m)
     ==> s2n_hfr_bss1 rq
           (\a. if a = prf /\ ~(ms = []) then
                  s2n_absorbed (tls_p_H P a) ms [EvMsg F m] else [])
           m =
         (\a. if a = prf /\ ~(APPEND ms [m] = []) then
                s2n_absorbed (tls_p_H P a) (APPEND ms [m]) [] else [])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[FUN_EQ_THM; s2n_hfr_bss1] THEN X_GEN_TAC `a:num` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MP_TAC(SPECL [`rq:num->byte`; `prf:num`; `a:num`] S2N_HFR_HASH_UPDATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `(a:num) = (prf:num)` THENL
   [ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; S2N_ABSORBED_NIL] THEN
    MATCH_MP_TAC S2N_L972_BSS_EQ THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[]]);;

let l972_bss0t = `(\a. if a = alg /\ ~(ms = [])
                  then s2n_absorbed (tls_p_H (P:tls_prims) a) ms [EvMsg F m]
                  else []):num->byte list`;;

let l972_bss1t = `(\a. if a = alg /\ ~(APPEND ms [m:byte list] = [])
                  then s2n_absorbed (tls_p_H (P:tls_prims) a) (APPEND ms [m])
                    []
                  else []):num->byte list`;;

let S2N_L972_INT_HASHES = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (ka:int64) (kl:num) (P:tls_prims) (conn:int64) (ms:(byte list)list)
    (m:byte list) (hs:int64) (ctx:num->int64) (cf:bool) (alg:num)
    (rq:num->byte) (wa:num) (wr:bool) (s:armstate).
     (alg = 4 \/ alg = 5) /\
     ~(ms = []) /\ ~(m = []) /\
     (~(tls_hello_retry_request m) \/
      LENGTH ms = 1 /\ tls_hello_retry_request m) /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__hashes))) s = hs /\
     ~(hs = word 0) /\
     read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
     s2n_evp_mds_gcc13_O2 mds /\
     tls_suite_prf (s2n_conn_suite conn s) = alg /\
     ALL (\a. read (memory :> bytes8 (word_add conn
            (word (s2n_connection__handshake__required_hash_algs + a)))) s =
              rq a) [1; 2; 3; 4; 5; 6; 7] /\
     ALL (\a. ~(rq a = word 0) <=> a = alg) [1; 2; 3; 4; 5; 6; 7] /\
     s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq
       (\a. if a = alg /\ ~(ms = []) then
              s2n_absorbed (tls_p_H P a) ms [EvMsg F m] else [])
       m wa wr ka kl s /\
     (let ini = read (memory :> bytes64 (word_add conn
                (word s2n_connection__initial))) s in
      ?ictx ikctx octx okctx mkey.
        s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P)
          (read (memory :> bytes(ka,kl)) s)
          (word_add ini (word s2n_crypto_parameters__client_record_mac))
          ictx ikctx octx okctx 0 mkey s /\
        ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
            [ictx; ikctx; octx; okctx])
     ==> s2n_int_hashes pc mds mdr ka kl P conn (APPEND ms [m]) [] s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`P:tls_prims`; `rq:num->byte`; `ms:(byte list)list`;
                `m:byte list`; `alg:num`] S2N_L972_BSS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\a. if a = alg /\ ~(APPEND ms [m:byte list] = [])
         then s2n_absorbed (tls_p_H (P:tls_prims) a) (APPEND ms [m]) []
         else []) 0 = []` ASSUME_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `~(0 = alg)` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `alg = 4 \/ alg = 5` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
            `mdr:num->int64->num->byte list->bool`; `hs:int64`;
            `ctx:num->int64`; `cf:bool`; `alg:num`; `rq:num->byte`;
            l972_bss0t; `m:byte list`; `wa:num`; `wr:bool`; `ka:int64`;
              `kl:num`;
            `s:armstate`; l972_bss1t] S2N_HFR_FIN_REPR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wa':num` (X_CHOOSE_THEN `wr':bool` ASSUME_TAC))
    THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> t = `wa':num`)) (concl th)
    then ASSUME_TAC(MATCH_MP S2N_HFR_CTXS_LAMBDA th) else NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HFR_HH_INV o check (fun th ->
    can (find_term (fun t -> t = `wa':num`)) (concl th))) THEN
  REWRITE_TAC[s2n_int_hashes; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_rel_hash_fl] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> try fst(dest_const t) =
        "s2n_hmac_keyed_gcc13_O2" with _ -> false)) (concl th) then MP_TAC th
        else NO_TAC) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MESON_TAC[]]);;


(* ---- l972_a0_after_pre.ml ---- *)
(* the frame lemma of the registers X18 and X30 and the frame simplification *)
let () = hfr_frame_states := (`s:armstate`,`s':armstate`);;
let S2N_L972_FRAME_BYTES_R2 = hfr_mk_frame_bytes `[X18; X30]`;;
let l972_frame_simp_tac : tactic = fun (asl,w) ->
  let fr = hfr_find_frame_ss asl in
  let fr' = REWRITE_RULE[MAP; CONJUNCT1 MAYCHANGE; SEQ_ID] fr in
  (FIRST_X_ASSUM(fun th -> if th = fr then ALL_TAC else NO_TAC) THEN
   ASSUME_TAC fr') (asl,w);;

let l972_proj_defs =
  [tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest;
   tls_g_S; tls_g_inp; APPEND_NIL];;

let l972_fnd (asl:(string*thm) list) (c:term) : thm =
  try snd (find (fun (_,t) -> concl t = c) asl)
  with Failure _ -> failwith ("l972_fnd: " ^ string_of_term c);;

(* ---- l972_a0_after_frame.ml ---- *)
(* the frame of the lift from the frame of the glue *)

let l972_sub_leaf_tac =
  let cont_tac =
    ALLOC_CONTAINED_TAC ORELSE
    (REWRITE_TAC[S2N_L972_SUBSUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC) ORELSE
    (MATCH_MP_TAC S2N_HFR_SUBWIN THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let l972_sub_tac idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> l972_sub_leaf_tac g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let l972_frame_goal_tac : tactic =
  fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    let tr = snd(find (is_frame_between s s' o snd) asl) in
    let fc = rator(rator w) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    (MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; l972_sub_tac idem]) (asl,w);;

let l972_after_ex_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972_after_ex_tac: no assumption " ^ name)
        in
    let mk blk sub contained_th =
      let exb = fnd "ex" (fun c -> c =
        mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                            mk_comb(`contained:int64#num->int64#num->bool`,
                              blk)),
                            `regions:(int64#num)list`)) in
      MATCH_MP S2N_HFR_EX_SUB (CONJ exb contained_th) in
    let ctac tm tac = TAC_PROOF((hfr_nov_asl asl, tm), tac) in
    let c1 = ctac `contained (hs:int64,392) (hs,496)` hfr_cont_leaf in
    let c2 = ctac `contained (word_add (conn:int64) (word 1896),13)
      (conn,4280)` hfr_cont_leaf in
    let c3 = ctac `contained (iodata:int64,val(hwm:int32))
      (iodata,val(hsize:int32))` hfr_cont_leaf in
    let c4 = ctac `contained (word_add (conn:int64) (word 2032),4) (conn,4280)`
      hfr_cont_leaf in
    let c5 = ctac `contained (word_add (conn:int64) (word 1776),13)
      (conn,4280)` hfr_cont_leaf in
    let c6 = ctac `contained (obdata:int64,val(ohwm:int32))
      (obdata,val(osize:int32))` hfr_cont_leaf in
    let th1 = mk `(hs:int64,496)` `(hs:int64,392)` c1 in
    let th2 = mk `(conn:int64,4280)` `(word_add (conn:int64) (word 1896),13)`
      c2 in
    let th3 = mk `(iodata:int64,val(hsize:int32))`
      `(iodata:int64,val(hwm:int32))` c3 in
    let th4 = mk `(conn:int64,4280)` `(word_add (conn:int64) (word 2032),4)` c4
      in
    let th5 = mk `(conn:int64,4280)` `(word_add (conn:int64) (word 1776),13)`
      c5 in
    let th6 = mk `(obdata:int64,val(osize:int32))`
      `(obdata:int64,val(ohwm:int32))` c6 in
    MAP_EVERY ASSUME_TAC [th1; th2; th3; th4; th5; th6] (asl,w);;

let l972_after_live_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972_after_live_tac: no assumption " ^ name)
        in
    let ctac tm tac = TAC_PROOF((hfr_nov_asl asl, tm), tac) in
    let mk blk sub contained_th =
      let m = fnd "mem" (fun c -> c =
        mk_comb(mk_comb(`MEM:(int64#num)->(int64#num)list->bool`, blk),
                                              `(live:H->(int64#num)list) h1`))
                                                in
      MATCH_MP S2N_HFR_EX_SUB (CONJ (MATCH_MP S2N_HFR_MEM_EX m) contained_th)
        in
    let c1 = ctac `contained (hs:int64,392) (hs,496)` hfr_cont_leaf in
    let c2 = ctac `contained (word_add (conn:int64) (word 1896),13)
      (conn,4280)` hfr_cont_leaf in
    let c3 = ctac `contained (iodata:int64,val(hwm:int32))
      (iodata,val(hsize:int32))` hfr_cont_leaf in
    let c4 = ctac `contained (word_add (conn:int64) (word 2032),4) (conn,4280)`
      hfr_cont_leaf in
    let c5 = ctac `contained (word_add (conn:int64) (word 1776),13)
      (conn,4280)` hfr_cont_leaf in
    let c6 = ctac `contained (obdata:int64,val(ohwm:int32))
      (obdata,val(osize:int32))` hfr_cont_leaf in
    MAP_EVERY ASSUME_TAC
      [mk `(hs:int64,496)` `(hs:int64,392)` c1;
       mk `(conn:int64,4280)` `(word_add (conn:int64) (word 1896),13)` c2;
       mk `(iodata:int64,val(hsize:int32))` `(iodata:int64,val(hwm:int32))` c3;
       mk `(conn:int64,4280)` `(word_add (conn:int64) (word 2032),4)` c4;
       mk `(conn:int64,4280)` `(word_add (conn:int64) (word 1776),13)` c5;
       mk `(obdata:int64,val(osize:int32))` `(obdata:int64,val(ohwm:int32))`
         c6]
         (asl,w);;

(* ---- l972_a0_after_regs.ml ---- *)
(* the registers that the glue keeps: the frame of the glue changes the      *)
(* registers permitted by the ABI, X18 and X30 only                          *)

let l972_regs_keep_th (c:term) : thm =
  let stm = subst [c,`RR:(armstate,int64)component`]
   `!(W:(int64#num)list) (s:armstate) s'.
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (RR:(armstate,int64)component) s' = read RR s` in
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,int64)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    if is_comb cs && (try fst(dest_const(fst(strip_comb cs))) = "MAP"
                      with Failure _ -> false) then
      (MP_TAC(ISPECL [c; rand cs; s; s'] (CONJUNCT1
        MAYCHANGE_REGIONS_PRESERVES))
       THEN ANTS_TAC THENL
        [CONJ_TAC THENL [ORTHOGONAL_COMPONENTS_TAC; ACCEPT_TAC mth];
         DISCH_THEN ACCEPT_TAC]) (asl,w)
    else
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  prove(stm,
    GEN_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(!s s'. (R:armstate->armstate->bool) s s' ==>
       read (RR:(armstate,int64)component) s' = read RR s)
      ==> (!s s'. R s s' ==> read RR s' = read RR s)`) THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let l972_regs_keep_ths =
  map (fun r -> (r, l972_regs_keep_th r))
    [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`; `X27`; `X28`;
     `X29`; `SP`];;

(* ---- l972_a0_after_regs2.ml ---- *)
(* the registers, the loaded code and the saved registers at the return *)

let l972_loaded_tac : tactic =
  fun (asl,w) ->
    let l = `s2n_tls_libs2n_gcc13_O2_mc` in
    let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
    let n = rhs(concl lth) in
    let pre = snd(find (fun (_,t) -> concl t =
      `aligned_bytes_loaded s (word pc:int64) s2n_tls_libs2n_gcc13_O2_mc`)
      asl) in
    let th1 = MP (SPECL [l; n] aligned_bytes_loaded_update) lth in
    let th2 = SPECL [`s:armstate`; `word pc:int64`] th1 in
    let th3 = SPEC `s':armstate` (MP th2 pre) in
    (MATCH_MP_TAC th3 THEN l972x_keep_tac S2N_L972_FRAME_BYTES_R2) (asl,w);;

let l972_regs_post_tac : tactic = fun (asl,w) ->
  let fr = hfr_find_frame asl in
  let wl = hfr_frame_regions fr in
  let keeps = map (fun (r,th) ->
    MP (REWRITE_RULE [MAP]
          (SPECL [wl; `s:armstate`; `s':armstate`] th)) fr)
    l972_regs_keep_ths in
  (REWRITE_TAC[s2n_imw_regs] THEN REPEAT CONJ_TAC THEN
   FIRST [l972_loaded_tac;
          (REWRITE_TAC keeps THEN FIRST_ASSUM ACCEPT_TAC);
          l972x_keep_tac S2N_L972_FRAME_BYTES_R2]) (asl,w);;

(* ---- l972_a0_after_fail.ml ---- *)
(* the failure exits of the tail *)

let l972_inv_abs_tac : tactic = fun (asl,w) ->
  let inv = snd(find (fun (_,t) -> try
    fst(dest_const(fst(strip_comb(concl t)))) = "s2n_drv_inv" with
    Failure _ -> false) asl) in
  let th = REWRITE_RULE [s2n_drv_inv; s2n_drv_core] inv in
  let cs = CONJUNCTS th in
  let pick nm = find (fun t -> try
    fst(dest_const(fst(strip_comb(concl t)))) = nm with Failure _ -> false) cs
      in
  MAP_EVERY ASSUME_TAC [pick "tls_inv_abs"; pick "tls_head_ok"] (asl,w);;

let l972_fail_step_tac : tactic =
  EXISTS_TAC `s2n_imw_with_S (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp)
                (S:byte list)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMW_STEP_FAILED_S THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[tls_g_S; TLS_IS_PREFIX_REFL];
      REWRITE_TAC[tls_g_S] THEN
      FIRST_ASSUM(fun th ->
        if (try lhs(concl th) = `S:byte list` &&
                fst(dest_const(fst(strip_comb(rhs(concl th))))) = "tls_g_wire"
            with Failure _ -> false)
        then GEN_REWRITE_TAC LAND_CONV [th] THEN
             REWRITE_TAC[TLS_IS_PREFIX_REFL]
        else NO_TAC)];
    REWRITE_TAC[S2N_IMW_WITH_S_FIELDS; tls_g_inp] THEN
    l972x_keep_tac S2N_L972_FRAME_BYTES_R2;
    REWRITE_TAC[S2N_IMW_WITH_S_FIELDS; tls_g_S] THEN
    l972x_keep_tac S2N_L972_FRAME_BYTES_R2];;

(* the exits at the offset 1024 (the key schedule failed) and 1040 *)
let l972_d2_tac : tactic =
  DISJ2_TAC THEN DISJ2_TAC THEN
  CONJ_TAC THENL [DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [l972_regs_post_tac; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  l972_fail_step_tac;;

(* ---- l972_a0_after_heap.ml ---- *)
(* the heap of the glue post: h' with the carved representation *)

let l972_carve_bl =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`;;

(* the six block pointers are pairwise different (their blocks are apart) *)
let l972_ne_tac : tactic = fun (asl,w) ->
  let sz = map (subst [`val(hsize:int32)`,`hsz:num`;
                       `val(osize:int32)`,`osz:num`]) l972_blk_sizes in
  let pairs = (let rec pairs l = match l with
      [] -> []
    | x::t -> map (fun y -> (x,y)) t @ pairs t in
    pairs (zip l972_blk_ptrs sz)) in
  let pos_tac (x:term) : tactic =
    if is_numeral x then ARITH_TAC
    else if x = `val(hsize:int32)` then
      FIRST_ASSUM(fun th -> if concl th = `17413 <= val (hsize:int32)` then
        MP_TAC th THEN ARITH_TAC else NO_TAC)
    else
      FIRST_ASSUM(fun th -> if concl th = `22 <= val (osize:int32)` then
        MP_TAC th THEN ARITH_TAC else NO_TAC) in
  let ne ((a,an),(b,bn)) =
    let g = mk_neg(mk_eq(a,b)) in
    TAC_PROOF((asl,g),
      MATCH_MP_TAC(SPECL [a; an; b; bn] S2N_L972_NOV_NE) THEN
      REPEAT CONJ_TAC THENL
       [pos_tac an; pos_tac bn;
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                FIRST_ASSUM ACCEPT_TAC)]]) in
  let ths = List.concat (map (fun (x,y) ->
    let t = ne (x,y) in [t; MATCH_MP S2N_HFR_NE_SYM t]) pairs) in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

(* h' of the carved model is a heap of the allocator with the blocks live *)
let l972_heap_tac : tactic = fun (asl,w) ->
  let carves = list_mk_icomb "s2n_hsee_carves_repr"
    [`heap_repr:H->armstate->bool`; `live:H->(int64#num)list`; l972_carve_bl]
      in
  let hr = snd(find (fun (_,t) -> try
    let c = concl t in
    c = list_mk_comb(carves, [`h':H`; `s':armstate`]) with Failure _ -> false)
    asl) in
  let pw = TAC_PROOF((asl, subst [l972_carve_bl,`bl:(int64#num)list`]
    `PAIRWISE (\x y:int64. ~(x = y)) (MAP FST (bl:(int64#num)list))`),
    REWRITE_TAC[MAP; PAIRWISE; ALL; FST] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[ALL] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM(fun th ->
             if is_neg(concl th) then ACCEPT_TAC (MATCH_MP S2N_HFR_NE_SYM th)
             else NO_TAC)]) in
  let rth = SPECL [l972_carve_bl; `heap_repr:H->armstate->bool`;
                   `live:H->(int64#num)list`; `h':H`; `s':armstate`]
              S2N_HSEE_CARVES_REPR in
  let both = EQ_MP (MP rth pw) hr in
  let fs = CONJUNCTS (CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
    (REWRITE_RULE[ALL] both)) in
  MAP_EVERY ASSUME_TAC fs (asl,w);;

let l972_d1_tac : tactic =
  DISJ2_TAC THEN DISJ1_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [l972_regs_post_tac; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h':H` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th))) THEN
  l972_ne_tac THEN
  l972_heap_tac THEN
  EXISTS_TAC `h':H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_drv_blocked_type] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN (fun th -> REWRITE_TAC[th])) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  l972_fail_step_tac;;

(* ---- l972_a0_after_d0.ml ---- *)
(* the success exit of the tail *)

let l972_ag_thm (asl:(string*thm) list) : thm =
  let fr = hfr_find_frame asl in
  let wl = hfr_frame_regions fr in
  let tm = hfr_ag_term wl in
  TAC_PROOF((asl, tm),
    X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun nv ->
      let ag = MP (REWRITE_RULE [MAP]
                    (ISPECL [wl; `a:int64`; `1`; `s:armstate`; `s':armstate`]
                       S2N_L972_FRAME_BYTES_R2))
                  (CONJ nv fr) in
      REWRITE_TAC[bytes8; COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; ag;
                  REWRITE_RULE [READ_COMPONENT_COMPOSE] ag]));;

let l972_heap_keep_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972_heap_keep_tac: no assumption " ^ name)
        in
    let am = fnd "am" (fun c -> c = `allocator_model (regions:(int64#num)list)
      align
        (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
        (alloc:H->num->int64#H) (free:H->int64->H)`) in
    let hr = fnd "hr" (fun c -> c = `(heap_repr:H->armstate->bool) h1 s`) in
    let ag = l972_ag_thm asl in
    let fr = hfr_find_frame asl in
    let wl = hfr_frame_regions fr in
    let win = TAC_PROOF((asl,
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        `\w:int64#num. ALL (nonoverlapping w) (regions:(int64#num)list) \/
                       EX (contained w) ((live:H->(int64#num)list) h1)`), wl)),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      FIRST [DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
             DISJ1_TAC THEN l972x_nov_all]) in
    ACCEPT_TAC (MATCH_MP S2N_HSL_HEAP_KEEP (CONJ am (CONJ hr (CONJ win ag))))
      (asl,w);;

let l972_d0_top : tactic =
  DISJ1_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [l972_regs_post_tac; ALL_TAC] THEN
  EXISTS_TAC `h1:H` THEN
  CONJ_TAC THENL [l972_heap_keep_tac; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

(* the message number of the final state, the machine, the position facts *)
let l972_d0_mn : tactic =
  FIRST_ASSUM(fun th ->
    if (try lhs(concl th) = `read (memory :> bytes32 (word_add conn
                              (word 2032))) s'`
        with Failure _ -> false) &&
       (try can (find_term (fun x -> is_const x && fst(dest_const x) =
         "s2n_advance_message_next_gcc13_O2")) (rhs(concl th)) with Failure _
           -> false)
    then MP_TAC th else NO_TAC) THEN
  hfr_rw [`sm = word 2:int32`; `cmode = word 0:int32`;
          `htype = word t0:int32`; `mn = word m0:int32`] THEN
  DISCH_THEN ACCEPT_TAC;;

let S2N_L972_MEASURE = prove
 (`!(inp:byte list) (a:int32) (b:int32) (n:num).
     val a < 30 /\ b = word (val a + 1) /\ 32 * LENGTH inp + (32 - val a) = n
     ==> 32 * LENGTH inp + (32 - val b) < n`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `(val(a:int32) + 1) MOD 2 EXP 32 = val a + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let l972_d0_measure : tactic =
  fun (asl,w) ->
    let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972_d0_measure: no assumption " ^ name) in
    let a0 = fnd "mn s'" (fun c -> try lhs c = `read (memory :> bytes32
        (word_add conn (word 2032))) s'` &&
        can (find_term (fun x -> is_const x && fst(dest_const x) =
         "s2n_advance_message_next_gcc13_O2")) (rhs c) with Failure _ -> false)
           in
    let nx = fnd "next" (fun c -> c = `s2n_advance_message_next_gcc13_O2
       (word 2) (word 0) (val (htype:int32)) (val (mn:int32)) = val mn + 1`) in
    let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
    let cmw = fnd "cmode" (fun c -> c = `cmode = word 0:int32`) in
    let a1 = REWRITE_RULE [smw; cmw; nx] a0 in
    let me = fnd "measure" (fun c -> try
      lhs c = `s2n_drv_measure conn (TlsGhost ss tr [EvMsg F m] ri ro R rest S
        inp) s` with Failure _ -> false) in
    let me1 = REWRITE_RULE [s2n_drv_measure; tls_g_inp] me in
    let geqs = hfr_geqs asl in
    let me2 = REWRITE_RULE geqs me1 in
    let mlt = fnd "mn<30" (fun c -> c = `val (mn:int32) < 30`) in
    let th = MP (SPECL [`inp:byte list`; `mn:int32`;
                        `word (val (mn:int32) + 1):int32`; `n:num`
                       ] S2N_L972_MEASURE)
      (CONJ mlt (CONJ (REFL `word (val (mn:int32) + 1):int32`) me2)) in
    (REWRITE_TAC[s2n_drv_measure; S2N_IMW_DONE_FIELDS; tls_g_inp; a1] THEN
     ACCEPT_TAC th) (asl,w);;

(* ---- l972_a0_after_kb.ml ---- *)
(* the kept parts of the invariant at the final state *)

let l972_kblind_args =
  [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`; `sk:num`;
   `130960`; `stackpointer:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ka:int64`; `kl:num`; `blocked:int64`; `io:int64`; `iol:num`;
   `eloc:int64`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`;
   `pkv:num->int64->num option`; `mds:num->int64`;
   `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
   `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C option`;
   `kv:num->int64->kex_obj option`; `P:tls_prims`; `cfg:tls_cfg`;
   `conn:int64`; `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`;
   `inpf:num->byte list`; `outpf:num->byte list`; `h1:H`;
   `TlsGhost ss tr [EvMsg F m] ri ro R rest S inp`;
   `s:armstate`; `s':armstate`];;

let l972_kblind_gen_tac (lem:thm) (extra:thm list) : tactic =
  fun (asl,w) ->
    let kb = SPECL l972_kblind_args lem in
    let (ant,_) = dest_imp (concl kb) in
    let cs = conjuncts ant in
    let ag_kind = l972_ag_thm asl in
    let geqs = hfr_geqs asl in
    let prove_premise c =
      try snd (find (fun (_,t) -> concl t = c) asl)
      with Failure _ ->
        if is_forall c then
          TAC_PROOF((asl,c),
            X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
            MP_TAC(SPEC `a:int64` ag_kind) THEN
            ANTS_TAC THENL
             [FIRST_ASSUM(fun th ->
                if hfr_is_app "ALL" (concl th) &&
                   can (find_term (fun t -> t = `s2n_l972_W`)) (concl th) then
                  MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                          (REWRITE_RULE (geqs @ [s2n_l972_W; ALL]) th))
                else NO_TAC) THEN
              REWRITE_TAC[ALL] THEN
              REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN
              FIRST [FIRST_ASSUM ACCEPT_TAC;
                     (* the window of the glue is in that of the lift *)
                     (FIRST_ASSUM(fun th ->
                        if hfr_is_app "nonoverlapping" (concl th) &&
                           can (find_term (fun t -> t = `sk + 130960`))
                             (concl th)
                        then
                          (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                           MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
                           EXISTS_TAC (rand(concl th)) THEN
                           CONJ_TAC THENL
                            [REWRITE_TAC[S2N_L972_SUBSUB] THEN
                             CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
                             MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN
                             CONJ_TAC THEN ARITH_TAC;
                             ACCEPT_TAC th])
                        else NO_TAC))];
              DISCH_THEN ACCEPT_TAC])
        else
          TAC_PROOF((asl,c),
            REWRITE_TAC[s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
                        ALL; ALL_APPEND] THEN
            REPEAT CONJ_TAC THEN
            FIRST [FIRST_ASSUM ACCEPT_TAC; l972x_nov_close; l972x_nov_all]) in
    let cnt = ref 0 in
    let rec prove_conj c =
      if is_conj c then
        (let l = prove_conj (lhand c) in CONJ l (prove_conj (rand c)))
      else (incr cnt;
            try prove_premise c
            with Failure m ->
              failwith ("l972_kblind_gen_tac: premise " ^ string_of_int !cnt ^
                        ": " ^ m)) in
    ignore cs;
    ASSUME_TAC (MP kb (prove_conj ant)) (asl,w);;

let S2N_L972_BIT2_251 = prove
 (`!f:byte. ~bit 2 (word_and f (word 251))`,
  GEN_TAC THEN BITBLAST_TAC);;

(* the flags byte of out after the wipe: the bits 0 and 1 as they were, the *)
(* bit 2 (tainted) clear                                                    *)
let l972_oflags_tac : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let post = snd (find (fun (_,t) -> concl t = `read (memory :> bytes8
      (word_add conn (word 1788))) s' = word_and ofl (word 251)`) asl) in
  let g = `s2n_l972k_oflags conn s s'` in
  let th = TAC_PROOF((asl,g),
    REWRITE_TAC[s2n_l972k_oflags; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC (post :: geqs @ [S2N_HFR_BIT251; S2N_L972_BIT2_251])) in
  ASSUME_TAC th (asl,w);;

(* the generic keep: the reads of the final state outside the frame of the  *)
(* glue are those of the entry state, and the region at the return is that  *)
(* of the entry for the decoders                                            *)
let l972a_keep_round (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let reads = hfr_inner_reads `s':armstate` w in
    let eqs = mapfilter (fun r -> l972x_agree_eq flem fr asl r) reads in
    if eqs = [] then failwith "l972a_keep_round: no progress" else
    GEN_REWRITE_TAC DEPTH_CONV (eqs @ hfr_geqs asl) (asl,w);;

let l972a_keep_iter_tac (flem:thm) : tactic =
  TRY hfr_post_rw_tac THEN REPEAT (l972a_keep_round flem);;

let l972a_keep_dec (flem:thm) : tactic =
  l972a_keep_iter_tac flem THEN
  (fun (asl,w) -> GEN_REWRITE_TAC DEPTH_CONV (hfr_dec_eqs asl) (asl,w));;

let l972a_atom_generic (flem:thm) : tactic = fun g ->
  (FIRST [FIRST_ASSUM ACCEPT_TAC;
          (l972a_keep_dec flem THEN FIRST_ASSUM ACCEPT_TAC)]) g;;

let l972a_atom_generic2 (flem:thm) (facts:thm list) : tactic = fun g ->
  (FIRST [l972a_atom_generic flem;
          (hfr_triv_tac facts THEN l972a_atom_generic flem)]) g;;

let l972_kept_defs =
  [s2n_l972k_kept1; LET_DEF; LET_END_DEF];;

let l972_kept_facts_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hfr_is_app "s2n_l972k_kept1" (concl th) &&
       can (find_term (fun x -> x = `s':armstate`)) (concl th) then
      MAP_EVERY ASSUME_TAC
        (hfr_conjs (REWRITE_RULE (l972_kept_defs @ [APPEND_NIL; ALL]) th))
    else NO_TAC);;

let l972_inv_unfold_defs = hfr_inv_defs @ [s2n_drv_inv; s2n_drv_core;
  s2n_drv_mem; s2n_drv_int_core; s2n_drv_secrets; s2n_srv_pos_ok;
  s2n_srv_hs_in; s2n_cfg_rel; s2n_srv_io_state; s2n_srv_io_sending;
  s2n_srv_io_ro; s2n_srv_fl_pos; s2n_srv_fl_nc; s2n_int_noprot;
  s2n_srv_io_ccs];;

(* the configuration relation at the final state *)
let l972_pkv_eq_tac : tactic = hfr_pkv_eq_tac;;

let l972_cfg_facts_tac : tactic = fun (asl,w) ->
  let th = snd (find (fun (_,t) ->
    hfr_has_head "s2n_cfg_rel" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let th' = REWRITE_RULE (l972_inv_unfold_defs @ [APPEND_NIL; ALL]) th in
  MAP_EVERY ASSUME_TAC (hfr_conjs th') (asl,w);;

(* ---- l972_a0_after_trace.ml ---- *)
(* the facts of the trace with the message appended, as rewriting facts *)

let l972_facts2_tac : tactic = fun (asl,w) ->
  let th = SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
                  `m:byte list`; `rs:tls_server_record_event list`]
                 S2N_L972_A0_FACTS in
  let ante = fst (dest_imp (concl th)) in
  let ths = map (fun c ->
    snd (find (fun (_,t) -> concl t = c) asl)) (conjuncts ante) in
  let facts = MP th (end_itlist CONJ ths) in
  MAP_EVERY ASSUME_TAC (CONJUNCTS facts) (asl,w);;

let l972_trace_facts_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_trace_facts: no assumption " ^ name) in
  let mne = fnd "m<>[]" (fun c -> c = `~(m:byte list = [])`) in
  let nsh = fnd "~SH" (fun c -> c = `~(HD (m:byte list) =
    tls_msg_server_hello)`) in
  let nfn = fnd "~Fin" (fun c -> c = `~(HD (m:byte list) = tls_msg_finished)`)
    in
  let hrr = fnd "hrr<=>" (fun c -> c = `tls_has_hrr (tls_ev_msgs (tr:tls_ev
    list)) <=> val (htype:int32) = 51`) in
  let l35 = fnd "35" (fun c -> c = `val (htype:int32) = 35 ==> 2 <= LENGTH
    (tls_ev_msgs (tr:tls_ev list))`) in
  let l51 = fnd "51" (fun c -> c = `val (htype:int32) = 51 ==> 4 <= LENGTH
    (tls_ev_msgs (tr:tls_ev list))`) in
  let t3551 = fnd "t" (fun c -> c = `val (htype:int32) = 35 \/ val htype = 51`)
    in
  let len2 = TAC_PROOF((asl, `2 <= LENGTH (tls_ev_msgs (tr:tls_ev list))`),
    DISJ_CASES_TAC t3551 THENL
     [MP_TAC (MP l35 (ASSUME `val (htype:int32) = 35`)) THEN ARITH_TAC;
      MP_TAC (MP l51 (ASSUME `val (htype:int32) = 51`)) THEN ARITH_TAC]) in
  let len4 = TAC_PROOF((asl, `tls_has_hrr (tls_ev_msgs (tr:tls_ev list)) ==> 4
    <= LENGTH (tls_ev_msgs tr)`),
    REWRITE_TAC[hrr] THEN DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN NO_TAC
      ORELSE
    (REWRITE_TAC[hrr] THEN DISCH_TAC THEN MP_TAC(MP l51 (ASSUME `val
      (htype:int32) = 51`)) THEN ARITH_TAC)) in
  let ma = MP (SPECL [`tls_ev_msgs (tr:tls_ev list)`; `m:byte list`]
    S2N_L972_MS_APPEND)
    (end_itlist CONJ [mne; nsh; nfn; len2; len4]) in
  let [f_sent; f_nfin; f_suite; f_hrr; f_pref] = CONJUNCTS ma in
  let rw th = INST [`false`,`r:bool`] (REWRITE_RULE[GSYM
    TLS_EV_MSGS_APPEND_MSG] th) in
  let nf0 = fnd "nfin0" (fun c -> c = `tls_nfin (tls_ev_msgs (tr:tls_ev list))
    = 0`) in
  let f_nfin0 = REWRITE_RULE[nf0] f_nfin in
  MAP_EVERY ASSUME_TAC (map rw [f_sent; f_nfin; f_nfin0; f_suite; f_hrr;
    f_pref]) (asl,w);;

let l972_tfacts_of (asl:(string*thm) list) : thm list =
  (* the equations of the trace facts for the final state *)
  let is_tf (_,t) =
    let c = concl t in
    (is_eq c &&
     (let l = lhand c in
      can (find_term (fun x -> x = `APPEND tr [EvMsg false m]`)) l)) ||
    (can (find_term (fun x -> x = `APPEND tr [EvMsg false m]`)) c &&
     (is_eq c || is_neg c))  in
  (* the count of Finished messages is 0 for both traces: one rule only *)
  let not_nfin_eq (_,t) =
    concl t <> `tls_nfin (tls_ev_msgs (APPEND tr [EvMsg false m])) =
                tls_nfin (tls_ev_msgs tr)` in
  let nf0 = filter (fun (_,t) ->
    concl t = `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0`) asl in
  map snd (filter not_nfin_eq (filter is_tf asl) @ nf0);;

(* ---- l972_a0_after_lemmas2.ml ---- *)
(* the fields of the connection and the position after the message          *)

let s2n_l972_fields_stmt =
 `!(conn:int64) (tr:tls_ev list) (m:byte list) (s:armstate) (s':armstate).
     s2n_srv_fields_in conn tr s /\
     s2n_srv_fl_pos conn tr [EvMsg F m] s /\
     ~(m = []) /\ ~(HD m = tls_msg_server_hello) /\
     (let t = val(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s)
      and mn = val(read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s) in
      mn + 1 < LENGTH (tls13_handshake_gcc13_O2 t)) /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__mode))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__mode))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__negotiate_in_use))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__negotiate_in_use))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__actual_protocol_version))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__actual_protocol_version))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s' =
     word(val(read (memory :> bytes32 (word_add conn
            (word s2n_connection__handshake__message_number))) s) + 1)
     ==> s2n_srv_fields_in conn (APPEND tr [EvMsg F m]) s' /\
         s2n_srv_pos_ok conn s'`;;

let S2N_L972_FIELDS = prove(s2n_l972_fields_stmt,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; s2n_srv_fl_pos; s2n_srv_fl_nc;
              s2n_srv_pos_ok; LET_DEF; LET_END_DEF; NOT_CONS_NIL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ABBREV_TAC `sm0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s)` THEN
  ABBREV_TAC `t0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__handshake_type))) s)` THEN
  ABBREV_TAC `mn0 = val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__message_number))) s)` THEN
  SUBGOAL_THEN `sm0 = 2` ASSUME_TAC THENL
   [ASM_CASES_TAC `sm0 = 2` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in not (is_imp c) &&
      can (find_term (fun t -> t = `APPEND tr [EvMsg F m]`)) c &&
      can (find_term (fun t -> t = `s2n_rel_progress`)) c)) THEN
    ASM_REWRITE_TAC[s2n_rel_progress; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `sm0 = 2` then MP_TAC th
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th ->
      concl th = `t0 = 35 \/ t0 = 51`)) THEN
    REWRITE_TAC[S2N_HFR_LEN_35; S2N_HFR_LEN_51] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s):int32 =
                word 2` ASSUME_TAC THENL
   [MP_TAC(ISPEC `(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__state_machine))) s):int32`
            WORD_VAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word (mn0 + 1):int32) = mn0 + 1` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `mn0 + 1 < LENGTH (tls13_handshake_gcc13_O2 t0)` THEN
    UNDISCH_TAC `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__message_number))) s' =
                word (mn0 + 1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
  REWRITE_TAC[MP (SPECL [`tls_ev_msgs tr`; `m:byte list`]
                        S2N_HFR_SENT_SH_APPEND)
                 (CONJ (ASSUME `~(m:byte list = [])`)
                       (ASSUME `~(HD (m:byte list) = tls_msg_server_hello)`))]
                         THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `mn0 + 1 < LENGTH (tls13_handshake_gcc13_O2 t0)` THEN
    UNDISCH_TAC `LENGTH (tls13_handshake_gcc13_O2 t0) <= 12` THEN ARITH_TAC;
    UNDISCH_TAC `s2n_rel_progress sm0 t0 (mn0 + 1)
                   (APPEND tr [EvMsg F m])` THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ARITH_TAC]);;

(* ---- l972_a0_after_fields.ml ---- *)
(* the fields of the connection and the position after the message *)

let S2N_L972_HD_NE_SH = prove
 (`!m:byte list. (HD m = tls_msg_encrypted_extensions \/
                  HD m = tls_msg_certificate \/
                  HD m = tls_msg_certificate_verify)
                 ==> ~(HD m = tls_msg_server_hello)`,
  GEN_TAC THEN
  REWRITE_TAC[tls_msg_encrypted_extensions; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_server_hello] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* the message number after the call: advanced by one *)
let l972_mn_fact_tac : tactic = fun (asl,w) ->
  let fnd c = snd (find (fun (_,t) -> concl t = c) asl) in
  let post = snd (find (fun (_,t) -> can (term_match []
    `read (memory :> bytes32 (word_add conn (word 2032))) s' =
     word (s2n_advance_message_next_gcc13_O2 sm cmode (val htype) (val mn))`
    ) (concl t)) asl) in
  let sm = fnd `sm = word 2:int32` and cm = fnd `cmode = word 0:int32` in
  let adv = snd (find (fun (_,t) -> can (term_match []
    `s2n_advance_message_next_gcc13_O2 (word 2) (word 0) (val htype) (val mn)
     = val mn + 1`) (concl t)) asl) in
  ASSUME_TAC (REWRITE_RULE[sm; cm; adv] post) (asl,w);;

let S2N_L972_VAL_WORD2 = prove
 (`val(word 2:int32) = 2`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let l972_fields_facts_tac (flem:thm) : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let sm_eq = snd (find (fun (_,t) -> concl t = `sm = word 2:int32`) asl) in
  let hdne = MATCH_MP S2N_L972_HD_NE_SH
    (snd (find (fun (_,t) ->
       concl t = `HD m = tls_msg_encrypted_extensions \/
                  HD m = tls_msg_certificate \/
                  HD m = tls_msg_certificate_verify`) asl)) in
  let th = SPECL [`conn:int64`; `tr:tls_ev list`; `m:byte list`;
                  `s:armstate`; `s':armstate`] S2N_L972_FIELDS in
  let (ant,_) = dest_imp (concl th) in
  let prove_c c =
    if c = concl hdne then hdne else
    if hfr_has_head "s2n_srv_fl_pos" (ASSUME c) then
      TAC_PROOF((asl,c),
        REWRITE_TAC[s2n_srv_fl_pos; s2n_srv_fl_nc; LET_DEF; LET_END_DEF] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC (geqs @ [sm_eq; S2N_L972_VAL_WORD2; NOT_CONS_NIL]) THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
    else
    TAC_PROOF((asl,c),
      REWRITE_TAC (hfr_inv_defs @ geqs @ [WORD_ADD_0]) THEN
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_cl_imp;
             (l972a_keep_iter_tac flem THEN
              (fun (asl',w') ->
                 GEN_REWRITE_TAC DEPTH_CONV (hfr_geqs asl') (asl',w')) THEN
              FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC])]) in
  let ths = map prove_c (conjuncts ant) in
  let conc = MP th (end_itlist CONJ ths) in
  let conc' = REWRITE_RULE (hfr_inv_mid_defs @ [APPEND_NIL; ALL]) conc in
  MAP_EVERY ASSUME_TAC (CONJUNCTS conc @ hfr_conjs conc') (asl,w);;

(* ---- l972_a0_after_written.ml ---- *)
(* the written parts of the invariant at the final state: out, handshake.io,
   the ghost wire; transfer lemmas (statements as for a message in flight) *)

let S2N_L972W_OUT_NIL = prove
 (`!P (g:tls_ghost). tls_g_S g = tls_g_wire P g ==> tls_g_out P g = []`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_g_out] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUB_REFL; SUB_LIST_CLAUSES]);;

let S2N_L972W_BUFS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s <=>
     s2n_l972_int_bufs_keep conn live h s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__out)) live h s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
       live h s`,
  REWRITE_TAC[s2n_int_bufs; s2n_l972_int_bufs_keep; ALL] THEN
  CONV_TAC TAUT);;

let S2N_L972W_STUFFER = prove
 (`!(st:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_int_stuffer st live h s /\
     read (memory :> bytes64 st) s' = read (memory :> bytes64 st) s /\
     read (memory :> bytes32 (word_add st (word 8))) s' =
       read (memory :> bytes32 (word_add st (word 8))) s /\
     read (memory :> bytes32 (word_add st (word 24))) s' = word 0 /\
     read (memory :> bytes32 (word_add st (word 28))) s' = word 0 /\
     read (memory :> bytes32 (word_add st (word 32))) s' = word 0 /\
     (bit 0 (read (memory :> bytes8 (word_add st (word 36))) s') <=>
      bit 0 (read (memory :> bytes8 (word_add st (word 36))) s))
     ==> s2n_int_stuffer st live h s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; LE_REFL; LE_0] THEN
  ASM_MESON_TAC[]);;

let S2N_L972W_HIO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_int_hio conn live h ms s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s /\
     (bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s') <=>
      bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s)) /\
     (bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s') <=>
      bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s))
     ==> s2n_int_hio conn live h ms s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_L972W_INT_OUT = prove
 (`!pc (conn:int64) (live:H->(int64#num)list) (h:H) g g' (s:armstate)
    (s':armstate).
     s2n_int_out pc conn live h g s /\
     ~(read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s = word 0) /\
     read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s' =
     read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s /\
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 8))) s' =
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 8))) s /\
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 12))) s' =
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 12))) s /\
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 16))) s' =
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 16))) s /\
     read (memory :> bytes16 (word_add conn
        (word s2n_connection__max_outgoing_fragment_length))) s' =
     read (memory :> bytes16 (word_add conn
        (word s2n_connection__max_outgoing_fragment_length))) s /\
     read (memory :> bytes64 (word_add (read (memory :> bytes64
        (word_add conn (word s2n_connection__initial))) s')
        (word s2n_crypto_parameters__cipher_suite))) s' =
     word(pc + data_s2n_null_cipher_suite) /\
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 36))) s' = word 3
     ==> s2n_int_out pc conn live h g' s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && is_neg(lhand(concl th)) &&
       can (find_term (fun u -> u = `word 0:int64`)) (lhand(concl th))
    then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* the ghost state of the message in flight and the absorbed state *)
let l972_gs = `TlsGhost ss tr [EvMsg F m] ri ro R rest S inp`;;
let l972_gd = `TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S inp`;;

let l972_proj = [s2n_imw_done; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
  tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp];;

(* the facts about the absorbed ghost state: the wire, nothing to send, no
   handshake bytes left *)
let l972_ghost_facts_tac : tactic = fun (asl,w) ->
  let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
  let wr = fnd (fun c -> c = `S = tls_g_wire P (TlsGhost ss tr [EvMsg F m] ri
     ro R rest S inp)`) in
  let wr' = REWRITE_RULE[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro]
              wr in
  let wireD2 = TAC_PROOF((asl,
    `S = tls_g_wire P (TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S
      inp)`),
    REWRITE_TAC[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro; APPEND_NIL]
    THEN ACCEPT_TAC wr') in
  let lem = SPECL [`P:tls_prims`; l972_gd] S2N_L972W_OUT_NIL in
  let ant = TAC_PROOF((asl, fst(dest_imp(concl lem))),
    REWRITE_TAC[tls_g_S] THEN ACCEPT_TAC wireD2) in
  let outD = MP lem ant in
  let hbD = TAC_PROOF((asl,
    `tls_g_hb (TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S inp) =
     []`),
    UNDISCH_TAC `tls_g_hb (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) =
                 []` THEN
    REWRITE_TAC[tls_g_hb; tls_g_tr; tls_g_ri; TLS_EV_RECV_MSGS_APPEND_SENT]) in
  MAP_EVERY ASSUME_TAC [wireD2; outD; hbD] (asl,w);;

(* the abstract invariant and the head of the absorbed state *)
let S2N_L972W_INV_DONE_MSG = prove
 (`!P cfg (g:tls_ghost) (m:byte list).
     tls_inv_abs P cfg g /\ tls_g_fl g = [EvMsg F m] /\
     tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
       (tls_g_ro g)
     ==> tls_inv_abs P cfg (s2n_imw_done g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_inv_abs P cfg g` THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view; S2N_IMW_DONE_FIELDS;
              APPEND_NIL] THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; APPEND] THEN
  STRIP_TAC THEN EXISTS_TAC `st:tls_server_state` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972W_HEAD_DONE_MSG = prove
 (`!P cfg (g:tls_ghost) (m:byte list).
     tls_g_fl g = [EvMsg F m] /\ tls_g_hb g = []
     ==> tls_head_ok P cfg (s2n_imw_done g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TLS_HEAD_OK_NIL THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_hb]) THEN
  ASM_REWRITE_TAC[S2N_IMW_DONE_FIELDS; tls_hb; TLS_EV_RECV_MSGS_APPEND_SENT]);;

let l972_cl_inv_abs : tactic = fun (asl,w) ->
  let inv = snd (find (fun (_,t) -> concl t =
    `tls_inv_abs P cfg (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp)`) asl)
      in
  let ro = l972_fnd asl `tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F m]))
     ro` in
  let lem = ISPECL [`P:tls_prims`; `cfg:tls_cfg`;
    `TlsGhost ss tr [EvMsg F m] ri ro R rest S inp`; `m:byte list`]
    S2N_L972W_INV_DONE_MSG in
  let ant = TAC_PROOF((asl, fst(dest_imp(concl lem))),
    REWRITE_TAC[tls_g_fl; tls_g_tr; tls_g_ro] THEN
    REPEAT CONJ_TAC THEN FIRST [ACCEPT_TAC inv; REFL_TAC; ACCEPT_TAC ro]) in
  ACCEPT_TAC (REWRITE_RULE ([s2n_imw_done] @ l972_proj_defs) (MP lem ant))
    (asl,w);;

let l972_cl_head : tactic = fun (asl,w) ->
  let hb = l972_fnd asl `tls_g_hb (TlsGhost ss tr [EvMsg F m] ri ro R rest S
    inp) = []` in
  let lem = ISPECL [`P:tls_prims`; `cfg:tls_cfg`;
    `TlsGhost ss tr [EvMsg F m] ri ro R rest S inp`; `m:byte list`]
    S2N_L972W_HEAD_DONE_MSG in
  let ant = TAC_PROOF((asl, fst(dest_imp(concl lem))),
    REWRITE_TAC[tls_g_fl] THEN ACCEPT_TAC hb) in
  ACCEPT_TAC (REWRITE_RULE ([s2n_imw_done] @ l972_proj_defs) (MP lem ant))
    (asl,w);;

(* ---- l972_a0_after_closers.ml ---- *)
(* the dispatcher of the atoms of the invariant at the final state *)

let l972a_keep_dec0 (flem:thm) : tactic =
  REPEAT (l972a_keep_round flem) THEN
  (fun (asl,w) ->
     GEN_REWRITE_TAC DEPTH_CONV (hfr_dec_eqs asl @ hfr_geqs asl) (asl,w));;

let l972a_atom_generic0 (flem:thm) (facts:thm list) : tactic = fun g ->
  (FIRST [FIRST_ASSUM ACCEPT_TAC;
          (hfr_triv_tac facts THEN l972a_keep_dec0 flem THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC)]);
          (l972a_keep_dec0 flem THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC])]) g;;

let l972a_atom_conj (flem:thm) (facts:thm list) : tactic =
  hfr_triv_tac facts THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (l972a_keep_dec flem THEN hfr_cl_cleanup THEN
          REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_cl_imp])];;

let l972a_cl_stuffer (flem:thm) (facts:thm list) : tactic =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF; S2N_HFR_ADD_ADD] THEN
  REWRITE_TAC hfr_arith_lite THEN
  l972a_atom_conj flem facts;;

let l972a_atom_all (flem:thm) (facts:thm list) : tactic = fun g ->
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    hfr_cl_incomplete;
    l972a_atom_generic0 flem facts;
    l972a_atom_generic2 flem facts;
    l972a_atom_conj flem facts;
    (hfr_triv_tac facts THEN l972a_keep_dec flem THEN hfr_cl_pre_imp);
    l972a_cl_stuffer flem facts;
    (DISCH_TAC THEN l972a_keep_dec0 flem THEN REPEAT CONJ_TAC THEN
     FIRST_ASSUM ACCEPT_TAC);
    (hfr_cl_secrets_ch facts THEN l972a_atom_generic0 flem facts)] g;;

(* test a closer on the atoms (conclusions of the goals of a goalstack) with
   the assumptions of a given goal; prints the failing atoms *)

(* ---- l972_a0_after_closers2.ml ---- *)
(* the closers of the atoms of the invariant at the final state that the
   facts of the kept parts do not give: the ghost state, the cursors of out
   and handshake.io, the position fields (folded atoms) *)

let l972_post_ths (asl:(string*thm) list) : thm list =
  map (fun c -> l972_fnd asl c)
   [`read (memory :> bytes32 (word_add conn (word 1776))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1780))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1784))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1896))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1900))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1904))) s' = word 0:int32`];;

let l972_bits = prove
 (`!f:byte. (bit 0 (word_and f (word 251)) <=> bit 0 f) /\
            (bit 1 (word_and f (word 251)) <=> bit 1 f) /\
            ~bit 2 (word_and f (word 251))`,
  GEN_TAC THEN BITBLAST_TAC);;

let l972_cl_out : tactic = fun (asl,w) ->
  let outD = l972_fnd asl `tls_g_out P (TlsGhost ss (APPEND tr [EvMsg F m])
     [] ri ro R rest S inp) = []` in
  (REWRITE_TAC[s2n_srv_out; LET_DEF; LET_END_DEF] THEN
   REWRITE_TAC (outD :: l972_post_ths asl @
     [VAL_WORD_0; SUB_REFL; LE_REFL; S2N_RDLIST; bytelist_of_num])) (asl,w);;

let l972_cl_iost : tactic = fun (asl,w) ->
  let hbD = l972_fnd asl `tls_g_hb (TlsGhost ss (APPEND tr [EvMsg F m]) []
     ri ro R rest S inp) = []` in
  (REWRITE_TAC[s2n_srv_io_state; s2n_srv_hs_in; LET_DEF; LET_END_DEF;
               distinctness "list"] THEN
   REWRITE_TAC (hbD :: l972_post_ths asl @
     [VAL_WORD_0; SUB_REFL; LE_REFL; S2N_RDLIST; bytelist_of_num])) (asl,w);;

let l972_stuffer_closer (st:term) : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let fl_post = (if st = `word_add conn (word 1752):int64` then
    l972_fnd asl `read (memory :> bytes8 (word_add conn (word 1788))) s' =
      word_and ofl (word 251)`
   else l972_fnd asl `read (memory :> bytes8 (word_add conn (word 1908))) s'
      = word_and flb (word 251)`) in
  let inst = ISPECL [st; `live:H->(int64#num)list`; `h1:H`; `s:armstate`;
                     `s':armstate`] S2N_L972W_STUFFER in
  (MP_TAC inst THEN ANTS_TAC THENL
    [REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            (REWRITE_TAC geqs THEN REWRITE_TAC[fl_post; l972_bits] THEN
             NO_TAC);
            l972x_keep_tac S2N_L972_FRAME_BYTES_R2];
     DISCH_THEN ACCEPT_TAC]) (asl,w);;

let l972_cl_bufs : tactic =
  REWRITE_TAC[S2N_L972W_BUFS] THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [l972_stuffer_closer `word_add conn (word 1752):int64`;
    l972_stuffer_closer `word_add conn (word 1872):int64`];;

(* the folded atoms of handshake.io and of out at the entry state *)
let l972_hio_s : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  (REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
   REWRITE_TAC geqs THEN REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          (DISJ1_TAC THEN REPEAT CONJ_TAC THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  (DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC);
                  (DISCH_TAC THEN
                   REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; HD_APPEND] THEN
                   SUBGOAL_THEN `~(tls_ev_msgs (tr:tls_ev list) = [])`
                    (fun th -> REWRITE_TAC[th]) THENL
                    [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC])])])
   (asl,w);;

let l972_cl_hio : tactic = fun (asl,w) ->
  let ms = `tls_ev_msgs (APPEND tr [EvMsg F m])` in
  let hio_s = TAC_PROOF((asl, subst [ms,`ms:(byte list)list`]
    `s2n_int_hio conn (live:H->(int64#num)list) (h1:H) ms s`), l972_hio_s) in
  let inst = ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h1:H`; ms;
                     `s:armstate`; `s':armstate`] S2N_L972W_HIO in
  let fl_post = l972_fnd asl `read (memory :> bytes8 (word_add conn
     (word 1908))) s' = word_and flb (word 251)` in
  let geqs = hfr_geqs asl in
  (MP_TAC inst THEN ANTS_TAC THENL
    [CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REPEAT CONJ_TAC THEN
     FIRST [ACCEPT_TAC hio_s;
            (REWRITE_TAC geqs THEN REWRITE_TAC[fl_post; l972_bits] THEN
             NO_TAC);
            l972x_keep_tac S2N_L972_FRAME_BYTES_R2];
     DISCH_THEN ACCEPT_TAC]) (asl,w);;

let l972_bufs_keep_fold_tac : tactic = fun (asl,w) ->
  let g_keep = `s2n_l972_int_bufs_keep conn (live:H->(int64#num)list)
                  (h1:H) (s':armstate)` in
  ASSUME_TAC (TAC_PROOF((asl,g_keep),
    REWRITE_TAC[s2n_l972_int_bufs_keep; ALL; LET_DEF; LET_END_DEF] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)) (asl,w);;

let l972_int_out_s : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  (REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF; tls_g_S; WORD_ADD_0] THEN
   REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
   REWRITE_TAC geqs THEN REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
          (DISCH_TAC THEN
           FIRST_ASSUM(MP_TAC o check (fun th ->
             concl th = `~(obdata = word 0:int64)`)) THEN
           ASM_REWRITE_TAC[])]) (asl,w);;

let l972_cl_int_out : tactic = fun (asl,w) ->
  let ios = TAC_PROOF((asl, `s2n_int_out pc conn (live:H->(int64#num)list)
    (h1:H) (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) s`),
    l972_int_out_s) in
  let inst = ISPECL [`pc:num`; `conn:int64`; `live:H->(int64#num)list`;
    `h1:H`; `TlsGhost ss tr [EvMsg F m] ri ro R rest S inp`;
    `TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S inp`;
    `s:armstate`; `s':armstate`] S2N_L972W_INT_OUT in
  let suite = snd (find (fun (_,t) -> hfr_has_head "s2n_int_suite" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let suite' = CONJUNCTS (REWRITE_RULE[s2n_int_suite; LET_DEF; LET_END_DEF;
    WORD_ADD_0] suite) in
  let ofl_post = l972_fnd asl `read (memory :> bytes8 (word_add conn
     (word 1788))) s' = word_and ofl (word 251)` in
  let ofl3 = l972_fnd asl `ofl = word 3:byte` in
  (MP_TAC inst THEN ANTS_TAC THENL
    [REWRITE_TAC[S2N_WORD_ADD_NEST; WORD_ADD_0] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REPEAT CONJ_TAC THEN
     FIRST [ACCEPT_TAC ios;
            FIRST_ASSUM ACCEPT_TAC;
            FIRST (map ACCEPT_TAC suite');
            (REWRITE_TAC[ofl_post; ofl3] THEN
             CONV_TAC WORD_REDUCE_CONV THEN NO_TAC);
            l972x_keep_tac S2N_L972_FRAME_BYTES_R2];
     DISCH_THEN ACCEPT_TAC]) (asl,w);;

(* ---- l972_a0_after_hashes.ml ---- *)
(* the handshake hashes after the call (S2N_L972_INT_HASHES): the premises
   of the lemma at the final state and its conclusion as atoms *)

(* the keyed MAC state of the initial parameters at the final state *)
let l972_keyed_final_thm (flem:thm) (asl:(string*thm) list) : thm =
  let ex = snd (find (fun (_,t) ->
    let c = concl t in
    is_exists c &&
    can (find_term (fun x -> try fst(dest_const x) = "s2n_hmac_keyed_gcc13_O2"
                             with Failure _ -> false)) c &&
    not (can (find_term (fun x -> x = `s':armstate`)) c)) asl) in
  let ex' = REWRITE_RULE[ETA_AX] ex in
  let dm = snd (find (fun (_,t) -> hfr_has_head "s2n_hfr_dm" t) asl) in
  let ini_s = `read (memory :> bytes64 (word_add conn (word 168))) s` in
  let ag = TAC_PROOF((asl, `s2n_agree (s2n_hfr_fpl_mac (read (memory :> bytes64
    (word_add conn (word 168))) s)) s s'`),
    REWRITE_TAC[s2n_agree; s2n_hfr_fpl_mac; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC) in
  let ini_eq = TAC_PROOF((asl, `read (memory :> bytes64 (word_add conn (word
    168))) s' =
                               read (memory :> bytes64 (word_add conn (word
                                 168))) s`),
    l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC) in
  let goal = `?ictx ikctx octx okctx mkey.
      s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P) m'
        (word_add (read (memory :> bytes64 (word_add conn (word 168))) s')
                  (word 40)) ictx ikctx octx okctx 0 mkey s' /\
      ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
          [ictx; ikctx; octx; okctx]` in
  ignore ini_s;
  TAC_PROOF(((("ag",ag)) :: asl, goal),
    REWRITE_TAC[ini_eq] THEN
    MP_TAC ex' THEN
    DISCH_THEN(X_CHOOSE_THEN `ictx:int64` (X_CHOOSE_THEN `ikctx:int64`
      (X_CHOOSE_THEN `octx:int64` (X_CHOOSE_THEN `okctx:int64`
        (X_CHOOSE_THEN `mkey:byte list` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                          `okctx:int64`; `mkey:byte list`] THEN
    MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
        `mdr:num->int64->num->byte list->bool`; `tls_p_H P`; `mreg:num`;
        `m':num`; `ctx:num->int64`;
        `read (memory :> bytes64 (word_add conn (word 168))) s`;
        `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
        `mkey:byte list`; `s:armstate`; `s':armstate`] S2N_HFR_B2_FULL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
              REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)];
      DISCH_THEN ACCEPT_TAC]);;


let l972_hash_inst_tm = SPECL
  [`pc:num`; `mds:num->int64`; `mdr:num->int64->num->byte list->bool`;
   `ka:int64`; `kl:num`; `P:tls_prims`; `conn:int64`;
   `tls_ev_msgs tr`; `m:byte list`; `hs:int64`; `ctx:num->int64`; `F`;
   `val (alg:int32)`; `rq:num->byte`; `val (wa32:int32)`;
   `~(wrb:byte = word 0)`; `s':armstate`] S2N_L972_INT_HASHES;;

let l972_hashes_dbg = ref false;;

let l972_hashes_facts_gen_tac (extra:thm list) (flem:thm) (facts:thm list)
   : tactic = fun (asl,w) ->
  let th = l972_hash_inst_tm in
  let (ant,_) = dest_imp (concl th) in
  let keyed = l972_keyed_final_thm flem asl in
  let eqm = snd (find (fun (_,t) ->
    concl t = `read (memory :> bytes(ka,kl)) s' = m'`) asl) in
  let prims = snd (find (fun (_,t) ->
    concl t = `P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`) asl) in
  let qr = snd (find (fun (_,t) ->
    hfr_has_head "s2n_hfr_fin_hashes" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let valalg = snd (find (fun (_,t) ->
    concl t = `val (alg:int32) = tls_suite_prf cst`) asl) in
  let hdne = snd (find (fun (_,t) ->
    concl t = `~(HD (m:byte list) = tls_msg_server_hello)`) asl) in
  let prove_c c =
    let tac =
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);
        (* the message is not a HelloRetryRequest *)
        (MATCH_MP_TAC S2N_HFR_NOT_HRR THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC hdne]);
        (DISJ1_TAC THEN MATCH_MP_TAC S2N_HFR_NOT_HRR THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC hdne]);
        (* the lists of the required algorithms *)
        (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
         REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC;
                (l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC);
                (l972a_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC)]);
        (REWRITE_TAC[ALL; valalg] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
         REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
        (* reads that the call keeps *)
        (l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);
        (l972a_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC);
        (l972a_keep_dec0 flem THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
         FIRST_ASSUM ACCEPT_TAC);
        (* the representation after the call *)
        (MP_TAC qr THEN
         REWRITE_TAC ([S2N_ABSORBED_RECV; prims; s2n_prims_of; tls_p_H] @
                      extra) THEN NO_TAC);
        (* the keyed state *)
        (REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
         CONV_TAC(DEPTH_CONV BETA_CONV) THEN
         REWRITE_TAC[eqm] THEN ACCEPT_TAC keyed)] in
    try TAC_PROOF((asl,c), tac)
    with Failure m ->
      (if !l972_hashes_dbg then
         Printf.printf "@@ premise not proved: %s\n%!"
           (let t = flat_str (string_of_term c) in
            String.sub t 0 (min 400 (String.length t))));
      failwith "l972_hashes_facts_tac" in
  let ths = map prove_c (conjuncts ant) in
  let conc = MP th (end_itlist CONJ ths) in
  let app = SPECL [`tr:tls_ev list`; `F`; `m:byte list`]
              TLS_EV_MSGS_APPEND_MSG in
  let conc1 = REWRITE_RULE [GSYM app; s2n_int_hashes; LET_DEF; LET_END_DEF;
                            APPEND_NIL; tls_ev_msgs; ALL] conc in
  let conc' = REWRITE_RULE (facts @ hfr_arith_lite @ [s2n_fl_msg]) conc1 in
  MAP_EVERY ASSUME_TAC (REWRITE_RULE [GSYM app] conc :: hfr_conjs conc')
    (asl,w);;

let l972_hashes_facts_tac (flem:thm) (facts:thm list) : tactic =
  l972_hashes_facts_gen_tac [] flem facts;;

(* the cipher suite of the connection is the same at the two states *)
let l972_suite_eq_tac (flem:thm) : tactic = fun (asl,w) ->
  let th = TAC_PROOF((asl, `s2n_conn_suite conn s' = s2n_conn_suite conn s`),
    REWRITE_TAC[s2n_conn_suite; s2n_rd_be16] THEN l972a_keep_dec0 flem THEN
    REWRITE_TAC[]) in
  ASSUME_TAC th (asl,w);;

(* ---- l972_a0_after_hyb.ml ---- *)
(* the parts of the invariant that depend on the trace: unfolded and closed
   atom by atom with the generic closers *)
let l972_hyb_defs =
  [s2n_rel_rec; s2n_int_misc; s2n_int_noprot; s2n_drv_secrets;
   s2n_int_secrets; s2n_int_aead; s2n_int_kex; LET_DEF; LET_END_DEF; ALL;
   PAIRWISE] @ l972_proj_defs;;

(* the facts of the entry state that depend on the count of Finished messages
   of the trace (0 here), with the count replaced *)
let l972_nfin_norm_tac : tactic = fun (asl,w) ->
  let nf0 = snd (find (fun (_,t) ->
    concl t = `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0`) asl) in
  let tm = `tls_nfin (tls_ev_msgs (tr:tls_ev list))` in
  let sel = filter (fun (_,th) ->
    let c = concl th in
    c <> concl nf0 && can (find_term (fun x -> x = tm)) c &&
    not (can (find_term (fun x -> x = `s':armstate`)) c)) asl in
  let ths = mapfilter (fun (_,th) ->
    let th' = REWRITE_RULE (nf0 :: hfr_arith_lite) th in
    if concl th' = concl th then failwith "same" else th') sel in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

(* the decoding of the server hello of the flight: the flight is a message
   that is not a ServerHello, or empty, so there is none; the facts of the
   key exchange at the entry state are rewritten, the rules go to the atoms *)
let l972_dec_rules (asl:(string*thm) list) : thm list =
  let nil = ISPECL [`tls_msg_server_hello`; `tls_get_server_hello`]
              TLS_DEC_TYPED_NIL in
  let mne = l972_fnd asl `~(m:byte list = [])` in
  let nsh = l972_fnd asl `~(HD (m:byte list) = tls_msg_server_hello)` in
  let oth = MP (ISPECL [`tls_msg_server_hello`; `tls_get_server_hello`;
                        `m:byte list`] TLS_DEC_TYPED_OTHER) (CONJ mne nsh) in
  [nil; oth; tls_opt_all];;

let l972_kex_facts_tac : tactic = fun (asl,w) ->
  let rules = l972_dec_rules asl @ [s2n_fl_msg; NOT_CONS_NIL; PAIR_EQ] @
    l972_tfacts_of asl in
  let sel = filter (fun (_,th) ->
    let c = concl th in
    can (find_term (fun x -> is_const x && fst(dest_const x) =
      "tls_dec_typed")) c &&
    not (can (find_term (fun x -> x = `s':armstate`)) c)) asl in
  let ths = mapfilter (fun (_,th) ->
    let th' = REWRITE_RULE rules th in
    if concl th' = concl th then failwith "same" else th') sel in
  MAP_EVERY ASSUME_TAC (List.concat (map hfr_conjs ths)) (asl,w);;

(* the secrets relation after a message that is neither a ServerHello nor a
   Finished: the same slots, the same conditions *)
let S2N_L972_REL_SECRETS_MSG = prove
 (`!P ss (ms:(byte list)list) (m:byte list) (sec:num->num->byte list)
     (sec':num->num->byte list).
     tls_nfin ms = 0 /\ tls_nfin (APPEND ms [m]) = 0 /\
     (tls_sent_sh (APPEND ms [m]) <=> tls_sent_sh ms) /\
     tls_ms_suite (APPEND ms [m]) = tls_ms_suite ms /\
     tls_sh_prefix (APPEND ms [m]) = tls_sh_prefix ms /\
     sec' 2 0 = sec 2 0 /\ sec' 2 1 = sec 2 1 /\
     s2n_rel_secrets P ss ms sec
     ==> s2n_rel_secrets P ss (APPEND ms [m]) sec'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  UNDISCH_TAC `s2n_rel_secrets P ss ms sec` THEN
  REWRITE_TAC[s2n_rel_secrets; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; ARITH_RULE `~(0 = 2)`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

(* the slots of the four secrets of the relation *)
let l972_slot_ths =
  map (fun (a,b) ->
    REWRITE_CONV[s2n_tls13_secret_slot_gcc13_O2; ARITH_EQ]
      (mk_comb(mk_comb(`s2n_tls13_secret_slot_gcc13_O2`,mk_small_numeral a),
               mk_small_numeral b)))
   [2,0; 2,1; 3,0; 3,1];;

let l972_cl_rel_secrets : tactic = fun (asl,w) ->
  let (hd',args) = strip_comb w in
  if not (is_const hd' && fst(dest_const hd') = "s2n_rel_secrets")
  then failwith "l972_cl_rel_secrets" else
  let flem = S2N_L972_FRAME_BYTES_R2 in
  let tf = l972_tfacts_of asl in
  let pre = snd (find (fun (_,t) ->
    hfr_has_head "s2n_rel_secrets" t &&
    not (can (find_term (fun x -> x = `s':armstate`)) (concl t))) asl) in
  let app = SPECL [`tr:tls_ev list`; `F`; `m:byte list`]
              TLS_EV_MSGS_APPEND_MSG in
  let sec = hd (tl (tl (tl args))) in
  let sec_pre = (match concl pre with
      Comb(_,x) -> x | _ -> failwith "l972_cl_rel_secrets: pre") in
  let lem = ISPECL [`P:tls_prims`; `ss:byte list`;
                    `tls_ev_msgs (tr:tls_ev list)`; `m:byte list`;
                    sec_pre; sec] S2N_L972_REL_SECRETS_MSG in
  let (ant,_) = dest_imp (concl lem) in
  let prove_c c =
    TAC_PROOF((asl,c),
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        (REWRITE_TAC (GSYM app :: tf) THEN NO_TAC);
        (CONV_TAC(DEPTH_CONV BETA_CONV) THEN
         REWRITE_TAC (l972_slot_ths @ tf) THEN
         l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC)]) in
  let ths = map prove_c (conjuncts ant) in
  ACCEPT_TAC (REWRITE_RULE [GSYM app] (MP lem (end_itlist CONJ ths))) (asl,w);;

(* ---- l972_a0_after_ini.ml ---- *)
(* the block of the initial crypto parameters (ini,952): apart from the
   blocks of the connection (the ownership facts) and from the regions of the
   frame outside the allocator's blocks (the model) *)

let l972_ini_term = `read (memory :> bytes64 (word_add conn (word 168))) s`;;
let hfr_ini_blk = mk_pair(`read (memory :> bytes64 (word_add conn (word 168)))
  s`,`952`);;

let l972_ini_owned_tac : tactic = fun (asl,w) ->
  let ininz = l972_fnd asl `~(read (memory :> bytes64 (word_add conn
                (word 168))) s = word 0)` in
  let (own,_) = l972_owned_facts asl [ininz] in
  let has_ini c = can (find_term (fun x -> x = l972_ini_term)) c in
  MAP_EVERY ASSUME_TAC (filter (fun th -> has_ini (concl th)) own) (asl,w);;

let l972_ini_apart_tac : tactic = fun (asl,w) ->
  let ini = l972_ini_term in
  let am = l972_fnd asl `allocator_model (regions:(int64#num)list)
      align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
      (alloc:H->num->int64#H) (free:H->int64->H)` in
  let w01 = l972_fnd asl `ALL (nonoverlapping (word 0:int64,1))
      (regions:(int64#num)list)` in
  let hr = l972_fnd asl `(heap_repr:H->armstate->bool) h1 s` in
  let mem_ini = l972_fnd asl `MEM (read (memory :> bytes64 (word_add conn
      (word 168))) s,952) ((live:H->(int64#num)list) h1)` in
  let lf = MP (SPECL [`regions:(int64#num)list`; `align:num`;
                      `heap_repr:H->armstate->bool`;
                      `live:H->(int64#num)list`;
                      `alloc:H->num->int64#H`; `free:H->int64->H`;
                      `h1:H`; `s:armstate`; ini; `952`] ALLOC_IB_LIVE_FACTS)
             (CONJ am (CONJ w01 (CONJ (ARITH_RULE `0 < 952`)
                                      (CONJ hr mem_ini)))) in
  let exr = hd (CONJUNCTS lf) in
  let ini952 = mk_pair(ini,`952`) in
  let apart y =
    try
      let l = snd (find (fun (_,t) ->
        concl t =
          mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
              mk_comb(`nonoverlapping:int64#num->int64#num->bool`,y)),
              `regions:(int64#num)list`)) asl) in
      [MP (ISPECL [ini952; y; `regions:(int64#num)list`]
             EX_CONTAINED_NONOVERLAPPING) (CONJ exr l)]
    with Failure _ ->
      (Printf.printf "@@ ini apart: no regions fact for %s\n%!"
         (flat_str (string_of_term y)); []) in
  let facts = List.concat (map apart
    [`(word_sub stackpointer (word (sk + 130960)),sk + 130960):int64#num`;
     `(tlsb:int64,libs2n_tls_size)`; `(ka:int64,kl:num)`;
     `(eloc:int64,4)`]) in
  hfr_blk_extra := [ini,`952`];
  MAP_EVERY ASSUME_TAC (exr :: facts) (asl,w);;

(* ---- l972_a0_after_p0.ml ---- *)
(* the curve of the connection (the pointer at the offset 600): NULL or a
   static descriptor of the image, so apart from the regions of the frame *)

let l972_p0_facts_tac : tactic = fun (asl,w) ->
  let fnd name p =
    try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_p0_facts_tac: no assumption " ^ name) in
  let p0 = hfr_p0_tm in
  let dis = fnd "p0" (fun c ->
    c = mk_disj(mk_eq(p0,`word 0:int64`),
                mk_comb(mk_comb(`MEM:int64->(int64)list->bool`,p0),
                        `s2n_pol_curve_list conn s`))) in
  let st = fnd "static" (fun c -> c = `s2n_pol_static pc conn s`) in
  let page0 = `(word 0:int64,4096)` and code = `(word pc:int64,846976)`
  and data = `(word (pc + 1016080):int64,205832)` in
  let p02 = mk_pair(p0,`2`) in
  let ex_goal = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`contained:int64#num->int64#num->bool`,p02)),
          `[word 0:int64,4096; word pc,846976; word (pc + 1016080),205832]`) in
  let ex = TAC_PROOF((asl,ex_goal),
    DISJ_CASES_TAC dis THENL
     [MATCH_MP_TAC(SPECL [`pc:num`; p0] S2N_HFR_NULL_EX3) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_CASES_TAC (mk_eq(p0,`word 0:int64`)) THENL
       [MATCH_MP_TAC(SPECL [`pc:num`; p0] S2N_HFR_NULL_EX3) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(SPECL [`pc:num`; p0] S2N_HFR_STATIC_EX3) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; p0]
                       S2N_HFR_CURVE_STATIC) THEN
        ASM_REWRITE_TAC[] THEN ACCEPT_TAC st]]) in
  let regs = `regions:(int64#num)list` in
  let all_reg x = fnd "all" (fun c ->
    c = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,x)),regs)) in
  let ex_reg y = fnd "ex" (fun c ->
    c = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
          mk_comb(`contained:int64#num->int64#num->bool`,y)),regs)) in
  let blk_apart y x =
    MP (ISPECL [y; x; regs] EX_CONTAINED_NONOVERLAPPING)
       (CONJ (ex_reg y) (all_reg x)) in
  let apart y =
    try
      let fixed = (try Some (hfr_nov_pair asl y page0, hfr_nov_pair asl y code,
                             hfr_nov_pair asl y data)
                   with Failure _ -> None) in
      let (a,b,c) = (match fixed with
          Some t -> t
        | None -> (blk_apart y page0, blk_apart y code, blk_apart y data)) in
      [MP (SPECL [`pc:num`; p02; y] S2N_HFR_STATIC_NOV)
         (CONJ ex (CONJ a (CONJ b c)))]
    with Failure m ->
      (Printf.printf "@@ p0 apart: failed for %s (%s)\n%!"
         (flat_str (string_of_term y)) m; []) in
  let ys = [`(word_sub stackpointer (word (sk + 130960)),sk +
    130960):int64#num`;
            `(tlsb:int64,libs2n_tls_size)`; `(ka:int64,kl:num)`;
            `(eloc:int64,4)`; `(hs:int64,496)`; `(conn:int64,4280)`;
            `(iodata:int64,val(hsize:int32))`;
            `(obdata:int64,val(osize:int32))`; `(sec:int64,952)`;
            hfr_ini_blk] in
  hfr_blk_extra := (p0,`2`) :: !hfr_blk_extra;
  MAP_EVERY ASSUME_TAC (List.concat (map apart ys)) (asl,w);;

(* ---- l972_a0_after_atoms.ml ---- *)
(* the atoms of the invariant at the final state, kept folded: the
   predicates of the kept parts are facts about the final state with the
   ghost state normalised, the others are closed by their own lemmas *)

let l972_done_defs =
  [s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_drv_int_core; s2n_imw_done] @
  l972_proj_defs;;

(* the facts of the final state with the projections of the ghost state
   applied (the predicates stay folded) *)
let l972_kept_norm_tac : tactic = fun (asl,w) ->
  let has_s' c = can (find_term (fun x -> x = `s':armstate`)) c in
  let has_gproj c = can (find_term (fun x -> is_const x &&
      mem (fst(dest_const x)) ["tls_g_ss"; "tls_g_tr"; "tls_g_fl"; "tls_g_ri";
        "tls_g_ro"; "tls_g_R"; "tls_g_rest"; "tls_g_S"; "tls_g_inp"])) c in
  let sel = filter (fun (_,th) ->
    let c = concl th in has_s' c && has_gproj c) asl in
  let ths = mapfilter (fun (_,th) ->
    let th' = REWRITE_RULE l972_proj_defs th in
    if concl th' = concl th then failwith "same" else th') sel in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

(* the atoms: the folded predicates *)
let l972_atoms_unfold_tac : tactic =
  REWRITE_TAC l972_done_defs THEN REPEAT CONJ_TAC;;

(* ---- l972_a0_after_secrets.ml ---- *)
(* the secrets after a message that is neither a ServerHello nor a Finished:
   the slots are those of the entry, the conditions are those of the trace
   without the message *)

(* a bytelist read of a length at most m is kept when the m bytes are *)
let S2N_L972_BYTELIST_KEEP = prove
 (`!(a:int64) n m (s:armstate) (s':armstate).
     n <= m /\ read (memory :> bytes(a,m)) s' = read (memory :> bytes(a,m)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `MIN m n = n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `n:num`; `read memory (s':armstate)`]
           READ_BYTES_MOD) THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `n:num`; `read memory (s:armstate)`]
           READ_BYTES_MOD) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_L972_SECRETS_KEEP = prove
 (`!P (conn:int64) ss (ms:(byte list)list) (ms':(byte list)list)
    (s:armstate) (s':armstate).
     tls_nfin ms = 0 /\ tls_nfin ms' = 0 /\
     (tls_sent_sh ms' <=> tls_sent_sh ms) /\
     tls_ms_suite ms' = tls_ms_suite ms /\
     tls_sh_prefix ms' = tls_sh_prefix ms /\
     tls_suite_hl (tls_ms_suite ms) <= 48 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__secrets__extract_secret_type))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__secrets__extract_secret_type))) s /\
     ALL (\off. read (memory :> bytes (word_add conn (word off),48)) s' =
                read (memory :> bytes (word_add conn (word off),48)) s)
         [s2n_tls13_secret_extract; s2n_tls13_secret_exporter;
          s2n_tls13_secret_resumption;
          s2n_connection__handshake__server_finished;
          s2n_connection__handshake__client_finished;
          s2n_tls13_secret_server_hs; s2n_tls13_secret_client_hs;
          s2n_tls13_secret_server_app; s2n_tls13_secret_client_app] /\
     s2n_drv_secrets P conn ss ms s
     ==> s2n_drv_secrets P conn ss ms' s'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `ALL (\off. read (memory :> bytelist (word_add conn (word off),
                     tls_suite_hl (tls_ms_suite ms))) s' =
                read (memory :> bytelist (word_add conn (word off),
                     tls_suite_hl (tls_ms_suite ms))) s)
         [s2n_tls13_secret_extract; s2n_tls13_secret_exporter;
          s2n_tls13_secret_resumption;
          s2n_connection__handshake__server_finished;
          s2n_connection__handshake__client_finished;
          s2n_tls13_secret_server_hs; s2n_tls13_secret_client_hs;
          s2n_tls13_secret_server_app; s2n_tls13_secret_client_app]`
   ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    UNDISCH_TAC `ALL (\off. read (memory :> bytes (word_add conn (word
      off),48)) s' =
                read (memory :> bytes (word_add conn (word off),48)) s)
         [s2n_tls13_secret_extract; s2n_tls13_secret_exporter;
          s2n_tls13_secret_resumption;
          s2n_connection__handshake__server_finished;
          s2n_connection__handshake__client_finished;
          s2n_tls13_secret_server_hs; s2n_tls13_secret_client_hs;
          s2n_tls13_secret_server_app; s2n_tls13_secret_client_app]` THEN
    REWRITE_TAC[ALL] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_L972_BYTELIST_KEEP THEN EXISTS_TAC `48` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_drv_secrets P conn ss ms s` THEN
  REWRITE_TAC[s2n_drv_secrets; s2n_int_secrets; s2n_rel_secrets; LET_DEF;
              LET_END_DEF; s2n_tls13_secret_slot_gcc13_O2; ARITH_EQ] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  UNDISCH_TAC `ALL (\off. read (memory :> bytelist (word_add conn (word off),
                     tls_suite_hl (tls_ms_suite ms))) s' =
                read (memory :> bytelist (word_add conn (word off),
                     tls_suite_hl (tls_ms_suite ms))) s)
         [s2n_tls13_secret_extract; s2n_tls13_secret_exporter;
          s2n_tls13_secret_resumption;
          s2n_connection__handshake__server_finished;
          s2n_connection__handshake__client_finished;
          s2n_tls13_secret_server_hs; s2n_tls13_secret_client_hs;
          s2n_tls13_secret_server_app; s2n_tls13_secret_client_app]` THEN
  REWRITE_TAC[ALL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; ARITH_RULE `~(0 = 2)`;
                  ARITH_RULE `~(0 = 1)`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let l972_cl_secrets : tactic = fun (asl,w) ->
  let flem = S2N_L972_FRAME_BYTES_R2 in
  let tf = l972_tfacts_of asl in
  let lem = ISPECL [`P:tls_prims`; `conn:int64`; `ss:byte list`;
    `tls_ev_msgs (tr:tls_ev list)`;
    `tls_ev_msgs (APPEND tr [EvMsg F (m:byte list)])`; `s:armstate`;
    `s':armstate`] S2N_L972_SECRETS_KEEP in
  let (ant,_) = dest_imp (concl lem) in
  let prove_c c =
    TAC_PROOF((asl,c),
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        (REWRITE_TAC tf THEN NO_TAC);
        (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
         REPEAT CONJ_TAC THEN l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN
         NO_TAC);
        (* the length of the secrets is at most 48 *)
        (MATCH_ACCEPT_TAC S2N_HSL_HL_LE);
        (l972a_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC)]) in
  let ths = map prove_c (conjuncts ant) in
  ACCEPT_TAC (MP lem (end_itlist CONJ ths)) (asl,w);;

(* ---- l972_a0_after_dispatch.ml ---- *)
(* the dispatcher of the atoms of the invariant at the final state *)

let l972_head_is (names:string list) : goal -> bool = fun (asl,w) ->
  try mem (fst(dest_const(fst(strip_comb w)))) names with Failure _ -> false;;

let l972_guard (names:string list) (tac:tactic) : tactic = fun g ->
  if l972_head_is names g then tac g else failwith "l972_guard";;

(* the parts of the invariant that depend on the trace: unfolded, and closed
   atom by atom with the generic closers *)
let l972_hyb_close (pre:tactic) : tactic = fun (asl,w) ->
  let tf = l972_tfacts_of asl @ l972_dec_rules asl in
  (pre THEN REWRITE_TAC l972_hyb_defs THEN REPEAT CONJ_TAC THEN
   FIRST [l972_cl_rel_secrets;
          l972a_atom_all S2N_L972_FRAME_BYTES_R2 tf]) (asl,w);;

let l972_a0_atom_tac : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    l972_guard ["tls_inv_abs"] l972_cl_inv_abs;
    l972_guard ["tls_head_ok"] l972_cl_head;
    (REWRITE_TAC[distinctness "list"] THEN NO_TAC);
    (REWRITE_TAC[S2N_SRV_FL_POS_NIL] THEN NO_TAC);
    (REWRITE_TAC[s2n_srv_io_ro; tls_g_fl; LET_DEF; LET_END_DEF;
                 distinctness "list"] THEN NO_TAC);
    l972_guard ["s2n_srv_io_state"] (l972_cl_iost THEN NO_TAC);
    l972_guard ["s2n_srv_out"] (l972_cl_out THEN NO_TAC);
    l972_guard ["s2n_int_bufs"] (l972_cl_bufs THEN NO_TAC);
    l972_guard ["s2n_int_hio"] (l972_cl_hio THEN NO_TAC);
    l972_guard ["s2n_int_out"] (l972_cl_int_out THEN NO_TAC);
    l972_guard ["s2n_drv_secrets"] l972_cl_secrets;
    l972_guard ["s2n_rel_rec"; "s2n_int_misc"; "s2n_int_aead"; "s2n_int_kex"]
      (l972_hyb_close ALL_TAC)];;
