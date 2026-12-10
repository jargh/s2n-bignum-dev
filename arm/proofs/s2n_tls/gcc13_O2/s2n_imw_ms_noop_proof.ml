(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE MESSAGE SEND OF THE WRITE ITERATION OF s2n_negotiate_impl, CASE NOOP: *)
(* nothing is to be sent (the cursors of handshake.io are equal). The        *)
(* statement S2N_IMS_NOOP of s2n_imw_ms_spec.ml (the lift                    *)
(* S2N_IMW_MESSAGE_SEND of s2n_negotiate_impl_write_spec.ml for this case)   *)
(* is proved by the lift of the theorem of s2n_handshake_message_send for    *)
(* this state (s2n_handshake_message_send_noop_spec.ml: the call returns 0   *)
(* and writes only the 96 bytes below the stack pointer): the antecedent of  *)
(* the callee from the invariant of the drivers, and after the call the      *)
(* invariant of the drivers at the final state by the blindness of the       *)
(* environment (the frame is the 96 bytes of the stack, the fields of the    *)
(* connection that the invariant reads, the local and the region (ea,el) are *)
(* unchanged).                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_keep.ml";;

(* ---- the terms of the footprints of the callee ------------------------- *)

let S2N_IMS_READ_BYTES16 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let ims_bk k = match k with
    8 -> (`word:num->int64`, S2N_HSL_READ_BYTES64)
  | 4 -> (`word:num->int32`, S2N_HSL_READ_BYTES32)
  | 2 -> (`word:num->int16`, S2N_IMS_READ_BYTES16)
  | 1 -> (`word:num->byte`, S2N_HSL_READ_BYTES8)
  | _ -> failwith "ims_bk";;

let ims_wlift = `[word_sub (stackpointer:int64) (word (sk + n)),sk + n;
  tlsb:int64,36; word_add stackpointer (word 120),4; ka:int64,(kl:num);
  io:int64,(iol:num); eloc:int64,4]`;;

let ims_w96 = `[word_sub (stackpointer:int64) (word 96),96]`;;

let ims_wenv = `[word_sub (stackpointer:int64) (word (sk + n)),sk + n;
  tlsb:int64,libs2n_tls_size; blocked:int64,4; eloc:int64,4]`;;

let ims_fr96 = `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18]
  ,,
    MAYCHANGE (MAP (\r. memory :> bytes r)
      [word_sub (stackpointer:int64) (word 96),96])) (s:armstate)
        (s':armstate)`;;

let ims_stack96 = `(word_sub (stackpointer:int64) (word 96),96)`;;

let ims_incl_tm = `ALL (\x. EX (contained x)
  [word_sub (stackpointer:int64) (word (sk + n)),sk + n;
   tlsb:int64,libs2n_tls_size; blocked:int64,4; eloc:int64,4])
  [word_sub (stackpointer:int64) (word 96),96]`;;

let ims_stack_in_tm = `contained (word_sub (stackpointer:int64) (word 96),96)
  (word_sub stackpointer (word (sk + n)),sk + n)`;;

let ims_agree_stmt = list_mk_forall([`a:int64`],
  mk_imp(mk_comb(`ALL (nonoverlapping (a:int64,1))`, ims_wenv),
   `read (memory :> bytes8 (a:int64)) (s':armstate) =
    read (memory :> bytes8 a) (s:armstate)`));;

let ims_win_tm = subst [ims_wenv,`W:(int64#num)list`]
  `ALL (\w. ALL (nonoverlapping w) (regions:(int64#num)list) \/
            EX (contained w) ((live:H->(int64#num)list) (h:H))) W`;;

let ims_noop_frame_ex = mk_comb(mk_comb(`ALL:((int64#num)->bool)->
  (int64#num)list->bool`, mk_abs(`r:int64#num`, mk_comb(mk_comb(`EX:
  ((int64#num)->bool)->(int64#num)list->bool`, mk_comb(`contained:
  (int64#num)->(int64#num)->bool`, `r:int64#num`)), list_mk_icomb "APPEND"
  [ims_wlift; `regions:(int64#num)list`]))), ims_w96);;

let ims_all_nov_of (reg:term) : term =
  let p = mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`, reg) in
  mk_comb(mk_comb(`ALL:((int64#num)->bool)->(int64#num)list->bool`, p),
          ims_w96);;

(* a region that the callee does not write (it writes the 96 bytes below
   the stack pointer only) has the same contents at s and s' *)
let ims_noop_unch (regbase:term) (k:term) (nv:thm) (g:goal) : thm =
  let reg = mk_pair(regbase,k) in
  let eq = REWRITE_CONV[ALL] (ims_all_nov_of reg) in
  let allth = EQ_MP (SYM eq) nv in
  let fr = ims_find ims_fr96 g in
  MP (SPECL [ims_w96; regbase; k; `s:armstate`; `s':armstate`]
        S2N_HSL_FRAME_BYTES) (CONJ allth fr);;

(* a field of the connection (k bytes at the offset off) *)
let ims_noop_conn_unch off k (g:goal) : thm =
  let (asl,_) = g in
  let regbase = mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
    mk_comb(`word:num->int64`, mk_small_numeral off)) in
  let reg = mk_pair(regbase, mk_small_numeral k) in
  let side = mk_conj(mk_binop `(<=):num->num->bool`
    (mk_binop `(+):num->num->num` (mk_small_numeral off)
       (mk_small_numeral k)) `4280`, `4280 < 2 EXP 64`) in
  let cth = MP (SPECL [`conn:int64`; mk_small_numeral off;
                       mk_small_numeral k; `4280`] S2N_HSL_CONTAINED_OFF)
                (EQT_ELIM (NUM_REDUCE_CONV side)) in
  let nv = ims_nov_prove (("",cth)::asl) 3 reg ims_stack96 in
  let th = ims_noop_unch regbase (mk_small_numeral k) nv g in
  let (wd,rb) = ims_bk k in
  REWRITE_RULE[GSYM rb] (AP_TERM wd th);;

(* ---- the antecedent of the callee --------------------------------------- *)

let ims_noop_ant_tac =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC
    THEN
  S2N_IMW_FACTS_TAC THEN
  S2N_IMS_UNFOLD_TAC THEN S2N_IMS_PROJ_TAC "s2n_srv_heap" [s2n_srv_heap] THEN
  ims_derive(fun g -> ims_ex_region `(conn:int64,4280)` g) THEN
  ims_derive(fun g -> ims_nowrap `(conn:int64,4280)` g) THEN
  SUBGOAL_THEN ims_stack_in_tm ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [UNDISCH_TAC `4368 + cbw <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1896),8) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun th ->
           if is_eq(concl th) && lhand(concl th) = `rcg:int32`
           then ACCEPT_TAC(SYM th) else NO_TAC);
         IMS_NOV_ATOM_TAC];;

(* ---- the postcondition after the call ----------------------------------- *)

let ims_noop_after_tac =
  X_GEN_TAC `s:armstate` THEN X_GEN_TAC `s':armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN S2N_IMW_FACTS_TAC THEN
  (* the frame of the callee: the 96 bytes below the stack pointer *)
  SUBGOAL_THEN ims_fr96 ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if has_const_named "MAYCHANGE" (concl th) &&
         not (has_const_named "MAP" (concl th)) && is_comb(concl th) &&
         (try rand(concl th) = `s':armstate` with _ -> false)
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[MAP];
    ALL_TAC] THEN
  S2N_IMS_UNFOLD_TAC THEN S2N_IMS_PROJ_TAC "s2n_srv_heap" [s2n_srv_heap] THEN
  ims_derive(fun g -> ims_ex_region `(conn:int64,4280)` g) THEN
  ims_derive(fun g -> ims_nowrap `(conn:int64,4280)` g) THEN
  SUBGOAL_THEN ims_stack_in_tm ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [UNDISCH_TAC `4368 + cbw <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN ims_incl_tm ASSUME_TAC THENL
   [REWRITE_TAC[ALL; EX] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[EX] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the bytes outside the window are as they were *)
  ims_derive(fun g ->
    MATCH_MP S2N_IMS_AGREE_GEN0
      (CONJ (ims_find ims_incl_tm g) (ims_find ims_fr96 g))) THEN
  (* the invariant at s' by the blindness of the environment *)
  MP_TAC (s2n_imw_spec S2N_IMW_ENV_BLIND_INV ["P",imwP]) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE[s2n_hsl_blind] th))] THEN
  ims_derive(fun g ->
    let bl = snd(find (fun (_,th) -> is_forall(concl th) &&
                       has_const_named "s2n_drv_inv" (concl th)) (fst g)) in
    let ag = ims_find ims_agree_stmt g in
    CONV_RULE(DEPTH_CONV BETA_CONV) (MP (SPEC `s':armstate` bl) ag)) THEN
  SUBGOAL_THEN ims_win_tm ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN DISJ1_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ims_derive(fun g ->
    let am = ims_find `allocator_model (regions:(int64#num)list) align
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
      (alloc:H->num->int64#H) (free:H->int64->H)` g in
    let hr = ims_find `(heap_repr:H->armstate->bool) (h:H) (s:armstate)` g in
    let ag = ims_find ims_agree_stmt g in
    let win = ims_find ims_win_tm g in
    MATCH_MP S2N_HSL_HEAP_KEEP (CONJ am (CONJ hr (CONJ win ag)))) THEN
  (* the fields of the connection that the invariant reads *)
  ims_derive(ims_noop_conn_unch 2028 4) THEN
  ims_derive(ims_noop_conn_unch 2032 4) THEN
  ims_derive(ims_noop_conn_unch 2060 4) THEN
  (* the cursors of handshake.io are equal after the call, as before *)
  ims_derive(ims_noop_conn_unch 1896 4) THEN
  ims_derive(ims_noop_conn_unch 1900 4) THEN
  SUBGOAL_THEN `read (memory :> bytes32 (word_add (conn:int64) (word 1896)))
    (s':armstate) = read (memory :> bytes32 (word_add conn (word 1900)))
    (s':armstate)` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the local above the stack pointer *)
  ims_derive(fun g ->
    let nv0 = MP (SPECL [`stackpointer:int64`; `96`; `120`]
                        S2N_IMS_STACK_LOCAL)
      (EQT_ELIM (NUM_REDUCE_CONV `96 + 120 + 4 <= 2 EXP 64`)) in
    let nv = ims_nov_sym nv0 in
    let th = ims_noop_unch `word_add (stackpointer:int64) (word 120)` `4`
      nv g in
    REWRITE_RULE[GSYM S2N_HSL_READ_BYTES32] (AP_TERM `word:num->int32` th))
      THEN
  (* the region (ea,el) *)
  ims_derive(fun g ->
    let (asl,_) = g in
    let nv = ims_nov_prove asl 3 `(ea:int64,el:num)` ims_stack96 in
    let th = ims_noop_unch `ea:int64` `el:num` nv g in
    REWRITE_RULE[ims_find `read (memory :> bytes (ea:int64,el:num))
      (s:armstate) = ev` g] th) THEN
  (* the output stuffer is empty, the sent bytes are the wire bytes *)
  ims_derive(fun g ->
    let a = ims_find `s2n_srv_out (conn:int64) (tls_g_out (s2n_prims_of H SEAL
      OPEN pub pt dh ptv SIGN dps) g) (s:armstate)` g in
    let o1 = ims_find `read (memory :> bytes32 (word_add (conn:int64)
      (word 1776))) (s:armstate) = word 0` g
    and o2 = ims_find `read (memory :> bytes32 (word_add (conn:int64)
      (word 1780))) (s:armstate) = word 0` g in
    let th = REWRITE_RULE[s2n_srv_out; LET_DEF; LET_END_DEF] a in
    let th2 = REWRITE_RULE [o1; o2; VAL_WORD_0; SUB_REFL; S2N_IMS_BYTELIST_0]
      (ims_norm th) in
    SYM (CONJUNCT2 th2)) THEN
  ims_derive(fun g ->
    let inv = ims_find `tls_inv_abs (s2n_prims_of H SEAL OPEN pub pt dh ptv
      SIGN dps) cfg g` g in
    let out = ims_find `tls_g_out (s2n_prims_of H SEAL OPEN pub pt dh ptv
      SIGN dps) g = []` g in
    let sp = MATCH_MP S2N_IMS_WIRE_SPLIT inv in
    REWRITE_RULE[out; APPEND_NIL] sp) THEN
  (* the ghost state of the iteration does not change *)
  SUBGOAL_THEN `s2n_imw_mid g g` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_imw_mid; TLS_IS_PREFIX_REFL] THEN
    FIRST_ASSUM(fun th ->
      if is_disj(concl th) &&
         (try lhand(concl th) = `(?m:byte list. e = EvMsg F m) /\ ct = 22`
          with _ -> false)
      then MP_TAC th else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `tls_g_fl g`
      then MP_TAC th else NO_TAC) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (a,v) ->
    ims_derive(fun g ->
      TRANS (ims_find (subst [a,`A:int64`] `read (memory :> bytes32 (A:int64))
                (s':armstate) = read (memory :> bytes32 A) (s:armstate)`) g)
            (ims_find (subst [a,`A:int64`; v,`V:int32`]
                `read (memory :> bytes32 (A:int64)) (s:armstate) = (V:int32)`)
                g)))
   [`word_add (stackpointer:int64) (word 120)`, `word 0:int32`;
    `word_add (conn:int64) (word 2028)`, `ht:int32`;
    `word_add (conn:int64) (word 2032)`, `mn:int32`;
    `word_add (conn:int64) (word 2060)`, `sm:int32`] THEN
  CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISJ1_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MAP_EVERY EXISTS_TAC [`h:H`; `g:tls_ghost`] THEN
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]];
    ALL_TAC] THEN
  (* the frame *)
  SUBGOAL_THEN ims_noop_frame_ex ASSUME_TAC THENL
   [REWRITE_TAC[ALL; S2N_IMS_EX_APPEND; EX] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[S2N_IMS_EX_APPEND; EX] THEN DISJ1_TAC THEN DISJ1_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ims_derive(fun g ->
    let th = MATCH_MP S2N_IMS_FRAME_LIFT
      (CONJ (ims_find ims_fr96 g) (ims_find ims_noop_frame_ex g)) in
    REWRITE_RULE[S2N_IMS_MAYCHANGE_MAP_APPEND; MAP] th) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_IMS_NOOP = prove(S2N_IMS_NOOP_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `rcg:int32` `read (memory :> bytes32 (word_add conn
    (word 1896)))` THEN
  HSL_LIFT_TAC(SPECL [`conn:int64`; `rcg:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`]
    S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  CONJ_TAC THENL [ims_noop_ant_tac; ims_noop_after_tac]);;
