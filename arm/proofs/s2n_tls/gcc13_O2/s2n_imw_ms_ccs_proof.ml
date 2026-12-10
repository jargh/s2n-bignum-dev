(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE MESSAGE SEND OF THE WRITE ITERATION OF s2n_negotiate_impl, CASE CCS:  *)
(* The record of a change_cipher_spec of the server (compatibility mode) is  *)
(* written into the output buffer, which is allocated. The statement         *)
(* S2N_IMS_CCS of s2n_imw_ms_spec.ml (the lift S2N_IMW_MESSAGE_SEND of       *)
(* s2n_negotiate_impl_write_spec.ml for this case) is proved by the lift of  *)
(* the theorem of s2n_ccs_send message_send                                  *)
(* (s2n_handshake_message_send_ccs_hwm_spec.ml): the antecedent of the       *)
(* callee from the invariant of the drivers (S2N_IMS_CCS_PRE1_TAC to         *)
(* PRE4_TAC and the dispatcher of the conjuncts), then the postcondition     *)
(* after the call for each outcome (the fields of the connection that the    *)
(* call keeps, the keep lemmas of s2n_imw_ms_keep.ml, the blindness lemma    *)
(* for the rest of the invariant, the abstract state of the server after the *)
(* records written).                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_keep.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_blind_proof.ml";;

let ims_vs_ccs, ims_steps_ccs, inst_ccs =
  ims_plan (inst [`:L`,`:K`]
    S2N_HANDSHAKE_MESSAGE_SEND_CCS_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT)
    ccs_explicit ["cfg","cfgp"];;

let s2n_ims_ccs_thm0 =
  SPECL inst_ccs (INST_TYPE [`:L`,`:K`]
    S2N_HANDSHAKE_MESSAGE_SEND_CCS_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let s2n_ims_ccs_thm =
  CONV_RULE(DEPTH_CONV BETA_CONV) (ims_norm_thm s2n_ims_ccs_thm0);;

let ims_steps_ccs = map (fun (gv,rd) -> gv, ims_norm_tm rd) ims_steps_ccs;;

(* ---- the antecedent of the callee, from the invariant ------------------ *)
(* the heap ghost steps: the whole memory, the size of the blob of
   handshake.io *)
let ims_extra_steps =
  [`mem0:int64->byte`, `read memory`;
   `ihsz:int32`, `read (memory :> bytes32 (word_add conn (word 1880)))`];;

let ccs_bl = `[conn:int64,4280; odata:int64,val(osize:int32);
               ip:int64,952; iodata:int64,val(ihsz:int32); cfgp:int64,552]`;;

let ccs_ne = subst [ccs_bl, `bl:(int64#num)list`]
  `PAIRWISE (\x y. ~(x = y)) (MAP FST (bl:(int64#num)list))`;;

let ims_t_tac (f:goal -> tactic) : tactic = fun g -> f g g;;

let ims_der (f:goal -> thm) : tactic = ims_derive f;;

let ims_dera (f:goal -> thm) : tactic = ims_split_tac f;;

let ims_prove_here (tm:term) (f:goal -> tactic) : tactic = fun g ->
  (SUBGOAL_THEN tm ASSUME_TAC THENL [f g; ALL_TAC]) g;;

let S2N_IMS_CCS_PRE1_TAC =
  S2N_IMS_UNFOLD_TAC THEN
  S2N_IMS_PROJ_TAC "s2n_srv_cb" [s2n_srv_cb] THEN
  S2N_IMS_PROJ_TAC "s2n_int_aead" [s2n_int_aead] THEN
  S2N_IMS_PROJ_TAC "s2n_int_out" [s2n_int_out] THEN
  S2N_IMS_PROJ_TAC "s2n_ims_facts" [s2n_ims_facts] THEN
S2N_IMS_PROJ_TAC "s2n_int_hio" [s2n_int_hio] THEN
  S2N_IMS_PROJ_TAC "s2n_int_bufs" [s2n_int_bufs; s2n_int_stuffer; ALL] THEN
  S2N_IMS_PROJ_TAC "s2n_srv_heap" [s2n_srv_heap] THEN
  S2N_IMS_PROJ_TAC "s2n_int_misc" [s2n_int_misc] THEN
  (* the facts of the ccs flight *)
  ims_der(fun g -> ims_mp `tls_g_fl g = [EvCcs F] ==> ~(odata:int64 = word 0)`
    `tls_g_fl g = [EvCcs F]` g) THEN
  ims_der(fun g -> ims_mp `~(ip:int64 = word 0) ==> MEM (ip,952) (live (h:H))`
    `~(ip:int64 = word 0)` g) THEN
  ims_dera(fun g ->
    let th = ims_mp `~(odata:int64 = word 0) ==> val(oalloc:int32) =
      val(osize:int32) /\ MEM (odata,val oalloc) (live (h:H)) /\ bit 0
      (og:byte) /\ MIN (val(mfl:int16)) 16384 + 22 <= val osize` `~(odata:int64
      = word 0)` g in
    REWRITE_RULE[CONJUNCT1 th] th) THEN
  ims_dera(fun g ->
    let (asl,_) = g in
    let nf = ims_find `~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)` g in
    let disj = snd(find (fun (_,th) -> let c = concl th in is_disj c && can
      (find_term (fun t -> t = `17413`)) c) asl) in
    REWRITE_RULE[nf] disj) THEN
  ims_dera(fun g -> MP (SPEC `ofl:byte` S2N_IMS_BIT0_W3) (ims_find `(ofl:byte)
    = word 3` g)) THEN
  S2N_IMS_OWNED_TAC(fun g -> [ims_find `~(ip:int64 = word 0)` g; ims_find
    `~(odata:int64 = word 0)` g; ims_find `~(iodata:int64 = word 0)` g;
    ims_find `bit 0 (ofl:byte)` g]);;

let S2N_IMS_CCS_PRE2_TAC =
  (* the configuration, the slots of the image, the static data *)
  ims_dera(fun g ->
    let (asl,_) = g in
    let cf = snd(find (fun (_,th) -> ims_has "s2n_cfg_ok" th) asl) in
    REWRITE_RULE (ims_ghost_eqs asl) (MATCH_MP S2N_IMS_CFG_FACTS cf)) THEN
  ims_dera(fun g ->
    let (asl,_) = g in
    let en = snd(find (fun (_,th) -> ims_has "s2n_srv_env" th) asl) in
    MATCH_MP S2N_IMS_ENV_SLOTS en) THEN
  ims_dera(fun g ->
    let (asl,_) = g in
    let en = snd(find (fun (_,th) -> ims_has "s2n_srv_env" th) asl) in
    MATCH_MP S2N_IMS_ENV_STATIC en) THEN
  (* bits of the flags word, cs and ra *)
  ims_der(fun g ->
    let (asl,_) = g in
    let gh = ims_ghost_eqs asl in
    let b2 = SPECL [`conn:int64`; `s:armstate`] S2N_IMS_BIT2 in
    REWRITE_RULE gh (REWRITE_RULE[GSYM b2] (ims_find `~bit 2 (read (memory :>
      bytes8 conn) s)` g))) THEN
  ims_der(fun g ->
    let (asl,_) = g in
    let gh = ims_ghost_eqs asl in
    let b17 = SPECL [`conn:int64`; `s:armstate`] S2N_IMS_BIT17 in
    REWRITE_RULE gh (REWRITE_RULE[GSYM b17] (ims_find `~bit 1 (read (memory :>
      bytes8 (word_add conn (word 2))) s)` g))) THEN
  ims_der(fun g ->
    let f0 = REWRITE_RULE[WORD_ADD_0] (ims_find `read (memory :> bytes64
      (word_add ip (word 0))) s = word (pc + 1067208)` g) in
    let gcs = ims_find `read (memory :> bytes64 ip) s = cs` g in
    TRANS (SYM gcs) f0) THEN
  ims_der(fun g ->
    let cseq = ims_find `(cs:int64) = word (pc + 1067208)` g in
    let gra = ims_find `read (memory :> bytes64 (word_add cs (word 48))) s =
      ra` g in
    let st = ims_find `read (memory :> bytes64 (word (pc + 1067256))) s = word
      (pc + 1029728)` g in
    let th = ims_pcnorm (REWRITE_RULE[cseq] gra) in
    TRANS (SYM th) st) THEN
  ims_der(fun g ->
    let raeq = ims_find `(ra:int64) = word (pc + 1029728)` g in
    let gflg = ims_find `read (memory :> bytes32 (word_add ra (word 12))) s =
      flg` g in
    let st = ims_find `read (memory :> bytes32 (word (pc + 1029740))) s = word
      0` g in
    let th = ims_pcnorm (REWRITE_RULE[raeq] gflg) in
    TRANS (SYM th) st) THEN
  (* arithmetic and no-wrap facts *)
  ims_der(fun g -> SPECL [`mfl:int16`; `htype:int32`] S2N_IMS_MX0) THEN
  ims_der(fun g ->
    let th = ims_find `MIN (val(mfl:int16)) 16384 + 22 <= val(osize:int32)` g
      in
    MP (SPEC `val(osize:int32)` (SPEC `val(mfl:int16)` (GENL [`a:num`;`b:num`]
      (ARITH_RULE `MIN a 16384 + 22 <= b ==> 0 < b`)))) th) THEN
  ims_der(fun g ->
    let th = ims_find `17413 <= val(ihsz:int32)` g in
    MP (SPEC `val(ihsz:int32)` (GENL [`b:num`] (ARITH_RULE `17413 <= b ==> 0 <
      b`))) th) THEN
  ims_der(fun g -> ims_ex_region `(conn:int64,4280)` g) THEN
  ims_der(fun g -> ims_ex_region `(odata:int64,val(osize:int32))` g) THEN
  ims_der(fun g -> ims_ex_region `(ip:int64,952)` g) THEN
  ims_der(fun g -> ims_ex_region `(iodata:int64,val(ihsz:int32))` g) THEN
  ims_der(fun g -> ims_ex_region `(cfgp:int64,552)` g) THEN
  ims_der(fun g -> ims_nowrap `(conn:int64,4280)` g) THEN
  ims_der(fun g -> ims_nowrap `(odata:int64,val(osize:int32))` g) THEN
  ims_der(fun g -> ims_nowrap `(ip:int64,952)` g) THEN
  ims_der(fun g -> ims_nowrap `(iodata:int64,val(ihsz:int32))` g) THEN
  ims_der(fun g -> ims_nowrap `(cfgp:int64,552)` g) THEN
  (* the configuration is apart from the out blob and the handshake blob *)
  ims_der(fun g ->
    let th = ims_find `val(osize:int32) = 0 \/ nonoverlapping (odata:int64,val
      osize) (cfgp:int64,552)` g in
    let pos = ims_find `0 < val(osize:int32)` g in
    let ne = MP (SPEC `val(osize:int32)` (GENL [`x:num`] (ARITH_RULE `0 < x ==>
      ~(x = 0)`))) pos in
    REWRITE_RULE[ne] th) THEN
  ims_der(fun g ->
    let th = ims_find `val(ihsz:int32) = 0 \/ nonoverlapping (iodata:int64,val
      ihsz) (cfgp:int64,552)` g in
    let pos = ims_find `0 < val(ihsz:int32)` g in
    let ne = MP (SPEC `val(ihsz:int32)` (GENL [`x:num`] (ARITH_RULE `0 < x ==>
      ~(x = 0)`))) pos in
    REWRITE_RULE[ne] th);;

let ccs_repr = subst [ccs_bl, `bl:(int64#num)list`] `s2n_hsee_carves_repr
  (heap_repr:H->armstate->bool) (live:H->(int64#num)list) bl (h:H)
  (s:armstate)`;;

let ccs_carved_live = subst [ccs_bl, `bl:(int64#num)list`] `ALL (\blk. read
  (memory :> bytes blk) (s:armstate) = read (bytes blk) (mem0:int64->byte))
  (s2n_hsee_carves_live (live:H->(int64#num)list) bl (h:H))`;;

let S2N_IMS_CCS_PRE3_TAC =
  (* regions inside regions *)
  ims_prove_here `contained (word_sub (stackpointer:int64) (word((sk + cbw) +
    4368)),(sk + cbw) + 4368) (word_sub stackpointer (word(sk + n)),sk + n)`
   (fun g -> MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [UNDISCH_TAC `4368 + cbw <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN CONV_TAC
        NUM_REDUCE_CONV THEN ARITH_TAC]) THEN
  ims_prove_here `contained (word 0:int64,1) (word 0:int64,4096)`
   (fun g -> REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0;
     DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV) THEN
  MAP_EVERY (fun tm ->
    ims_prove_here tm (fun g -> MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN
      ARITH_TAC))
   [`contained (word(pc + 1067208):int64,104) (word(pc + 1016080),205832)`;
    `contained (word(pc + 1029728):int64,24) (word(pc + 1016080),205832)`;
    `contained (word(pc + 1017784):int64,104) (word(pc + 1016080),205832)`]
      THEN
  ims_prove_here `contained (cs:int64,104) (word(pc + 1016080):int64,205832)`
   (fun g -> SUBST1_TAC(ims_find `(cs:int64) = word(pc + 1067208)` g) THEN
             MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC) THEN
  ims_prove_here `contained (ra:int64,24) (word(pc + 1016080):int64,205832)`
   (fun g -> SUBST1_TAC(ims_find `(ra:int64) = word(pc + 1029728)` g) THEN
             MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC) THEN
  ims_prove_here `contained (word_add (iodata:int64)
    (word(val(irc:int32))),val(word_sub (iwc:int32) irc))
    (iodata,val(ihsz:int32))`
   (fun g ->
     MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
     MP_TAC(ISPEC `ihsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
     DISCH_TAC THEN
     SUBGOAL_THEN `val(word_sub (iwc:int32) irc) = val iwc - val irc`
       SUBST1_TAC THENL
      [MATCH_MP_TAC S2N_IMS_VAL_SUB32 THEN ACCEPT_TAC(ims_find `val(irc:int32)
        <= val(iwc:int32)` g); ALL_TAC] THEN
     CONJ_TAC THENL
      [MP_TAC(ims_find `val(irc:int32) <= val(iwc:int32)` g) THEN
       MP_TAC(ims_find `val(iwc:int32) <= val(read (memory :> bytes32 (word_add
         conn (word 1904))) s)` g) THEN
       MP_TAC(ims_find `val(read (memory :> bytes32 (word_add conn (word
         1904))) s) <= val(ihsz:int32)` g) THEN
       ARITH_TAC;
       FIRST_ASSUM(fun th -> if concl th = `val(ihsz:int32) < 2 EXP 32` then
         MP_TAC th else NO_TAC) THEN
       CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]) THEN
  (* the regions apart from the first page and the carving *)
  ims_der(fun g ->
    MATCH_MP S2N_IMS_ALL_NOV_CONTAINED
     (CONJ (ims_find `contained (word 0:int64,1) (word 0:int64,4096)` g)
           (ims_find `ALL (nonoverlapping (word 0:int64,4096))
             (regions:(int64#num)list)` g))) THEN
  ims_prove_here (mk_comb(`s2n_hsee_carves_ok`, ccs_bl))
   (fun g -> REWRITE_TAC[s2n_hsee_carves_ok; FST; SND] THEN REPEAT CONJ_TAC
     THEN
     FIRST [ARITH_TAC; ACCEPT_TAC(ims_find `val(conn:int64) + 4280 <= 2 EXP 64`
       g);
            ACCEPT_TAC(ims_find `val(odata:int64) + val(osize:int32) <= 2 EXP
              64` g);
            ACCEPT_TAC(ims_find `val(iodata:int64) + val(ihsz:int32) <= 2 EXP
              64` g);
            ACCEPT_TAC(ims_find `val(cfgp:int64) + 552 <= 2 EXP 64` g);
            ACCEPT_TAC(ims_find `val(ip:int64) + 952 <= 2 EXP 64` g);
            ACCEPT_TAC(ims_find `0 < val(osize:int32)` g);
            ACCEPT_TAC(ims_find `0 < val(ihsz:int32)` g)]) THEN
  ims_prove_here (mk_comb(`ALL (nonoverlapping (ea:int64,el:num))`, ccs_bl))
   (fun g -> REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
     ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN IMS_NOV_ATOM_TAC) THEN
  ims_dera(fun g ->
    let (asl,_) = g in
    let ths = map snd asl in
    let am = ims_find `allocator_model (regions:(int64#num)list) align
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
      (alloc:H->num->int64#H) (free:H->int64->H)` g in
    let mc = find (fun th -> ims_has "malloc_contract_ib" th &&
      not(is_forall(concl th))) ths in
    let fc = find (fun th -> ims_has "free_contract_ib" th &&
      not(is_forall(concl th))) ths in
    let n0 = ims_find `ALL (nonoverlapping (word 0:int64,1))
      (regions:(int64#num)list)` g in
    let ok = ims_find (mk_comb(`s2n_hsee_carves_ok`, ccs_bl)) g in
    let ne = ims_find (mk_comb(`ALL (nonoverlapping (ea:int64,el:num))`,
      ccs_bl)) g in
    let th = MATCH_MP S2N_HSEE_CARVES_MODEL (end_itlist CONJ
      [am;mc;fc;n0;ok;ne]) in
    let m = CONJUNCT1 th and ib = CONJUNCT1(CONJUNCT2 th) and fi =
      CONJUNCT2(CONJUNCT2 th) in
    end_itlist CONJ [m; ib; fi; MATCH_MP ALLOC_IB_MALLOC_OLD (CONJ m ib);
      MATCH_MP ALLOC_IB_FREE_OLD (CONJ m fi)]) THEN
  ims_prove_here ccs_ne
   (fun g -> REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN REPEAT CONJ_TAC THEN
     IMS_NE_TAC) THEN
  ims_prove_here ccs_repr
   (fun g -> MP_TAC(MP (SPECL [ccs_bl; `heap_repr:H->armstate->bool`;
     `live:H->(int64#num)list`; `h:H`; `s:armstate`] S2N_HSEE_CARVES_REPR)
     (ims_find ccs_ne g)) THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
  ims_prove_here ccs_carved_live
   (fun g -> REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; READ_COMPONENT_COMPOSE]
     THEN
     REPEAT STRIP_TAC THEN REWRITE_TAC[ims_find `read memory (s:armstate) =
       (mem0:int64->byte)` g]) THEN
  (* the hio holds the ccs byte *)
  ims_der(fun g -> ims_mp `tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs conn s`
    `tls_g_fl g = [EvCcs F]` g) THEN
  S2N_IMS_PROJ_TAC "s2n_srv_io_ccs" [s2n_srv_io_ccs; s2n_srv_io_sending] THEN
  ims_der(fun g -> CONV_RULE(RAND_CONV(REWRITE_CONV[LENGTH] THENC
    NUM_REDUCE_CONV)) (ims_find `val(iwc:int32) = LENGTH [word 1:byte]` g));;

let S2N_IMS_CCS_PRE4_TAC =
  (* the stack window and the local above the stack pointer *)
  ims_der(fun g ->
    let pos = ARITH_RULE `4368 + cbw <= n ==> 0 < sk + n` in
    MATCH_MP S2N_IMS_STK_ABOVE
     (CONJ (MP pos (ims_find `4368 + cbw <= n` g))
       (CONJ (ims_find `sk + n <= val(stackpointer:int64)` g)
             (ims_find `nonoverlapping (word_sub (stackpointer:int64) (word(sk
               + n)),sk + n) (word 0:int64,4096)` g)))) THEN
  ims_prove_here `((sk + cbw) + 4368) + 120 + 4 <= 2 EXP 64`
   (fun g ->
     MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64]
       THEN
     MP_TAC(ims_find `(sk + n) + 4096 <= val(stackpointer:int64)` g) THEN
     MP_TAC(ims_find `4368 + cbw <= n` g) THEN CONV_TAC NUM_REDUCE_CONV THEN
       ARITH_TAC) THEN
  ims_der(fun g -> MP (SPECL [`stackpointer:int64`; `(sk + cbw) + 4368`; `120`]
    S2N_IMS_STACK_LOCAL) (ims_find `((sk + cbw) + 4368) + 120 + 4 <= 2 EXP 64`
    g)) THEN
  ims_dera(fun g ->
    let (asl,_) = g in
    let is_cons_tm t = try ignore(dest_cons t); true with Failure _ -> false in
    let ex = snd(find (fun (_,th) ->
      ims_has "ALL" th &&
      (try rand(rand(rator(concl th))) =
             `(word_add (stackpointer:int64) (word 120),4)` &&
           is_cons_tm(rand(concl th))
       with Failure _ -> false)) asl) in
    REWRITE_RULE[ALL] ex);;

(* ---- the dispatcher for the conjuncts of the antecedent ----------------- *)
let ims_report (tac:tactic) : tactic = fun g ->
  try tac g with Failure m ->
    (print_string ("FAILED ON: " ^ string_of_term (snd g) ^ " :: " ^ m ^ "\n");
      failwith m);;

let ims_guard (p:term->bool) (t:tactic) : tactic = fun (asl,w) ->
  if p w then t (asl,w) else failwith "ims_guard";;

let ims_is (pat:term) (w:term) = w = pat;;

let ims_head (nm:string) (w:term) =
  try fst(dest_const(fst(strip_comb w))) = nm with Failure _ -> false;;

let ims_cond_ne (eqtm:term) (ne1:term) (ne2:term) : tactic = fun g ->
  let e = ims_find eqtm g in
  (SUBST1_TAC e THEN COND_CASES_TAC THENL
    [ACCEPT_TAC (ims_find ne1 g); ACCEPT_TAC (ims_find ne2 g)]) g;;

let ims_secne = `~(read (memory :> bytes64 (word_add conn (word 176))) s = word
  0)`;;

let ims_ipne = `~(ip:int64 = word 0)`;;

let ims_pcne k = ims_t_tac(fun g ->
  let eq = ims_find (mk_eq(mk_var((if k = 1067208 then "cs" else
    "ra"),`:int64`), mk_comb(`word:num->int64`,mk_binop `(+):num->num->num`
    `pc:num` (mk_numeral(Num.num_of_int k))))) g in
  SUBST1_TAC eq THEN MATCH_MP_TAC S2N_IMS_WORD_NE0 THEN CONJ_TAC THENL
   [ARITH_TAC;
    MP_TAC(ims_find `pc + 1016080 + 205832 <= 2 EXP 64` g) THEN CONV_TAC
      NUM_REDUCE_CONV THEN ARITH_TAC]);;

let ims_label (nm:string) (tac:tactic) : tactic = fun g ->
  try tac g with Failure m ->
    (print_string ("SUBGOAL " ^ nm ^ " FAILED (" ^ m ^ "): " ^ string_of_term
      (snd g) ^ "\n"); failwith m);;

let ims_ccs_ctx2_tac =
  REWRITE_TAC[s2n_record_writev_params_gcc13_O2] THEN REPEAT CONJ_TAC THEN
  FIRST
   [ims_guard (ims_is `0 < s2n_record_writev_payload_gcc13_O2 (mfl:int16)
     (ovr:int32) (htype:int32)`)
      (ims_t_tac(fun g -> REWRITE_TAC[ims_find `(ovr:int32) = word 0` g;
        S2N_IMS_MX0] THEN MP_TAC(ims_find `~(val(mfl:int16) = 0)` g) THEN
        ARITH_TAC));
    ims_guard (ims_is `s2n_record_writev_payload_gcc13_O2 (mfl:int16)
      (ovr:int32) (htype:int32) < 2 EXP 16`)
      (ims_t_tac(fun g -> REWRITE_TAC[ims_find `(ovr:int32) = word 0` g;
        S2N_IMS_MX0] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC));
    ims_guard (ims_is `~((cp:int64) = word 0)`)
      (ims_cond_ne `(cp:int64) = (if 1 <= tls_nfin (tls_ev_msgs (tls_g_tr g))
        then read (memory :> bytes64 (word_add conn (word 176))) s else ip)`
        ims_secne ims_ipne);
    ims_guard (ims_is `~((spp:int64) = word 0)`)
      (ims_cond_ne `(spp:int64) = (if tls_sent_sh (tls_ev_msgs (tls_g_tr g))
        then read (memory :> bytes64 (word_add conn (word 176))) s else ip)`
        ims_secne ims_ipne);
    ims_guard (ims_is `~((ip:int64) = word 0)`) (FIRST_ASSUM ACCEPT_TAC);
    ims_guard (ims_is `~((cs:int64) = word 0)`) (ims_pcne 1067208);
    ims_guard (ims_is `~((ra:int64) = word 0)`) (ims_pcne 1029728);
    ims_guard (ims_is `~bit 2 (flg:int32)`)
      (ims_t_tac(fun g -> REWRITE_TAC[ims_find `(flg:int32) = word 0` g;
        BIT_WORD_0]))];;

let ims_ccs_neg_ante =
  ims_t_tac(fun g ->
   SUBGOAL_THEN `~(val(osize:int32) < val(owc:int32) + val(word_sub (iwc:int32)
     irc))` ASSUME_TAC THENL
    [MP_TAC(MP (SPECL [`iwc:int32`;`irc:int32`] S2N_IMS_VAL_SUB32) (ims_find
      `val(irc:int32) <= val(iwc:int32)` g)) THEN
     MP_TAC(ims_find `val(iwc:int32) = 1` g) THEN
     REWRITE_TAC[ims_find `(owc:int32) = word 0` g; VAL_WORD_0] THEN
     MP_TAC(ims_find `MIN (val(mfl:int16)) 16384 + 22 <= val(osize:int32)` g)
       THEN ARITH_TAC;
     FIRST_ASSUM(fun th -> if is_neg(concl th) && is_comb (rand(concl th)) &&
       (try fst(dest_const(rator(rator(rand(concl th))))) = "<" with _ ->
       false) then REWRITE_TAC[th] else NO_TAC)]);;

let rec ims_ccs_a_tac : tactic = fun g ->
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    ims_guard (ims_is `48 <= cbw`) (UNDISCH_TAC `256 <= cbw` THEN ARITH_TAC);
    ims_guard (ims_is `(sk + cbw) + 4368 <= val(stackpointer:int64)`)
      (UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN UNDISCH_TAC `4368 +
        cbw <= n` THEN ARITH_TAC);
    ims_guard (ims_head "s2n_record_write_writev_contract3_gcc13_O2")
      (MATCH_MP_TAC S2N_IMS_RWD3_DISCH THEN
        REWRITE_TAC[s2n_record_write_writev_ctx2_gcc13_O2] THEN
        ims_ccs_ctx2_tac);
    ims_guard (ims_head "ALLPAIRS") (REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE] THEN
      REPEAT CONJ_TAC THEN ims_report (IMS_ATOM_TAC ccs_bl));
    ims_guard (ims_head "PAIRWISE") (REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE] THEN
      REPEAT CONJ_TAC THEN ims_report (IMS_ATOM_TAC ccs_bl));
    ims_guard (ims_head "ALL") (REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE] THEN
      REPEAT CONJ_TAC THEN ims_report (IMS_ATOM_TAC ccs_bl));
    ims_guard (fun w -> ims_dest_nov w <> None) (IMS_ATOM_TAC ccs_bl);
    ims_guard (ims_is `~(word_add (stackpointer:int64) (word 120) = word 0)`)
      (MATCH_MP_TAC S2N_IMS_NOV_NE THEN MAP_EVERY EXISTS_TAC [`4`; `1`] THEN
       REPEAT CONJ_TAC THENL [ARITH_TAC; ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
    ims_guard (ims_is `val(orc:int32) <= val(owc:int32)`)
      (ims_t_tac(fun g -> REWRITE_TAC[ims_find `(orc:int32) = word 0` g;
        ims_find `(owc:int32) = word 0` g; VAL_WORD_0; LE_REFL]));
    ims_guard (ims_is `val(owc:int32) <= val(osize:int32)`)
      (ims_t_tac(fun g -> REWRITE_TAC[ims_find `(owc:int32) = word 0` g;
        VAL_WORD_0; LE_0]));
    ims_guard (ims_is `val(iodata:int64) + val(iwc:int32) <= 2 EXP 64`)
      (ims_t_tac(fun g ->
        MP_TAC(ims_find `val(iodata:int64) + val(ihsz:int32) < 2 EXP 64` g)
          THEN
        MP_TAC(ims_find `val(iwc:int32) <= val(read (memory :> bytes32
          (word_add conn (word 1904))) s)` g) THEN
        MP_TAC(ims_find `val(read (memory :> bytes32 (word_add conn (word
          1904))) s) <= val(ihsz:int32)` g) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC));
    ims_guard (fun w -> is_imp w && (try lhand w = `~((iwc:int32) = irc)` with
      Failure _ -> false))
      (ims_t_tac(fun g ->
        DISCH_TAC THEN
        REWRITE_TAC[ims_find `(ovr:int32) = word 0` g; S2N_IMS_MX0; ims_find
          `(owc:int32) = word 0` g; VAL_WORD_0] THEN
        MP_TAC(ims_find `MIN (val(mfl:int16)) 16384 + 22 <= val(osize:int32)`
          g) THEN ARITH_TAC));
    ims_guard (fun w -> is_imp w && (try rand(w) = `~bit 1 (ofl:byte)` with
      Failure _ -> false)) ims_ccs_neg_ante;
    (fun g -> if is_imp(snd g) then (DISCH_TAC THEN REPEAT CONJ_TAC THEN
      ims_report ims_ccs_a_tac) g else failwith "no")] g;;

(* ---- the facts about the state that the callee reads -------------------- *)
let ims_ccs_p_tac : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (* ~(cfgp = 0) ==> the facts of the configuration *)
    (fun g -> if is_imp(snd g) then (DISCH_TAC THEN CONJ_TAC THEN FIRST_ASSUM
      ACCEPT_TAC) g else failwith "no");
    (* the slots through the record algorithm ra *)
    ims_t_tac(fun g ->
      let raeq = ims_find `(ra:int64) = word (pc + 1029728)` g in
      REWRITE_TAC[raeq] THEN
      REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV
        NUM_ADD_CONV) THEN
      FIRST_ASSUM ACCEPT_TAC)];;

let ims_rec_stmt = `!(SEAL:num->byte list->byte list->byte list->byte
  list->byte list)
    ivb spv (mx:num) (nxt:num->byte->byte list->num) (sv:num) (b:byte).
     1 <= mx
     ==> s2n_records_gcc13_O2
           (\x y d. s2n_record_writev_record_gcc13_O2 T SEAL 0 [] ivb
                      (bytelist_of_num 8 x) spv y d)
           nxt sv
           (s2n_handshake_fragments_gcc13_O2 (word 20) F (word 0)
              (s2n_handshake_chunks_gcc13_O2 mx [b] (LENGTH [b]) 0)) =
         tls_plain (word 20) [b]`;;

let S2N_IMS_CCS_REC = prove(ims_rec_stmt,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LENGTH; ARITH_RULE `SUC 0 = 1`] THEN
  REWRITE_TAC[ARITH_RULE `1 = SUC 0`] THEN
  REWRITE_TAC[s2n_handshake_chunks_gcc13_O2; LENGTH] THEN
  REWRITE_TAC[ARITH_RULE `~(SUC 0 <= 0)`; ARITH_RULE `SUC 0 - 0 = 1`;
              COND_CLAUSES] THEN
  SUBGOAL_THEN `MIN 1 mx = 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `1 = SUC 0`; SUB_LIST_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `SUC 0 = 1`; SUB_LIST_CLAUSES; SUB_LIST_LENGTH;
    LENGTH] THEN
  REWRITE_TAC[s2n_handshake_fragments_gcc13_O2; s2n_flush_alerts_gcc13_O2] THEN
  REWRITE_TAC[MAP; APPEND_NIL; APPEND; s2n_records_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[s2n_record_writev_record_gcc13_O2;
              s2n_record_writev_version_gcc13_O2; tls_plain; APPEND_NIL] THEN
  SUBGOAL_THEN `~(word 20:byte = word 22)` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ====== the terms of the footprints of the callee (ccs case) ====== *)

let ims_wa = `[word_sub (stackpointer:int64) (word ((sk + cbw) + 4368)),(sk +
  cbw) + 4368; tlsb:int64,36; word_add stackpointer (word 120),4]`;;

let ims_wb = `[io:int64,(iol:num); eloc:int64,4; odata:int64,val(osize:int32);
  word_add odata (word (val(owc:int32))),val(word_sub (iwc:int32) irc);
  s2n_record_writev_own_gcc13_O2 (mode:int32) (ip:int64) 936 944,8;
  ka:int64,(kl:num)]`;;

let ims_pcs = `[conn:int64,4; word_add conn (word 576),16; word_add conn (word
  1776),12; word_add conn (word 1858),1; word_add conn (word 1896),4; word_add
  conn (word 1908),1; word_add conn (word 2104),8]`;;

let ims_rc = list_mk_icomb "s2n_hsee_carves" [ccs_bl;
  `regions:(int64#num)list`];;

let ims_wfull_app = subst [ims_wa,`Wa:(int64#num)list`;
  ims_wb,`Wb:(int64#num)list`; ims_pcs,`Pcs:(int64#num)list`] `APPEND
  (Wa:(int64#num)list) (APPEND (Pcs:(int64#num)list) (Wb:(int64#num)list))`;;

let ims_wlift = `[word_sub (stackpointer:int64) (word (sk + n)),sk + n;
  tlsb:int64,36; word_add stackpointer (word 120),4; ka:int64,(kl:num);
  io:int64,(iol:num); eloc:int64,4]`;;

let ims_cond_tm = `bit 2 (cfl:int32) \/ ~(cfgp:int64 = word 0) /\ bit 1
  (fflags:byte)`;;

let ims_aft_find (p:term->bool) (g:goal) = snd(find (fun (_,th) -> p (concl
  th)) (fst g));;

let ims_frc =
  subst [ims_wa,`Wa:(int64#num)list`; ims_wb,`Wb:(int64#num)list`;
    ims_pcs,`Pcs:(int64#num)list`; ims_rc,`R:(int64#num)list`]
  `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND (Wa:(int64#num)list) (APPEND
      (Pcs:(int64#num)list) (Wb:(int64#num)list)))) ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) (R:(int64#num)list))) (s:armstate)
      (s':armstate)`;;

let ims_frame_ex_tm =
  mk_comb(mk_comb(`ALL:((int64#num)->bool)->(int64#num)list->bool`,
  mk_abs(`r:int64#num`,
  mk_comb(mk_comb(`EX:((int64#num)->bool)->(int64#num)list->bool`,
  mk_comb(`contained:(int64#num)->(int64#num)->bool`, `r:int64#num`)),
  list_mk_icomb "APPEND" [ims_wlift; `regions:(int64#num)list`]))),
  list_mk_icomb "APPEND" [ims_wfull_app; ims_rc]);;

let ims_own = `s2n_record_writev_own_gcc13_O2 (mode:int32) (ip:int64) 936
  944,8`;;

let ims_wa2 = mk_list(dest_list ims_wa @ dest_list ims_pcs @
  [`io:int64,(iol:num)`; `eloc:int64,4`; `odata:int64,val(osize:int32)`;
  `word_add (odata:int64) (word (val(owc:int32))),val(word_sub (iwc:int32)
  irc)`], `:int64#num`);;

let ims_wb2 = `[ka:int64,(kl:num)]`;;

let ims_frc2 =
  subst [ims_wa2,`Wa:(int64#num)list`; ims_wb2,`Wb:(int64#num)list`;
    ims_rc,`R:(int64#num)list`; ims_own,`P:int64#num`]
  `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND Wa (CONS P Wb))) ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) R)) (s:armstate) (s':armstate)`;;

let ims_wbl = `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
  tlsb:int64,36;
   word_add stackpointer (word 120),4; eloc:int64,4; io:int64,(iol:num);
     conn:int64,4;
   word_add conn (word 576),16; word_add conn (word 1752),40;
   word_add conn (word 1858),1; word_add conn (word 1896),4;
   word_add conn (word 1908),1; word_add conn (word 2104),8;
   ka:int64,(kl:num);
   read (memory :> bytes64 (word_add conn (word 1752))) (s:armstate),
   val(read (memory :> bytes32 (word_add conn (word 1760))) s);
   word_add (read (memory :> bytes64 (word_add conn (word 168))) s) (word
     936),16;
   word_add (read (memory :> bytes64 (word_add conn (word 176))) s) (word
     936),16]`;;

let ims_sec_tm = `read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate)`;;

let ims_sec_blk = `(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
  (s:armstate),952)`;;

let ims_mem_sec_tm = list_mk_icomb "MEM" [ims_sec_blk; list_mk_icomb
  "s2n_hsee_carves_live" [`live:H->(int64#num)list`; ccs_bl; `h:H`]];;

let ims_wfull_ex =
  mk_comb(mk_comb(`ALL:((int64#num)->bool)->(int64#num)list->bool`,
  mk_abs(`x:int64#num`,
  mk_comb(mk_comb(`EX:((int64#num)->bool)->(int64#num)list->bool`,
  mk_comb(`contained:(int64#num)->(int64#num)->bool`, `x:int64#num`)),
  ims_wbl))), ims_wfull_app);;

let ims_agree_tm =
  list_mk_forall([`a:int64`], mk_imp(
     mk_comb(`ALL (nonoverlapping (a:int64,1))`, list_mk_icomb "APPEND"
       [ims_wbl; ims_rc]),
     `read (memory :> bytes8 (a:int64)) (s':armstate) = read (memory :> bytes8
       a) (s:armstate)`));;

let ims_cl_s = list_mk_icomb "ALL" [`\blk. read (memory :> bytes blk)
  (s:armstate) = read (bytes blk) (mem0:int64->byte)`; list_mk_icomb
  "s2n_hsee_carves_live" [`live:H->(int64#num)list`; ccs_bl; `h:H`]];;

let ims_cl_s' = list_mk_icomb "ALL" [`\blk. read (memory :> bytes blk)
  (s':armstate) = read (bytes blk) (mem0:int64->byte)`; list_mk_icomb
  "s2n_hsee_carves_live" [`live:H->(int64#num)list`; ccs_bl; `h:H`]];;

let ims_ro' = `APPEND (tls_g_ro g) [TlsRec (word 20) [word 1:byte] F]`;;

let ims_S' = `APPEND (tls_g_S g) (tls_plain (word 20) [word 1:byte])`;;

let ims_gS = `s2n_ims_with g (APPEND (tls_g_ro g) [TlsRec (word 20) [word
  1:byte] F]) (APPEND (tls_g_S g) (tls_plain (word 20) [word 1:byte]))`;;

let ims_gF = `s2n_ims_with g (APPEND (tls_g_ro g) [TlsRec (word 20) [word
  1:byte] F]) (APPEND (tls_g_S g) (SUB_LIST(0,m) (tls_plain (word 20) [word
  1:byte])))`;;

let ims_hwm_tm = `read (memory :> bytes32 (word_add (conn:int64) (word 1784)))
  (s':armstate)`;;

let ims_ini_fam_tm = `!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off =
  32
          ==> read (memory :> bytes64 (word_add (ip:int64) (word off)))
            (s':armstate) =
              read (memory :> bytes64 (word_add ip (word off))) (s:armstate)`;;

let ims_blind_inst = s2n_imw_spec S2N_IMS_BLIND ["P",imwP; "h'",`h:H`;
  "bl",ccs_bl];;

(* the antecedent of the blindness lemma: each conjunct is a fact of the
   context, the equation of the parameters, the monotonicity of the live
   blocks for the same heap, the data pointer of out (through its ghost), the
   connection among the carved blocks, or the carved blocks as live blocks *)
let ccs_blind_ant_tac : tactic =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC;
         GEN_TAC THEN DISCH_THEN ACCEPT_TAC;
         (fun g -> (REWRITE_TAC[ims_find `read (memory :> bytes64 (word_add
            (conn:int64) (word 1752))) (s:armstate) = odata` g] THEN
            FIRST_ASSUM ACCEPT_TAC) g);
         REWRITE_TAC[MEM] THEN NO_TAC;
         REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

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

let ims_cfree_th off k =
  EQT_ELIM((REWRITE_CONV[s2n_ims_cfree] THENC NUM_REDUCE_CONV)
    (mk_comb(mk_comb(`s2n_ims_cfree`, mk_small_numeral off), mk_small_numeral
      k)));;

let ims_conn_unch off k (g:goal) : thm =
  let th = SPECL [`conn:int64`; ims_wa; ims_wb; ims_rc; mk_small_numeral off;
    mk_small_numeral k; `s:armstate`; `s':armstate`] S2N_IMS_CONN_UNCH in
  let a_wa = ims_find (mk_comb(`ALL (nonoverlapping (conn:int64,4280))`,
    ims_wa)) g in
  let a_wb = ims_find (mk_comb(`ALL (nonoverlapping (conn:int64,4280))`,
    ims_wb)) g in
  let a_r = ims_find (mk_comb(`ALL (nonoverlapping (conn:int64,4280))`,
    ims_rc)) g in
  let fr = ims_find ims_frc g in
  let th1 = MP th (end_itlist CONJ [ims_cfree_th off k; a_wa; a_wb; a_r; fr])
    in
  let (wd,rb) = ims_bk k in
  REWRITE_RULE[GSYM rb] (AP_TERM wd th1);;

let ims_cv1_unch off k (g:goal) : thm =
  let c = ims_norm (SPECL [`word_add (conn:int64) (word 4)`; mk_small_numeral
    (off - 4); mk_small_numeral k; `1748`] S2N_HSL_CONTAINED_OFF) in
  let c' = MP c (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl c)))) in
  let eq = TRANS (ims_find `read (memory :> bytes (word_add (conn:int64) (word
    4),1748)) (s':armstate) = cv1` g)
                 (SYM (ims_find `read (memory :> bytes (word_add (conn:int64)
                   (word 4),1748)) (s:armstate) = cv1` g)) in
  let r = MATCH_MP S2N_IMS_CONTAINED_READ (CONJ c' eq) in
  let (wd,rb) = ims_bk k in
  REWRITE_RULE[GSYM rb] (AP_TERM wd r);;

let ims_ini_unch off (g:goal) : thm =
  let a = mk_comb(mk_comb(`word_add:int64->int64->int64`, `ip:int64`),
    mk_comb(`word:num->int64`, mk_small_numeral off)) in
  let th = SPECL [`ip:int64`; `952`; ims_own; ims_wa2; ims_wb2; ims_rc; a; `8`;
    `s:armstate`; `s':armstate`] S2N_IMS_BLK_UNCH in
  let c = MP (SPECL [`ip:int64`; mk_small_numeral off; `8`; `952`]
    S2N_HSL_CONTAINED_OFF) (EQT_ELIM (NUM_REDUCE_CONV (mk_conj(`(OFF:num) + 8
    <= 952` |> subst [mk_small_numeral off,`OFF:num`], `952 < 2 EXP 64`)))) in
  let own_eq = ims_find `s2n_record_writev_own_gcc13_O2 (mode:int32) (ip:int64)
    936 944 = word_add ip (word 944)` g in
  let nv = REWRITE_RULE[own_eq] (SPEC_ALL (SPECL [`ip:int64`; mk_small_numeral
    off; `8`; `944`; `8`] S2N_IMS_NOV_OFFS)) in
  let nv' = MP nv (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl nv)))) in
  let nv'' = REWRITE_RULE[GSYM own_eq] nv' in
  let a_wa = ims_find (mk_comb(`ALL (nonoverlapping (ip:int64,952))`, ims_wa2))
    g in
  let a_wb = ims_find (mk_comb(`ALL (nonoverlapping (ip:int64,952))`, ims_wb2))
    g in
  let a_r = ims_find (mk_comb(`ALL (nonoverlapping (ip:int64,952))`, ims_rc)) g
    in
  let fr = ims_find ims_frc2 g in
  let th1 = MP th (end_itlist CONJ [c; nv''; a_wa; a_wb; a_r; fr]) in
  REWRITE_RULE[GSYM S2N_HSL_READ_BYTES64] (AP_TERM `word:num->int64` th1);;

let ims_rec_inst (th:thm) (pl:thm) : thm =
  let rec find_rec tm = if is_comb tm then (let h,_ = strip_comb tm in if
    is_const h && fst(dest_const h) = "s2n_records_gcc13_O2" then Some tm else
    (match find_rec (rator tm) with Some x -> Some x | None -> find_rec (rand
    tm))) else None in
  let t = match find_rec (concl th) with Some t -> t | None -> failwith
    "ims_rec_inst: none" in
  let lem = SPEC_ALL S2N_IMS_CCS_REC in
  let lhs = lhand(rand(concl lem)) in
  let (_,tmins,tyins) = term_match [] lhs t in
  let lem' = INST tmins (INST_TYPE tyins lem) in
  MP lem' pl;;

let ims_post_rewrite g th =
  let cf = EQF_INTRO (ims_find (mk_neg ims_cond_tm) g) in
  let pe = ims_find `(p:byte list) = []` g and xe = ims_find `(xl:byte list) =
    [word 1]` g in
  let pl = ims_find `1 <= s2n_record_writev_payload_gcc13_O2 (mfl:int16)
    (ovr:int32) (htype:int32)` g in
  let a1 = REWRITE_RULE[cf; pe; xe; COND_CLAUSES; APPEND] th in
  REWRITE_RULE[ims_rec_inst a1 pl; APPEND; APPEND_NIL] a1;;

let ims_owned_list (cf:goal->thm list) (g:goal) : thm list =
  let (asl,w) = g in
  let casefacts = cf g in
  let gh = ims_ghost_eqs asl in
  let ih = snd(find (fun (_,th) -> ims_has "s2n_int_heap" th) asl) in
  let unf = REWRITE_RULE[s2n_int_heap; s2n_owned; s2n_fp_blk; LET_DEF;
    LET_END_DEF] ih in
  let facts = CONJUNCTS unf in
  let cand = filter (fun th -> ims_has "PAIRWISE" th || ims_has "ALL" th) facts
    in
  let owned_ones = filter (fun th ->
    let l = rand(concl th) in
    try (let (hd1,_) = dest_cons l in fst(dest_pair hd1) = `conn:int64`)
    with Failure _ -> false) cand in
  let prep th = REWRITE_RULE [SND; ARITH_EQ] (REWRITE_RULE casefacts
                  (REWRITE_RULE gh (ims_norm th))) in
  let expand th = CONJUNCTS (prep (REWRITE_RULE[PAIRWISE; ALL] th)) in
  let all_facts = List.concat (map expand owned_ones) in
  filter (fun th -> not (ims_has_if th)) all_facts;;

let ims_cont_off x j k n =
  MP (SPECL [x; mk_small_numeral j; mk_small_numeral k; mk_small_numeral n]
    S2N_HSL_CONTAINED_OFF)
     (EQT_ELIM (NUM_REDUCE_CONV (mk_conj(mk_binop `(<=):num->num->bool`
       (mk_binop `(+):num->num->num` (mk_small_numeral j) (mk_small_numeral k))
       (mk_small_numeral n), mk_binop `(<):num->num->bool` (mk_small_numeral n)
       `2 EXP 64`))));;

let ims_case_tac =
  SUBGOAL_THEN `~(bit 2 (cfl:int32) \/ ~(cfgp:int64 = word 0) /\ bit 1
    (fflags:byte))` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(irc:int32) = 0` ASSUME_TAC THENL
   [MP_TAC(ASSUME `val(irc:int32) <= val(iwc:int32)`) THEN MP_TAC(ASSUME
     `val(iwc:int32) = 1`) THEN
    MP_TAC(ASSUME `~((iwc:int32) = irc)`) THEN REWRITE_TAC[GSYM VAL_EQ] THEN
      ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(irc:int32) = word 0` ASSUME_TAC THENL
   [MP_TAC(ASSUME `val(irc:int32) = 0`) THEN REWRITE_TAC[GSYM VAL_EQ;
     VAL_WORD_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(iwc:int32) = word 1` ASSUME_TAC THENL
   [MP_TAC(ASSUME `val(iwc:int32) = 1`) THEN REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
      THEN
  ims_derive(fun g ->
    let th = ims_find `read (memory :> bytelist (word_add odata (word (val
      (orc:int32))),val (owc:int32) - val orc)) s = (p:byte list)` g in
    let o1 = ims_find `(orc:int32) = word 0` g and o2 = ims_find `(owc:int32) =
      word 0` g in
    SYM(REWRITE_RULE[o1; o2; VAL_WORD_0; SUB_REFL; S2N_IMS_BYTELIST_0] th))
      THEN
  ims_derive(fun g ->
    let th = ims_find `read (memory :> bytelist (word_add iodata (word (val
      (irc:int32))),val (word_sub (iwc:int32) irc))) s = (xl:byte list)` g in
    let i1 = ims_find `(irc:int32) = word 0` g and i2 = ims_find `(iwc:int32) =
      word 1` g in
    let th' = REWRITE_RULE[i1; i2; VAL_WORD_0; WORD_ADD_0; WORD_SUB_0;
      VAL_WORD_1] th in
    let th13 = REWRITE_RULE[LENGTH; ARITH_RULE `SUC 0 = 1`] (ims_find `read
      (memory :> bytelist (iodata,LENGTH [word 1:byte])) s = [word 1]` g) in
    TRANS (SYM th') th13) THEN
  SUBGOAL_THEN `1 <= s2n_record_writev_payload_gcc13_O2 (mfl:int16) (ovr:int32)
    (htype:int32)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `~(val(mfl:int16) = 0)`) THEN
    REWRITE_TAC[S2N_IMS_MX0; ASSUME `(ovr:int32) = word 0`] THEN ARITH_TAC;
      ALL_TAC];;

let ims_ghost_tac =
  ims_dera(fun g ->
    let inv = snd(find (fun (_,th) -> ims_has "s2n_drv_inv" th && rand(concl
      th) = `s:armstate`) (fst g)) in
    REWRITE_RULE[S2N_IMS_INV_SPLIT] inv) THEN
  ims_derive(fun g ->
    let a = ims_find `s2n_srv_out (conn:int64) (tls_g_out (s2n_prims_of H SEAL
      OPEN pub pt dh ptv SIGN dps) g) (s:armstate)` g in
    let (asl,_) = g in
    let o1 = ims_find `(orc:int32) = word 0` g and o2 = ims_find `(owc:int32) =
      word 0` g in
    let th = REWRITE_RULE[s2n_srv_out; LET_DEF; LET_END_DEF] a in
    let th2 = REWRITE_RULE (ims_ghost_eqs asl @ [o1; o2; VAL_WORD_0; SUB_REFL;
      S2N_IMS_BYTELIST_0]) (ims_norm th) in
    SYM (CONJUNCT2 th2)) THEN
  ims_derive(fun g ->
    let t = ims_find `s2n_srv_io_ro (conn:int64) (g:tls_ghost) (s:armstate)` g
      in
    let th = REWRITE_RULE[s2n_srv_io_ro; LET_DEF; LET_END_DEF] t in
    let rc_eq = ims_find `read (memory :> bytes32 (word_add (conn:int64) (word
      1896))) (s:armstate) = (irc:int32)` g in
    let v0 = ims_find `val(irc:int32) = 0` g in
    let fl = ims_find `tls_g_fl g = [EvCcs F]` g in
    let th2 = REWRITE_RULE[rc_eq; v0; fl; COND_CLAUSES; EQ_REFL] th in
    CONJUNCT2 th2);;

let ims_shared_tac =
  (* the mode, the own region, containments *)
  ims_derive(fun g ->
    TRANS (SYM (ims_find `read (memory :> bytes32 (word_add conn (word 92))) s
      = (mode:int32)` g))
          (ims_find `read (memory :> bytes32 (word_add conn (word 92))) s =
            word 0` g)) THEN
  SUBGOAL_THEN `s2n_record_writev_own_gcc13_O2 (mode:int32) (ip:int64) 936 944
    = word_add ip (word 944)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_record_writev_own_gcc13_O2; ASSUME `(mode:int32) = word 0`]
     THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[COND_CLAUSES]; ALL_TAC]
      THEN
  SUBGOAL_THEN `contained (s2n_record_writev_own_gcc13_O2 (mode:int32)
    (ip:int64) 936 944,8) (ip,952)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `s2n_record_writev_own_gcc13_O2 (mode:int32) (ip:int64)
     936 944 = word_add ip (word 944)`] THEN
    MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (odata:int64) (word
    (val(owc:int32))),val(word_sub (iwc:int32) irc)) (odata,val(osize:int32))`
    ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `(owc:int32) = word 0`; ASSUME `(irc:int32) = word 0`;
     ASSUME `(iwc:int32) = word 1`; VAL_WORD_0; WORD_SUB_0; VAL_WORD_1] THEN
    MP_TAC(SPECL [`odata:int64`; `0`; `1`; `val(osize:int32)`]
      S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    MP_TAC(ASSUME `0 < val(osize:int32)`) THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC;
    ALL_TAC] THEN
  (* the pieces of the connection *)
  MAP_EVERY (fun (off,k) ->
    SUBGOAL_THEN (subst [mk_small_numeral off,`OFF:num`; mk_small_numeral
      k,`K:num`] `contained (word_add (conn:int64) (word OFF),K) (conn,4280)`)
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC])
   [(576,16);(1776,12);(1858,1);(1896,4);(1908,1);(2104,8)] THEN
  SUBGOAL_THEN `contained (conn:int64,4) (conn,4280)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `0`; `4`; `4280`] S2N_HSL_CONTAINED_OFF) THEN
     REWRITE_TAC[WORD_ADD_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  (* regions containing the pieces *)
  MAP_EVERY (fun piece ->
    SUBGOAL_THEN
      (mk_comb(mk_comb(`EX:((int64#num)->bool)->(int64#num)list->bool`,
      mk_comb(`contained:(int64#num)->(int64#num)->bool`, piece)),
      `regions:(int64#num)list`)) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN EXISTS_TAC `(conn:int64,4280)`
       THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC])
   (dest_list ims_pcs) THEN
  SUBGOAL_THEN `EX (contained (word_add (odata:int64) (word
    (val(owc:int32))),val(word_sub (iwc:int32) irc)))
    (regions:(int64#num)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN EXISTS_TAC
     `(odata:int64,val(osize:int32))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC]
      THEN
  SUBGOAL_THEN `EX (contained (s2n_record_writev_own_gcc13_O2 (mode:int32)
    (ip:int64) 936 944,8)) (regions:(int64#num)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN EXISTS_TAC `(ip:int64,952)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC]
      THEN
  (* the frame in the form of the lemmas, and its inclusion in the lift
     frame *)
  SUBGOAL_THEN ims_frc ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if has_const_named "MAYCHANGE" (concl th) &&
     has_const_named "MAP" (concl th) && has_const_named "s2n_hsee_carves"
     (concl th) && is_comb(concl th) && (try rand(rator(concl th)) =
     `s:armstate` with _ -> false) && not (has_const_named "APPEND" (concl th))
     then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[APPEND; MAP]; ALL_TAC] THEN
  SUBGOAL_THEN ims_frame_ex_tm ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[ALL_APPEND; ALL; S2N_IMS_EX_APPEND; EX; CONTAINED_REFL] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[S2N_IMS_EX_APPEND; EX;
        CONTAINED_REFL; GSYM DISJ_ASSOC] THEN
      REPEAT CONJ_TAC THEN
      REPEAT((DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC) ORELSE DISJ2_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPECL [ccs_bl; `regions:(int64#num)list`] S2N_HSEE_CARVES_ALL_EX)
        THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_ALL THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[S2N_IMS_EX_APPEND] THEN MESON_TAC[]];
    ALL_TAC];;

let ims_ea_tac =
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (ea:int64,el:num))`,
    ims_wfull_app)) ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN
     ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN IMS_ATOM_TAC ccs_bl; ALL_TAC]
     THEN
  SUBGOAL_THEN `read (memory :> bytes(ea:int64,el:num)) (s':armstate) = ev`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [ims_wfull_app; ims_rc; `ea:int64`; `el:num`; `s:armstate`;
     `s':armstate`] S2N_IMS_FRAME_BYTES2) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* ---- the outcome: the record is written ---- *)
let ims_succ_tac = EVERY [
  (* the posts in the form of the keep lemma *)
  ims_derive(fun g ->
    let a = ims_aft_find (fun c -> try lhand c = `(outpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s':armstate))` && has_const_named
      "APPEND" c && has_const_named "COND" c with _ -> false) g in
    ims_post_rewrite g a);
  ims_derive(fun g ->
    let a = ims_aft_find (fun c -> try lhand c = `read (memory :> bytes64
      (word_add (conn:int64) (word 2104))) (s':armstate)` && has_const_named
      "COND" c with _ -> false) g in
    REWRITE_RULE[LENGTH; S2N_IMS_PLAIN_LENGTH; ADD_CLAUSES] (ims_post_rewrite g
      a));
  ims_derive(fun g ->
    let cf = EQF_INTRO (ims_find (mk_neg ims_cond_tm) g) in
    let a = ims_aft_find (fun c -> try lhand c = `read (memory :> bytes8
      (word_add (conn:int64) (word 1908))) (s':armstate)` && has_const_named
      "COND" c with _ -> false) g in
    REWRITE_RULE[cf; COND_CLAUSES] a);
  (* the connection block *)
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (conn:int64,4280))`, ims_wa))
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN IMS_ATOM_TAC ccs_bl; ALL_TAC];
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (conn:int64,4280))`, ims_wb))
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN IMS_ATOM_TAC ccs_bl; ALL_TAC];
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (conn:int64,4280))`, ims_rc))
    ASSUME_TAC THENL
   [IMS_ATOM_TAC ccs_bl; ALL_TAC];
  MAP_EVERY (fun (off,k) -> ims_derive(ims_conn_unch off k))
   [(1752,8);(1872,8);(168,8);(176,8);(1608,8);(1912,8);
    (1760,4);(1764,4);(1880,4);(1884,4);(1900,4);(1904,4);
    (1768,1);(1788,1);(1888,1);(2064,2);(2028,4);(2032,4);(2060,4)];
  ims_derive(ims_cv1_unch 576 8);
  ims_derive(ims_cv1_unch 584 8);
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes32 (word_add
    (conn:int64) (word 2028))) (s':armstate) = read (memory :> bytes32
    (word_add conn (word 2028))) (s:armstate)` g)
    (TRANS (ims_find `read (memory :> bytes32 (word_add (conn:int64) (word
      2028))) (s:armstate) = htype` g) (ims_find `(htype:int32) = ht` g)));
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes32 (word_add
    (conn:int64) (word 2032))) (s':armstate) = read (memory :> bytes32
    (word_add conn (word 2032))) (s:armstate)` g)
    (ims_find `read (memory :> bytes32 (word_add (conn:int64) (word 2032)))
      (s:armstate) = mn` g));
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes32 (word_add
    (conn:int64) (word 2060))) (s':armstate) = read (memory :> bytes32
    (word_add conn (word 2060))) (s:armstate)` g)
    (ims_find `read (memory :> bytes32 (word_add (conn:int64) (word 2060)))
      (s:armstate) = sm` g));
  (* the secure parameters *)
  ims_dera(fun g -> end_itlist CONJ (ims_owned_list (fun g ->
    [ims_find `~(ip:int64 = word 0)` g; ims_find `~(odata:int64 = word 0)` g;
     ims_find `~(iodata:int64 = word 0)` g; ims_find `bit 0 (ofl:byte)` g;
     ims_find `~(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
       (s:armstate) = word 0)` g]) g));
  SUBGOAL_THEN ims_mem_sec_tm ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; FST; MEM; DE_MORGAN_THM] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; IMS_NE_TAC]; ALL_TAC];
  ims_derive(fun g ->
    let all = ims_find ims_cl_s' g in
    let mm = ims_find ims_mem_sec_tm g in
    let th = MP (SPEC ims_sec_blk (REWRITE_RULE[GSYM ALL_MEM] all)) mm in
    let th = CONV_RULE(DEPTH_CONV BETA_CONV) th in
    let m0 = ims_find `read memory (s:armstate) = (mem0:int64->byte)` g in
    REWRITE_RULE[GSYM m0; GSYM READ_COMPONENT_COMPOSE] th);
  (* the initial parameters *)
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (ip:int64,952))`, ims_wa2))
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN IMS_ATOM_TAC ccs_bl; ALL_TAC];
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (ip:int64,952))`, ims_wb2))
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN IMS_ATOM_TAC ccs_bl; ALL_TAC];
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (ip:int64,952))`, ims_rc))
    ASSUME_TAC THENL
   [IMS_ATOM_TAC ccs_bl; ALL_TAC];
  SUBGOAL_THEN ims_frc2 ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if has_const_named "MAYCHANGE" (concl th) &&
     has_const_named "MAP" (concl th) && has_const_named "s2n_hsee_carves"
     (concl th) && is_comb(concl th) && (try rand(rator(concl th)) =
     `s:armstate` with _ -> false) && not (has_const_named "APPEND" (concl th))
     then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[APPEND; MAP]; ALL_TAC];
  MAP_EVERY (fun off -> ims_derive(ims_ini_unch off)) [0;8;16;24;32];
  SUBGOAL_THEN ims_ini_fam_tm ASSUME_TAC THENL
   [X_GEN_TAC `off:num` THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
     THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC];
  (* the handshake buffer *)
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (iodata:int64,val(ihsz:int32)))`,
    ims_wfull_app)) ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN IMS_ATOM_TAC ccs_bl;
     ALL_TAC];
  SUBGOAL_THEN `read (memory :> bytelist(iodata:int64,1)) (s':armstate) = read
    (memory :> bytelist(iodata,1)) (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMS_BYTELIST_KEEP THEN
    MP_TAC(SPECL [`iodata:int64`; `val(ihsz:int32)`; ims_wfull_app; ims_rc;
      `iodata:int64`; `1`; `s:armstate`; `s':armstate`] S2N_IMS_BLK_UNCH0) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`iodata:int64`; `0`; `1`; `val(ihsz:int32)`]
         S2N_HSL_CONTAINED_OFF) THEN
        REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
        MP_TAC(ISPEC `ihsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        MP_TAC(ASSUME `17413 <= val(ihsz:int32)`) THEN CONV_TAC NUM_REDUCE_CONV
          THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        IMS_ATOM_TAC ccs_bl;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];
  (* the contexts of the keys *)
  ims_dera(fun g ->
    let af = ims_find `aead_frame (aeadv:num->int64->(num#byte list)option)
      (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
      (mst:num) {actx:int64} {} {} (m':num)` g in
    let ea = ims_find `(aeadv:num->int64->(num#byte list)option) (m':num)
      (actx:int64) = aeadv mst actx` g in
    let m1 = ims_find `read (memory :> bytes (ka:int64,kl:num)) (s':armstate) =
      (m':num)` g in
    let m0 = ims_find `read (memory :> bytes (ka:int64,kl:num)) (s:armstate) =
      (mst:num)` g in
    REWRITE_RULE[GSYM m1; GSYM m0] (MATCH_MP S2N_IMS_AEAD_KEEP (CONJ af ea)));
  (* the footprint of the blindness lemma *)
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1776),12) (word_add conn
    (word 1752),40)` ASSUME_TAC THENL
   [MP_TAC(ims_norm(SPECL [`word_add (conn:int64) (word 1752)`; `24`; `12`;
     `40`] S2N_HSL_CONTAINED_OFF)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC; ALL_TAC];
  SUBGOAL_THEN `contained (odata:int64,val(osize:int32)) (read (memory :>
    bytes64 (word_add (conn:int64) (word 1752))) (s:armstate),val(read (memory
    :> bytes32 (word_add conn (word 1760))) s))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `read (memory :> bytes64 (word_add (conn:int64) (word
     1752))) (s:armstate) = odata`; ASSUME `read (memory :> bytes32 (word_add
     (conn:int64) (word 1760))) (s:armstate) = osize`; CONTAINED_REFL];
     ALL_TAC];
  SUBGOAL_THEN `contained (word_add (odata:int64) (word
    (val(owc:int32))),val(word_sub (iwc:int32) irc)) (read (memory :> bytes64
    (word_add (conn:int64) (word 1752))) (s:armstate),val(read (memory :>
    bytes32 (word_add conn (word 1760))) s))` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_TRANS THEN MAP_EVERY EXISTS_TAC [`odata:int64`;
     `val(osize:int32)`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC];
  SUBGOAL_THEN `contained (s2n_record_writev_own_gcc13_O2 (mode:int32)
    (ip:int64) 936 944,8) (word_add (read (memory :> bytes64 (word_add
    (conn:int64) (word 168))) (s:armstate)) (word 936),16)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `read (memory :> bytes64 (word_add (conn:int64) (word
     168))) (s:armstate) = ip`; ASSUME `s2n_record_writev_own_gcc13_O2
     (mode:int32) (ip:int64) 936 944 = word_add ip (word 944)`] THEN
    MP_TAC(ims_norm(SPECL [`word_add (ip:int64) (word 936)`; `8`; `8`; `16`]
      S2N_HSL_CONTAINED_OFF)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC; ALL_TAC];
  SUBGOAL_THEN ims_wfull_ex ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND; ALL; EX; CONTAINED_REFL] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[EX; CONTAINED_REFL] THEN
    REPEAT CONJ_TAC THEN
    REPEAT((DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC) ORELSE DISJ2_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC];
  SUBGOAL_THEN ims_agree_tm ASSUME_TAC THENL
   [MP_TAC(SPECL [ims_wfull_app; ims_wbl; ims_rc; `s:armstate`; `s':armstate`]
     S2N_IMS_AGREE_GEN) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM
      ACCEPT_TAC]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC];
  ims_derive(fun g -> MATCH_MP S2N_IMS_ALL_BLK_EQ (CONJ (ims_find ims_cl_s g)
    (ims_find ims_cl_s' g)));
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes (word_add
    (conn:int64) (word 4),1748)) (s':armstate) = cv1` g) (SYM (ims_find `read
    (memory :> bytes (word_add (conn:int64) (word 4),1748)) (s:armstate) = cv1`
    g)));
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes32 (conn:int64))
    (s':armstate) = cfl` g) (SYM (ims_find `read (memory :> bytes32
    (conn:int64)) (s:armstate) = cfl` g)));
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes8 (word_add
    (conn:int64) (word 1858))) (s':armstate) = word 0` g) (SYM (ims_find `read
    (memory :> bytes8 (word_add (conn:int64) (word 1858))) (s:armstate) = word
    0` g)));
  (* the blindness lemma: the rest of the invariant *)
  MP_TAC ims_blind_inst THEN ANTS_TAC THENL
   [ccs_blind_ant_tac;
    DISCH_THEN(LABEL_TAC "rest")];
  (* the abstract state after the record *)
  ims_dera(fun g ->
    let ro = ims_find `tls_ro_ok F (tls_items T [] (tls_g_tr g)) (tls_g_ro g)`
      g in
    let inv = ims_find `tls_inv_abs (s2n_prims_of H SEAL OPEN pub pt dh ptv
      SIGN dps) cfg g` g in
    let hd = ims_find `tls_head_ok (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
      dps) cfg g` g in
    let fl = ims_find `tls_g_fl g = [EvCcs F]` g in
    let out = ims_find `tls_g_out (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
      dps) g = []` g in
    MATCH_MP S2N_IMS_CCS_GHOST (end_itlist CONJ [inv; hd; fl; ro; out]));
  (* the premises of the keep lemma *)
  ims_derive(fun g -> REWRITE_RULE[GSYM (ims_find `read (memory :> bytes
    (io:int64,iol:num)) (s:armstate) = st` g)] (ims_find `(inpf:num->byte list)
    (read (memory :> bytes (io:int64,iol:num)) (s':armstate)) = inpf st` g));
  ims_derive(fun g -> REWRITE_RULE[GSYM (ims_find `read (memory :> bytes
    (io:int64,iol:num)) (s:armstate) = st` g)] (ims_find `(outpf:num->byte
    list) (read (memory :> bytes (io:int64,iol:num)) (s':armstate)) = APPEND
    (outpf st) (tls_plain (word 20) [word 1])` g));
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes32 (word_add
    (conn:int64) (word 1896))) (s':armstate) = iwc` g) (SYM (ims_find `read
    (memory :> bytes32 (word_add (conn:int64) (word 1900))) (s:armstate) = iwc`
    g)));
  (* the cursors of handshake.io are equal after the call *)
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes32 (word_add
    (conn:int64) (word 1896))) (s':armstate) = read (memory :> bytes32
    (word_add conn (word 1900))) (s:armstate)` g) (SYM (ims_find `read (memory
    :> bytes32 (word_add (conn:int64) (word 1900))) (s':armstate) = read
    (memory :> bytes32 (word_add conn (word 1900))) (s:armstate)` g)));
  ims_derive(fun g -> REWRITE_RULE[GSYM (ims_find `read (memory :> bytes8
    (word_add (conn:int64) (word 1908))) (s:armstate) = iofl` g)] (ims_find
    `read (memory :> bytes8 (word_add (conn:int64) (word 1908))) (s':armstate)
    = word_or iofl (word 4)` g));
  ims_derive(fun g -> REWRITE_RULE[GSYM (ims_find `read (memory :> bytes64
    (word_add (conn:int64) (word 2104))) (s:armstate) = wbo` g)] (ims_find
    `read (memory :> bytes64 (word_add (conn:int64) (word 2104))) (s':armstate)
    = word_add wbo (word 6)` g));
  ims_derive(fun g ->
    let h1 = ims_find `read (memory :> bytes32 (word_add (conn:int64) (word
      1760))) (s:armstate) = osize` g in
    let hw = snd(find (fun (_,th) -> try lhand(concl th) = ims_hwm_tm with _ ->
      false) (fst g)) in
    let hexp = rand(rand(concl hw)) in
    let bound = snd(find (fun (_,th) -> try is_binary "<=" (concl th) &&
      rand(concl th) = `val(osize:int32)` && lhand(concl th) = hexp with _ ->
      false) (fst g)) in
    REWRITE_RULE[GSYM h1] bound);
  ims_derive(fun g ->
    REWRITE_RULE[GSYM (ims_find `read (memory :> bytes64 (word_add (conn:int64)
      (word 1752))) (s:armstate) = odata` g)] (ims_find `~(odata:int64 = word
      0)` g));
  ims_derive(fun g ->
    MATCH_MP S2N_IMS_OUT_FULL (ims_find (subst [ims_gS,`gS:tls_ghost`] `tls_g_S
      gS = tls_g_wire (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) gS`)
      g));
  ims_derive(fun g -> TRANS (ims_find `read (memory :> bytes32 (word_add
    (conn:int64) (word 1896))) (s:armstate) = irc` g) (ims_find `(irc:int32) =
    word 0` g));
  (* the keep part of the invariant, from the lemma *)
  ims_dera(fun g ->
    let hw = snd(find (fun (_,th) -> try lhand(concl th) = ims_hwm_tm with _ ->
      false) (fst g)) in
    let hexp = rand(rand(concl hw)) in
    let inst = SPECL [`pc:num`; imwP; `conn:int64`; `io:int64`; `iol:num`;
      `inpf:num->byte list`; `outpf:num->byte list`; `ka:int64`; `kl:num`;
      `blkv:num->int64->num option`; `aeadv:num->int64->(num#byte list)option`;
      `cipv:num->int64->C option`; `live:H->(int64#num)list`; `h:H`;
      `g:tls_ghost`; ims_ro'; ims_S'; `s:armstate`; `s':armstate`; hexp;
      ims_sec_tm; `ip:int64`; `iodata:int64`] S2N_IMS_KEEP_CCS in
    let ants = conjuncts (lhand(concl inst)) in
    let prove_conj t =
      (if is_eq t && lhand t = rand t then REFL (lhand t) else ims_find t g) in
    MP inst (end_itlist CONJ (map prove_conj ants)));
  (* the heap, the rest and the invariant for the new ghost state *)
  ims_derive(fun g ->
    let pw = ims_find ccs_ne g in
    let th = MP (SPECL [ccs_bl; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `h:H`; `s':armstate`] S2N_HSEE_CARVES_REPR) pw
      in
    CONJUNCT1 (EQ_MP th (ims_find (vsubst [`s':armstate`,`s:armstate`]
      ccs_repr) g)));
  ims_derive(fun g ->
    let rest = ims_find `s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv
      (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg conn recvf sendf
      rctx sctx (live:H->(int64#num)list) (h:H) g (s':armstate)` g in
    let iff = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `pkv:num->int64->num option`; `ka:int64`; `kl:num`; `mds:num->int64`;
      `mdr:num->int64->num->byte list->bool`; `kv:num->int64->kex_obj option`;
      imwP; `cfg:tls_cfg`; `conn:int64`; `recvf:int64`; `sendf:int64`;
      `rctx:int64`; `sctx:int64`; `live:H->(int64#num)list`; `h:H`;
      `g:tls_ghost`; ims_ro'; ims_S'; `s':armstate`] S2N_IMS_REST_WITH in
    EQ_MP (SYM iff) rest);
  SUBGOAL_THEN (subst [ims_gS,`gS:tls_ghost`] `tls_g_fl gS = [] ==> tls_g_S gS
    = tls_g_wire (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) gS`)
    ASSUME_TAC THENL
   [REWRITE_TAC[S2N_IMS_WITH_FIELDS; ASSUME `tls_g_fl g = [EvCcs F]`;
     NOT_CONS_NIL]; ALL_TAC];
  ims_derive(fun g ->
    let iff = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `pkv:num->int64->num option`; `ka:int64`; `kl:num`; `mds:num->int64`;
      `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
      `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C option`;
      `kv:num->int64->kex_obj option`; imwP; `cfg:tls_cfg`; `conn:int64`;
      `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`; `io:int64`;
      `iol:num`; `inpf:num->byte list`; `outpf:num->byte list`;
      `live:H->(int64#num)list`; `h:H`; ims_gS; `s':armstate`]
      S2N_IMS_INV_SPLIT in
    let parts = conjuncts(rand(concl iff)) in
    EQ_MP (SYM iff) (end_itlist CONJ (map (fun t -> ims_find t g) parts)));
  (* the postcondition and the frame *)
  CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISJ1_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MAP_EVERY EXISTS_TAC [`h:H`; ims_gS] THEN REPEAT CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC]]];
    ims_derive(fun g ->
      let fr = ims_find ims_frc g in
      let ex = ims_find ims_frame_ex_tm g in
      let fr1 = REWRITE_RULE[GSYM S2N_IMS_MAYCHANGE_MAP_APPEND] fr in
      let th = MATCH_MP S2N_IMS_FRAME_LIFT (CONJ fr1 ex) in
      REWRITE_RULE[S2N_IMS_MAYCHANGE_MAP_APPEND; MAP] th) THEN
    FIRST_ASSUM ACCEPT_TAC]];;

(* ---- the outcome: the callee fails ---- *)
let ims_fail_tac = EVERY [
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && (try lhand(concl th) = `read X0 (s':armstate) =
      word 4294967295` with _ -> false) then
      CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:num` ASSUME_TAC) th
    else NO_TAC);
  ims_derive(fun g ->
    let a = ims_aft_find (fun c -> try lhand c = `(outpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s':armstate))` && has_const_named
      "SUB_LIST" c && has_const_named "COND" c with _ -> false) g in
    let th = ims_post_rewrite g a in
    REWRITE_RULE[GSYM (ims_find `read (memory :> bytes (io:int64,iol:num))
      (s:armstate) = st` g)] th);
  ims_derive(fun g ->
    SPECL [imwP; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`; `g:tls_ghost`;
      `m:num`] S2N_IMS_CCS_FAILED
    |> fun th -> MP th (end_itlist CONJ (map (fun t -> ims_find t g)
      (conjuncts(lhand(concl th))))));
  ims_derive(fun g -> REWRITE_RULE[GSYM (ims_find `read (memory :> bytes
    (io:int64,iol:num)) (s:armstate) = st` g)] (ims_find `(inpf:num->byte list)
    (read (memory :> bytes (io:int64,iol:num)) (s':armstate)) = inpf st` g));
  ims_derive(fun g -> TRANS (ims_find `(inpf:num->byte list) (read (memory :>
    bytes (io:int64,iol:num)) (s':armstate)) = inpf (read (memory :> bytes
    (io,iol)) (s:armstate))` g) (ims_find `(inpf:num->byte list) (read (memory
    :> bytes (io:int64,iol:num)) (s:armstate)) = tls_g_inp g` g));
  ims_derive(fun g -> REWRITE_RULE[ims_find `(outpf:num->byte list) (read
    (memory :> bytes (io:int64,iol:num)) (s:armstate)) = tls_g_S g` g]
    (ims_find `(outpf:num->byte list) (read (memory :> bytes
    (io:int64,iol:num)) (s':armstate)) = APPEND (outpf (read (memory :> bytes
    (io,iol)) (s:armstate))) (SUB_LIST (0,m) (tls_plain (word 20) [word
    1:byte]))` g));
  CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC ims_gF THEN
          REWRITE_TAC[S2N_IMS_WITH_FIELDS] THEN REPEAT CONJ_TAC THEN
            FIRST_ASSUM ACCEPT_TAC]]];
    ims_derive(fun g ->
      let fr = ims_find ims_frc g in
      let ex = ims_find ims_frame_ex_tm g in
      let fr1 = REWRITE_RULE[GSYM S2N_IMS_MAYCHANGE_MAP_APPEND] fr in
      let th = MATCH_MP S2N_IMS_FRAME_LIFT (CONJ fr1 ex) in
      REWRITE_RULE[S2N_IMS_MAYCHANGE_MAP_APPEND; MAP] th) THEN
    FIRST_ASSUM ACCEPT_TAC]];;

(* ---- the whole AFTER part ---- *)
let ims_ccs_after_tac =
  X_GEN_TAC `s:armstate` THEN X_GEN_TAC `s':armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  S2N_IMW_FACTS_TAC THEN
  S2N_IMS_CCS_PRE1_TAC THEN S2N_IMS_CCS_PRE2_TAC THEN
  S2N_IMS_CCS_PRE3_TAC THEN S2N_IMS_CCS_PRE4_TAC THEN
  ims_resolve_tac THEN ims_case_tac THEN ims_ghost_tac THEN
  ims_shared_tac THEN ims_ea_tac THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && has_const_named "X0" (concl th) then
      DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC th
    else NO_TAC) THENL
   [ims_succ_tac; ims_fail_tac];;


let ims_ccs_ant_tac =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC
    THEN
  S2N_IMW_FACTS_TAC THEN
  S2N_IMS_CCS_PRE1_TAC THEN S2N_IMS_CCS_PRE2_TAC THEN
  S2N_IMS_CCS_PRE3_TAC THEN S2N_IMS_CCS_PRE4_TAC THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN ims_report ims_ccs_a_tac;
    REPEAT CONJ_TAC THEN ims_report ims_ccs_p_tac];;

let S2N_IMS_CCS = prove(S2N_IMS_CCS_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN
  MAP_EVERY (fun (gv,rd) -> GHOST_INTRO_TAC gv rd) (ims_extra_steps @
    ims_steps_ccs) THEN
  HSL_LIFT_TAC s2n_ims_ccs_thm THEN
  CONJ_TAC THENL [ims_ccs_ant_tac; ims_ccs_after_tac]);;
