(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE MESSAGE SEND OF THE WRITE ITERATION OF s2n_negotiate_impl, CASE K4:   *)
(* The first message of the server (a ServerHello or a HelloRetryRequest) is *)
(* written into an output buffer that the call allocates. The statement      *)
(* S2N_IMS_K4 of s2n_imw_ms_spec.ml (the lift S2N_IMW_MESSAGE_SEND of        *)
(* s2n_negotiate_impl_write_spec.ml for this case) is proved by the lift of  *)
(* the theorem of s2n_handshake_message_send with the allocation             *)
(* (s2n_iow_message_send_alloc_hwm_spec.ml): the antecedent of the callee    *)
(* from the invariant of the drivers (S2N_IMS_K4_PRE1_TAC to PRE4_TAC and    *)
(* the dispatcher of the conjuncts), then the postcondition after the call   *)
(* for each outcome (the fields of the connection that the call keeps, the   *)
(* keep lemmas of s2n_imw_ms_keep.ml, the blindness lemma for the rest of    *)
(* the invariant, the abstract state of the server after the records         *)
(* written).                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_keep.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_blind_k4_proof.ml";;

let k4_bl = `[conn:int64,4280; ip:int64,952; iodata:int64,val(ihsz:int32);
              cfgp:int64,552]`;;

let k4_explicit =
  filter (fun (n,_) -> not (mem n ["regions"; "heap_repr"; "live"]))
    ccs_explicit @
  ["regions",
    list_mk_comb(`s2n_hsee_carves`,[k4_bl;`regions:(int64#num)list`]);
   "heap_repr", list_mk_icomb "s2n_hsee_carves_repr"
     [`heap_repr:H->armstate->bool`;`live:H->(int64#num)list`;k4_bl];
   "live", list_mk_icomb "s2n_hsee_carves_live"
     [`live:H->(int64#num)list`;k4_bl];
   "cpar", `ip:int64`; "ct", `word 22:byte`;
   "ob", `FST ((alloc:H->num->int64#H) h (s2n_iow_bufsize_gcc13_O2 mfl ovr
     htype))`;
   "h1", `SND ((alloc:H->num->int64#H) h (s2n_iow_bufsize_gcc13_O2 mfl ovr
     htype))`];;

let ims_vs_k4, ims_steps_k4, inst_k4 =
  ims_plan (inst [`:L`,`:K`]
    S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT)
    k4_explicit ["cfg","cfgp"];;

let s2n_ims_k4_thm0 =
  SPECL inst_k4 (INST_TYPE [`:L`,`:K`]
    S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let s2n_ims_k4_thm =
  CONV_RULE(DEPTH_CONV BETA_CONV) (ims_norm_thm s2n_ims_k4_thm0);;

let ims_steps_k4 = map (fun (gv,rd) -> gv, ims_norm_tm rd) ims_steps_k4;;

let IMS_ATOM_TAC (bl:term) : tactic = fun (asl,w) ->
  match ims_dest_nov w with
    Some(a,b) ->
      (try ACCEPT_TAC (ims_nov_prove asl 3 a b) (asl,w)
       with Failure _ ->
         (* the static objects named by variables: rewrite with their
            addresses *)
         let eqs = filter (fun th -> let c = concl th in
           is_eq c && (let l = lhand c in l = `cs:int64` || l = `ra:int64` || l
             = `c:int64`))
           (map snd asl) in
         (REWRITE_TAC eqs THEN NONOVERLAPPING_TAC) (asl,w))
  | None ->
      (try
        let h,args = strip_comb w in
        if fst(dest_const h) = "ALL" && length args = 2 then
          let p = el 0 args in
          let hp,pargs = strip_comb p in
          if fst(dest_const hp) = "nonoverlapping" && length pargs = 1 then
            ACCEPT_TAC (ims_all_carved asl bl 3 (el 0 pargs)) (asl,w)
          else failwith "IMS_ATOM_TAC: shape"
        else failwith "IMS_ATOM_TAC: shape"
      with Failure m -> failwith ("IMS_ATOM_TAC: " ^ m));;

(* ---- the antecedent of the callee, from the invariant ------------------ *)
(* the heap ghost steps: the whole memory, the size of the blob of
   handshake.io *)
let ims_extra_steps =
  [`mem0:int64->byte`, `read memory`;
   `ihsz:int32`, `read (memory :> bytes32 (word_add conn (word 1880)))`];;

let ccs_bl = k4_bl;;

let ccs_ne = subst [ccs_bl, `bl:(int64#num)list`]
  `PAIRWISE (\x y. ~(x = y)) (MAP FST (bl:(int64#num)list))`;;

let ims_t_tac (f:goal -> tactic) : tactic = fun g -> f g g;;

let ims_der (f:goal -> thm) : tactic = ims_derive f;;

let ims_dera (f:goal -> thm) : tactic = ims_split_tac f;;

let ims_prove_here (tm:term) (f:goal -> tactic) : tactic = fun g ->
  (SUBGOAL_THEN tm ASSUME_TAC THENL [f g; ALL_TAC]) g;;

let S2N_IMS_K4_PRE1_TAC =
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
  ims_der(fun g -> ims_mp `~(ip:int64 = word 0) ==> MEM (ip,952) (live (h:H))`
    `~(ip:int64 = word 0)` g) THEN
  ims_dera(fun g ->
    let c = ims_find `read (memory :> bytes64 (word_add (conn:int64) (word
      1752))) (s:armstate) = word 0` g in
    let imp = snd(find (fun (_,th) -> let t = concl th in is_imp t && lhand t =
      concl c && (try ignore(find_term (fun u -> u = `tls_g_S g`) t); true with
      Failure _ -> false)) (fst g)) in
    MP imp c) THEN
  ims_dera(fun g ->
    let (asl,_) = g in
    let nf = ims_find `~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)` g in
    let disj = snd(find (fun (_,th) -> let c = concl th in is_disj c && can
      (find_term (fun t -> t = `17413`)) c) asl) in
    REWRITE_RULE[nf] disj) THEN
  ims_dera(fun g -> MP (SPEC `read (memory :> bytes8 (word_add (conn:int64)
    (word 1788))) (s:armstate)` S2N_IMS_BIT0_W3) (ims_find `read (memory :>
    bytes8 (word_add (conn:int64) (word 1788))) (s:armstate) = word 3` g)) THEN
  S2N_IMS_OWNED_TAC(fun g -> [ims_find `~(ip:int64 = word 0)` g; ims_find `read
    (memory :> bytes64 (word_add (conn:int64) (word 1752))) (s:armstate) = word
    0` g; ims_find `~(iodata:int64 = word 0)` g; ims_find `bit 0 (read (memory
    :> bytes8 (word_add (conn:int64) (word 1788))) (s:armstate))` g]);;

let S2N_IMS_K4_PRE2_TAC =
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
    let th = ims_find `17413 <= val(ihsz:int32)` g in
    MP (SPEC `val(ihsz:int32)` (GENL [`b:num`] (ARITH_RULE `17413 <= b ==> 0 <
      b`))) th) THEN
  ims_der(fun g -> ims_ex_region `(conn:int64,4280)` g) THEN
  ims_der(fun g -> ims_ex_region `(ip:int64,952)` g) THEN
  ims_der(fun g -> ims_ex_region `(iodata:int64,val(ihsz:int32))` g) THEN
  ims_der(fun g -> ims_ex_region `(cfgp:int64,552)` g) THEN
  ims_der(fun g -> ims_nowrap `(conn:int64,4280)` g) THEN
  ims_der(fun g -> ims_nowrap `(ip:int64,952)` g) THEN
  ims_der(fun g -> ims_nowrap `(iodata:int64,val(ihsz:int32))` g) THEN
  ims_der(fun g -> ims_nowrap `(cfgp:int64,552)` g) THEN
  (* the configuration is apart from the handshake blob *)
  ims_der(fun g ->
    let th = ims_find `val(ihsz:int32) = 0 \/ nonoverlapping (iodata:int64,val
      ihsz) (cfgp:int64,552)` g in
    let pos = ims_find `0 < val(ihsz:int32)` g in
    let ne = MP (SPEC `val(ihsz:int32)` (GENL [`x:num`] (ARITH_RULE `0 < x ==>
      ~(x = 0)`))) pos in
    REWRITE_RULE[ne] th) THEN
  (* the connection is a server, nothing was sent but the first record *)
  ims_der(fun g ->
    TRANS (SYM (ims_find `read (memory :> bytes32 (word_add conn (word 92))) s
      = (mode:int32)` g))
          (ims_find `read (memory :> bytes32 (word_add conn (word 92))) s =
            word 0` g)) THEN
  ims_der(fun g ->
    let th = ims_find `(spp:int64) = (if tls_sent_sh (tls_ev_msgs (tls_g_tr g))
      then read (memory :> bytes64 (word_add conn (word 176))) s else ip)` g in
    REWRITE_RULE[ims_find `~tls_sent_sh (tls_ev_msgs (tls_g_tr g))` g;
      COND_CLAUSES] th) THEN
  ims_der(fun g ->
    let ra_eq = ims_find `(ra:int64) = word (pc + 1029728)` g in
    let gh = REWRITE_RULE[ra_eq] (ims_find `read (memory :> bytes64 (ra:int64))
      s = (c:int64)` g) in
    TRANS (SYM gh) (ims_find `read (memory :> bytes64 (word (pc + 1029728))) s
      = word (pc + 1017784)` g));;

let ccs_repr = subst [ccs_bl, `bl:(int64#num)list`] `s2n_hsee_carves_repr
  (heap_repr:H->armstate->bool) (live:H->(int64#num)list) bl (h:H)
  (s:armstate)`;;

let ccs_carved_live = subst [ccs_bl, `bl:(int64#num)list`] `ALL (\blk. read
  (memory :> bytes blk) (s:armstate) = read (bytes blk) (mem0:int64->byte))
  (s2n_hsee_carves_live (live:H->(int64#num)list) bl (h:H))`;;

let S2N_IMS_K4_PRE3_TAC =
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
  ims_prove_here `contained (c:int64,104) (word(pc + 1016080):int64,205832)`
   (fun g -> SUBST1_TAC(ims_find `(c:int64) = word(pc + 1017784)` g) THEN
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
            ACCEPT_TAC(ims_find `val(iodata:int64) + val(ihsz:int32) <= 2 EXP
              64` g);
            ACCEPT_TAC(ims_find `val(cfgp:int64) + 552 <= 2 EXP 64` g);
            ACCEPT_TAC(ims_find `val(ip:int64) + 952 <= 2 EXP 64` g);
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
  (* the hio holds the message in flight *)
  ims_dera(fun g ->
    let st = ims_find `s2n_srv_io_state (conn:int64) (tls_g_fl g) (tls_g_hb g)
      (s:armstate)` g in
    let th = CONJUNCT2 (REWRITE_RULE[s2n_srv_io_state] st) in
    MP (SPEC `m:byte list` th) (ims_find `tls_g_fl g = [EvMsg F m]` g)) THEN
  S2N_IMS_PROJ_TAC "s2n_srv_io_sending" [s2n_srv_io_sending];;

let S2N_IMS_K4_PRE4_TAC =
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

let S2N_IMS_NE_2220 = prove (`~(word 22:byte = word 20)`, CONV_TAC
  WORD_REDUCE_CONV);;

let S2N_IMS_NE_01 = prove (`~(word 0:int32 = word 1)`, CONV_TAC
  WORD_REDUCE_CONV);;

let S2N_IMS_NE_2223 = prove (`~(word 22:byte = word 23)`, CONV_TAC
  WORD_REDUCE_CONV);;

let ims_k4_ctx2_tac =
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
        BIT_WORD_0]));
    ims_guard (ims_is `(if word 22:byte = word 20 then (ip:int64) else if
      (mode:int32) = word 1 then (cp:int64) else (spp:int64)) = (ip:int64)`)
      (ims_t_tac(fun g ->
        REWRITE_TAC[ims_find `(mode:int32) = word 0` g; ims_find `(spp:int64) =
          ip` g;
                    S2N_IMS_NE_2220; S2N_IMS_NE_01; COND_CLAUSES]));
    ims_guard (ims_is `(c:int64) = word (pc + 1017784)`)
      (ims_t_tac(fun g -> ACCEPT_TAC(ims_find `(c:int64) = word (pc + 1017784)`
        g)));
    ims_guard (ims_is `(c:int64) = word (pc + 1017784) ==> ~bit 2 (flg:int32)`)
      (ims_t_tac(fun g -> DISCH_TAC THEN REWRITE_TAC[ims_find `(flg:int32) =
        word 0` g; BIT_WORD_0]));
    ims_guard (fun w -> is_imp w && (try lhand w = `word 22:byte = word 20`
      with Failure _ -> false))
      (REWRITE_TAC[S2N_IMS_NE_2220]);
    ims_guard (fun w -> try is_forall w && has_const_named
      "s2n_record_writev_record_gcc13_O2" w with Failure _ -> false)
      (ims_t_tac(fun g -> REWRITE_TAC[ims_find `(c:int64) = word (pc +
        1017784)` g]))];;

let ims_k4_neg_ante =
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

let rec ims_k4_a_tac : tactic = fun g ->
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    ims_guard (ims_is `48 <= cbw`) (UNDISCH_TAC `256 <= cbw` THEN ARITH_TAC);
    ims_guard (ims_is `(sk + cbw) + 4368 <= val(stackpointer:int64)`)
      (UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN UNDISCH_TAC `4368 +
        cbw <= n` THEN ARITH_TAC);
    ims_guard (ims_is `~(word 22:byte = word 20)`) (ACCEPT_TAC
      S2N_IMS_NE_2220);
    ims_guard (ims_is `~(word 22:byte = word 23)`) (ACCEPT_TAC
      S2N_IMS_NE_2223);
    ims_guard (ims_head "s2n_record_write_writev_contract3_gcc13_O2")
      (MATCH_MP_TAC S2N_IMS_RWD3_DISCH THEN
        REWRITE_TAC[s2n_record_write_writev_ctx2_gcc13_O2] THEN
        ims_k4_ctx2_tac);
    ims_guard (ims_head "s2n_iow_writev_contract3_aead_gcc13_O2")
      (MATCH_MP_TAC S2N_IMS_IOWA_DISCH THEN
        REWRITE_TAC[s2n_record_write_writev_ctx2_gcc13_O2] THEN
        ims_k4_ctx2_tac);
    ims_guard (ims_is `~(~((cfgp:int64) = word 0) /\ bit 1 (fflags:byte))`)
      (ims_t_tac(fun g -> REWRITE_TAC[ims_find `~bit 1 (fflags:byte)` g]));
    ims_guard (fun w -> is_imp w && (try lhand w = `~((c:int64) = word (pc +
      1017784))` with Failure _ -> false))
      (ims_t_tac(fun g -> REWRITE_TAC[ims_find `(c:int64) = word (pc +
        1017784)` g]));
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
    ims_guard (ims_is `val(iodata:int64) + val(iwc:int32) <= 2 EXP 64`)
      (ims_t_tac(fun g ->
        MP_TAC(ims_find `val(iodata:int64) + val(ihsz:int32) < 2 EXP 64` g)
          THEN
        MP_TAC(ims_find `val(iwc:int32) <= val(read (memory :> bytes32
          (word_add conn (word 1904))) s)` g) THEN
        MP_TAC(ims_find `val(read (memory :> bytes32 (word_add conn (word
          1904))) s) <= val(ihsz:int32)` g) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC));
    (fun g -> if is_imp(snd g) then (DISCH_TAC THEN REPEAT CONJ_TAC THEN
      ims_report ims_k4_a_tac) g else failwith "no")] g;;

(* ---- the facts about the state that the callee reads -------------------- *)
let ims_k4_p_tac : tactic =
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

(* ====== the terms of the footprints of the callee (ccs case) ====== *)

let ims_wa = `[word_sub (stackpointer:int64) (word ((sk + cbw) + 4368)),(sk +
  cbw) + 4368; tlsb:int64,36; word_add stackpointer (word 120),4]`;;

let ims_wb = `[io:int64,(iol:num); eloc:int64,4; s2n_record_writev_own_gcc13_O2
  (mode:int32) (ip:int64) 936 944,8; ka:int64,(kl:num)]`;;

let ims_pcs = `[conn:int64,4; word_add conn (word 576),16; word_add conn (word
  1752),40; word_add conn (word 1858),1; word_add conn (word 1896),4; word_add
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
  [`io:int64,(iol:num)`; `eloc:int64,4`], `:int64#num`);;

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

let k4_mx = `s2n_record_writev_payload_gcc13_O2 (mfl:int16) (ovr:int32)
  (htype:int32)`;;

let k4_chs = list_mk_icomb "s2n_handshake_chunks_gcc13_O2" [k4_mx; `xl:byte
  list`; `LENGTH (xl:byte list)`; `0`];;

let k4_W = mk_comb(`s2n_ims_cat`, mk_comb(mk_comb(`MAP:(byte list->byte
  list)->(byte list)list->(byte list)list`, `tls_plain (word 22)`), k4_chs));;

let ims_ro' = list_mk_icomb "APPEND" [`tls_g_ro g`; list_mk_icomb
  "s2n_ims_recs" [`word 22:byte`; `F`; k4_chs]];;

let ims_S' = list_mk_icomb "APPEND" [`tls_g_S g`; k4_W];;

let ims_gS = list_mk_icomb "s2n_ims_with" [`g:tls_ghost`; ims_ro'; ims_S'];;

let ims_hwm_tm = `read (memory :> bytes32 (word_add (conn:int64) (word 1784)))
  (s':armstate)`;;

let ims_ini_fam_tm = `!off. off = 0 \/ off = 8 \/ off = 16 \/ off = 24 \/ off =
  32
          ==> read (memory :> bytes64 (word_add (ip:int64) (word off)))
            (s':armstate) =
              read (memory :> bytes64 (word_add ip (word off))) (s:armstate)`;;

let ims_blind_inst = s2n_imw_spec S2N_IMS_BLIND_K4 ["P",imwP; "h'",`h1:H`;
  "bl",ccs_bl; "ob",`ob:int64`; "nb",`nb:num`];;

(* the antecedent of the blindness lemma: each conjunct is a fact of the
   context, the equation of the parameters, the monotonicity of the live
   blocks for the same heap, the data pointer of out (through its ghost), the
   connection among the carved blocks, or the carved blocks as live blocks *)
let k4_blind_ant_tac : tactic =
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
  EQT_ELIM((REWRITE_CONV[s2n_ims_cfree4] THENC NUM_REDUCE_CONV)
    (mk_comb(mk_comb(`s2n_ims_cfree4`, mk_small_numeral off), mk_small_numeral
      k)));;

let ims_conn_unch off k (g:goal) : thm =
  let th = SPECL [`conn:int64`; ims_wa; ims_wb; ims_rc; mk_small_numeral off;
    mk_small_numeral k; `s:armstate`; `s':armstate`] S2N_IMS_CONN_UNCH4 in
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

let ims_rec_inst (th:thm) : thm =
  let rec find_rec tm = if is_comb tm then (let h,_ = strip_comb tm in if
    is_const h && fst(dest_const h) = "s2n_records_gcc13_O2" then Some tm else
    (match find_rec (rator tm) with Some x -> Some x | None -> find_rec (rand
    tm))) else None in
  let t = match find_rec (concl th) with Some t -> t | None -> failwith
    "ims_rec_inst: none" in
  let lem = SPEC_ALL S2N_IMS_MSG_REC in
  let lhs = lhand(snd(dest_imp(concl lem))) in
  let (_,tmins,tyins) = term_match [] lhs t in
  INST tmins (INST_TYPE tyins lem);;

let ims_post_rewrite g th =
  let cf = EQF_INTRO (ims_find (mk_neg ims_cond_tm) g) in
  let a1 = REWRITE_RULE[cf; COND_CLAUSES; APPEND] th in
  let lem = ims_rec_inst a1 in
  let spvne = ims_find (lhand(concl lem)) g in
  REWRITE_RULE[MP lem spvne; APPEND; APPEND_NIL] a1;;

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

(* the case facts, the protocol version and the ghost facts of ob_a *)
let k4_case_tac =
  SUBGOAL_THEN `~(bit 2 (cfl:int32) \/ ~(cfgp:int64 = word 0) /\ bit 1
    (fflags:byte))` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ims_derive(fun g -> MP (SPECL [`iwc:int32`; `irc:int32`] S2N_IMS_VAL_SUB32)
    (ims_find `val(irc:int32) <= val(iwc:int32)` g)) THEN
  ims_dera(fun g ->
    let vs = ims_find `val(word_sub (iwc:int32) irc) = val iwc - val irc` g in
    let wm = ims_find `val(iwc:int32) = LENGTH (m:byte list)` g in
    let le = ims_find `val(irc:int32) <= val(iwc:int32)` g in
    let b12 = ims_find `read (memory :> bytelist (iodata:int64,LENGTH (m:byte
      list))) s = m` g in
    let rx = ims_find `read (memory :> bytelist (word_add (iodata:int64) (word
      (val (irc:int32))),val (word_sub (iwc:int32) irc))) s = (xl:byte list)` g
      in
    let rx' = REWRITE_RULE[vs; wm] rx in
    let le' = REWRITE_RULE[wm] le in
    let th = SPECL [`iodata:int64`; `m:byte list`; `xl:byte list`;
      `val(irc:int32)`; `s:armstate`] S2N_IMS_MSG_SPLIT in
    MP th (CONJ le' (CONJ b12 rx'))) THEN
  SUBGOAL_THEN `val(irc:int32) < val(iwc:int32)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `~((iwc:int32) = irc)`) THEN REWRITE_TAC[GSYM VAL_EQ] THEN
    MP_TAC(ASSUME `val(irc:int32) <= val(iwc:int32)`) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((xl:byte list) = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ASSUME `LENGTH ([]:byte list) = LENGTH (m:byte list) -
      val(irc:int32)`) THEN
    MP_TAC(ASSUME `val(iwc:int32) = LENGTH (m:byte list)`) THEN
    MP_TAC(ASSUME `val(irc:int32) < val(iwc:int32)`) THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= s2n_record_writev_payload_gcc13_O2 (mfl:int16) (ovr:int32)
    (htype:int32) /\
                s2n_record_writev_payload_gcc13_O2 mfl ovr htype <= 2 EXP 14`
                  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_IMS_MX0; ASSUME `(ovr:int32) = word 0`] THEN
    MP_TAC(ASSUME `~(val(mfl:int16) = 0)`) THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC;
    ALL_TAC] THEN
  ims_dera(fun g ->
    let pl = ims_find `1 <= s2n_record_writev_payload_gcc13_O2 (mfl:int16)
      (ovr:int32) (htype:int32) /\ s2n_record_writev_payload_gcc13_O2 mfl ovr
      htype <= 2 EXP 14` g in
    MP (SPECL [`s2n_record_writev_payload_gcc13_O2 (mfl:int16) (ovr:int32)
      (htype:int32)`; `xl:byte list`] S2N_IMS_CHUNKS_STD) pl);;

let k4_spv_tac =
  ims_derive(fun g ->
    let fr = ims_find `s2n_int_fresh (conn:int64) (tls_ev_msgs (APPEND
      (tls_g_tr (g:tls_ghost)) (tls_g_fl g))) (s:armstate)` g in
    let cs = CONJUNCTS (ims_norm (REWRITE_RULE[s2n_int_fresh; LET_DEF;
      LET_END_DEF] fr)) in
    let th = find (fun th -> try lhand(concl th) = `read (memory :> bytes8
      (word_add (conn:int64) (word 162))) (s:armstate)` with Failure _ ->
      false) cs in
    let spv_eq = ims_find `read (memory :> bytes8 (word_add (conn:int64) (word
      162))) (s:armstate) = (spv:byte)` g in
    TRANS (SYM spv_eq) th);;

let k4_spvne_tac =
  ims_derive(fun g ->
    let th = ims_find `(spv:byte) = word 34` g in
    let ne = EQT_ELIM (WORD_REDUCE_CONV `~(word 34:byte = word 0)`) in
    REWRITE_RULE[GSYM th] ne);;

let k4_ghost_tac =
  ims_dera(fun g ->
    let inv = snd(find (fun (_,th) -> ims_has "s2n_drv_inv" th && rand(concl
      th) = `s:armstate`) (fst g)) in
    REWRITE_RULE[S2N_IMS_INV_SPLIT] inv) THEN
  ims_derive(fun g ->
    let a = ims_find `s2n_srv_out (conn:int64) (tls_g_out (s2n_prims_of H SEAL
      OPEN pub pt dh ptv SIGN dps) g) (s:armstate)` g in
    let (asl,_) = g in
    let o1 = ims_find `read (memory :> bytes32 (word_add (conn:int64) (word
      1776))) (s:armstate) = word 0` g and o2 = ims_find `read (memory :>
      bytes32 (word_add (conn:int64) (word 1780))) (s:armstate) = word 0` g in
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
    let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
    let th1 = CONJUNCT1 (REWRITE_RULE[rc_eq] th) in
    MP (SPEC `m:byte list` th1) fl) THEN
  ims_derive(fun g ->
    let inv = ims_find `tls_inv_abs (s2n_prims_of H SEAL OPEN pub pt dh ptv
      SIGN dps) cfg g` g in
    let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
    let nsh = ims_find `~tls_sent_sh (tls_ev_msgs (tls_g_tr g))` g in
    MP (SPECL [`s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`;
      `cfg:tls_cfg`; `g:tls_ghost`; `m:byte list`] S2N_IMS_FIRST_SH) (CONJ inv
      (CONJ fl nsh)));;

let k4_shared_tac =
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
  (* the pieces of the connection *)
  MAP_EVERY (fun (off,k) ->
    SUBGOAL_THEN (subst [mk_small_numeral off,`OFF:num`; mk_small_numeral
      k,`K:num`] `contained (word_add (conn:int64) (word OFF),K) (conn,4280)`)
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC])
   [(576,16);(1752,40);(1858,1);(1896,4);(1908,1);(2104,8)] THEN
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

let k4_ea_tac =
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
let k4_posts_a = [
  (* the posts in the form of the keep lemma *)
  ims_derive(fun g ->
    let a = ims_aft_find (fun c -> try lhand c = `(outpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s':armstate))` && has_const_named
      "APPEND" c with _ -> false) g in
    ims_post_rewrite g a);
  ims_derive(fun g ->
    let a = ims_aft_find (fun c -> try lhand c = `read (memory :> bytes64
      (word_add (conn:int64) (word 2104))) (s':armstate)` && has_const_named
      "s2n_records_gcc13_O2" c with _ -> false) g in
    REWRITE_RULE[LENGTH; ADD_CLAUSES] (ims_post_rewrite g a))
];;

let k4_common_steps = [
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
   [(1872,8);(168,8);(176,8);(1608,8);(1912,8);
    (1880,4);(1884,4);(1900,4);(1904,4);
    (1888,1);(2064,2);(2028,4);(2032,4);(2060,4)];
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
    [ims_find `~(ip:int64 = word 0)` g;
     ims_find `read (memory :> bytes64 (word_add (conn:int64) (word 1752)))
       (s:armstate) = word 0` g;
     ims_find `~(iodata:int64 = word 0)` g;
     ims_find `bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word
       1788))) (s:armstate))` g;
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
  SUBGOAL_THEN `read (memory :> bytelist(iodata:int64,LENGTH (m:byte list)))
    (s':armstate) = read (memory :> bytelist(iodata,LENGTH m)) (s:armstate)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMS_BYTELIST_KEEP THEN
    MP_TAC(SPECL [`iodata:int64`; `val(ihsz:int32)`; ims_wfull_app; ims_rc;
      `iodata:int64`; `LENGTH (m:byte list)`; `s:armstate`; `s':armstate`]
      S2N_IMS_BLK_UNCH0) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`iodata:int64`; `0`; `LENGTH (m:byte list)`;
         `val(ihsz:int32)`] S2N_HSL_CONTAINED_OFF) THEN
        REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
        MP_TAC(ISPEC `ihsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        MP_TAC(ASSUME `val(iwc:int32) = LENGTH (m:byte list)`) THEN
        MP_TAC(ASSUME `val(iwc:int32) <= val(read (memory :> bytes32 (word_add
          conn (word 1904))) (s:armstate))`) THEN
        MP_TAC(ASSUME `val(read (memory :> bytes32 (word_add conn (word 1904)))
          (s:armstate)) <= val(ihsz:int32)`) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        IMS_ATOM_TAC ccs_bl;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];
  (* the contexts of the keys *)
  ims_derive(fun g ->
    let imp = ims_aft_find (fun c -> is_imp c && (try rand c =
      `(aeadv:num->int64->(num#byte list)option) (m':num) (actx:int64) = aeadv
      mst actx` with _ -> false)) g in
    let cn = ims_find `(c:int64) = word (pc + 1017784)` g in
    MP imp cn);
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
   [k4_blind_ant_tac;
    DISCH_THEN(LABEL_TAC "rest")]
];;

let k4_heap_steps = [
  (* the facts of the new block of out and of the allocator *)
  ims_derive(fun g ->
    let eo = ims_find `FST ((alloc:H->num->int64#H) h nb) = (ob:int64)` g in
    let eh = ims_find `SND ((alloc:H->num->int64#H) h nb) = (h1:H)` g in
    PURE_REWRITE_RULE[eo; eh] (SYM (ISPEC `(alloc:H->num->int64#H) h nb`
      PAIR)));
  ims_dera(fun g ->
    let am = ims_find `allocator_model (regions:(int64#num)list) align
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
      (alloc:H->num->int64#H) (free:H->int64->H)` g in
    let third = el 2 (CONJUNCTS (REWRITE_RULE[allocator_model] am)) in
    let hr = ims_find `(heap_repr:H->armstate->bool) (h:H) (s:armstate)` g in
    let al = ims_find `(alloc:H->num->int64#H) h nb = (ob,h1)` g in
    let nz = ims_find `~(ob:int64 = word 0)` g in
    MP (SPECL [`h:H`; `s:armstate`; `nb:num`; `ob:int64`; `h1:H`] third) (CONJ
      hr (CONJ al nz)));
  SUBGOAL_THEN `!b. MEM b ((live:H->(int64#num)list) h) ==> MEM b (live
    (h1:H))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `(live:H->(int64#num)list) (h1:H) = CONS
     (ob:int64,nb:num) (live h)`; MEM] THEN MESON_TAC[]; ALL_TAC];
  SUBGOAL_THEN `MEM (ob:int64,nb:num) ((live:H->(int64#num)list) (h1:H))`
    ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `(live:H->(int64#num)list) (h1:H) = CONS
     (ob:int64,nb:num) (live h)`; MEM]; ALL_TAC];
  SUBGOAL_THEN `ALL (nonoverlapping (ob:int64,nb:num))
    ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if ims_has "ALL" th && can (find_term (fun t -> try
     fst(dest_const t) = "GABS" with Failure _ -> false)) (concl th) && can
     (find_term (fun t -> t = `nb:num`)) (concl th) then MP_TAC th else NO_TAC)
     THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN CONV_TAC(DEPTH_CONV
      GEN_BETA_CONV) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2); ALL_TAC];
  ims_derive(fun g ->
    let mono = ims_find `!b. MEM b ((live:H->(int64#num)list) h) ==> MEM b
      (live (h1:H))` g in
    let mc = ims_find `MEM (conn:int64,s2n_connection_size)
      ((live:H->(int64#num)list) h)` g in
    MP (SPEC `(conn:int64,s2n_connection_size)` mono) mc);
  (* the heap of the new state *)
  ims_derive(fun g ->
    let pw = ims_find ccs_ne g in
    let th = MP (SPECL [ccs_bl; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `h1:H`; `s':armstate`] S2N_HSEE_CARVES_REPR)
      pw in
    CONJUNCT1 (EQ_MP th (ims_find (subst [`h1:H`,`h:H`] (vsubst
      [`s':armstate`,`s:armstate`] ccs_repr)) g)));
  (* the size of the new block *)
  ims_derive(fun g ->
    let nbeq = ims_find `s2n_iow_bufsize_gcc13_O2 mfl ovr htype = (nb:num)` g
      in
    REWRITE_RULE[nbeq] (SPECL [`mfl:int16`; `ovr:int32`; `htype:int32`]
      S2N_IOW_BUFSIZE_BOUND));
  ims_prove_here `MIN (val(read (memory :> bytes16 (word_add (conn:int64) (word
    2064))) (s:armstate))) 16384 + 22 <= nb`
   (fun g ->
     let nbeq = ims_find `s2n_iow_bufsize_gcc13_O2 mfl ovr htype = (nb:num)` g
       in
     let mfl_eq = ims_find `read (memory :> bytes16 (word_add (conn:int64)
       (word 2064))) (s:armstate) = (mfl:int16)` g in
     let ovr0 = ims_find `(ovr:int32) = word 0` g in
     let mflne = ims_find `~(val(mfl:int16) = 0)` g in
     MP_TAC(SPECL [`mfl:int16`; `ovr:int32`; `htype:int32`; `val(mfl:int16)`]
       S2N_IOW_BUFSIZE_ROOM) THEN
     ANTS_TAC THENL
      [CONJ_TAC THENL
        [MP_TAC mflne THEN REWRITE_TAC[VAL_EQ_0];
         REWRITE_TAC[ovr0]];
       ALL_TAC] THEN
     REWRITE_TAC[mfl_eq; nbeq; ovr0; S2N_IMS_MX0] THEN ARITH_TAC)
];;

let k4_posts_c = [
  (* the abstract state after the records *)
  ims_dera(fun g ->
    let inv = ims_find `tls_inv_abs (s2n_prims_of H SEAL OPEN pub pt dh ptv
      SIGN dps) cfg g` g in
    let hd = ims_find `tls_head_ok (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
      dps) cfg g` g in
    let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
    let out = ims_find `tls_g_out (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
      dps) g = []` g in
    let nprot = ims_find `~tls_msg_prot (m:byte list)` g in
    let split1 = ims_find `APPEND (SUB_LIST(0,val(irc:int32)) (m:byte list))
      (xl:byte list) = m` g in
    let cat1 = ims_find (mk_eq(mk_comb(`s2n_ims_cat`, k4_chs), `xl:byte list`))
      g in
    let xne = ims_find `~((xl:byte list) = [])` g in
    let cok = ims_find (mk_comb(`s2n_ims_chunks_ok`, k4_chs)) g in
    let tie = ims_find `tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg
      F (SUB_LIST(0,val(irc:int32)) (m:byte list))])) (tls_g_ro g)` g in
    MATCH_MP S2N_IMS_MSG_OK (end_itlist CONJ [inv; hd; out; fl; nprot; split1;
      cat1; xne; cok; tie]));
  (* the premises of the keep lemma *)
  ims_derive(fun g -> REWRITE_RULE[GSYM (ims_find `read (memory :> bytes
    (io:int64,iol:num)) (s:armstate) = st` g)] (ims_find `(inpf:num->byte list)
    (read (memory :> bytes (io:int64,iol:num)) (s':armstate)) = inpf st` g));
  ims_derive(fun g -> REWRITE_RULE[GSYM (ims_find `read (memory :> bytes
    (io:int64,iol:num)) (s:armstate) = st` g)] (ims_find (subst [k4_W,`W:byte
    list`] `(outpf:num->byte list) (read (memory :> bytes (io:int64,iol:num))
    (s':armstate)) = APPEND (outpf st) (W:byte list)`) g));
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
    (subst [k4_W,`W:byte list`] `read (memory :> bytes64 (word_add (conn:int64)
    (word 2104))) (s':armstate) = word_add wbo (word (LENGTH (W:byte list)))`)
    g));
  ims_derive(fun g ->
    MATCH_MP S2N_IMS_OUT_FULL (ims_find (subst [ims_gS,`gS:tls_ghost`] `tls_g_S
      gS = tls_g_wire (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) gS`)
      g));
  (* the keep part of the invariant, from the lemma *)
  ims_dera(fun g ->
    let hw = snd(find (fun (_,th) -> try lhand(concl th) = ims_hwm_tm with _ ->
      false) (fst g)) in
    let hexp = rand(rand(concl hw)) in
    let inst = SPECL [`pc:num`; imwP; `conn:int64`; `io:int64`; `iol:num`;
      `inpf:num->byte list`; `outpf:num->byte list`; `ka:int64`; `kl:num`;
      `blkv:num->int64->num option`; `aeadv:num->int64->(num#byte list)option`;
      `cipv:num->int64->C option`; `live:H->(int64#num)list`; `h:H`; `h1:H`;
      `g:tls_ghost`; ims_ro'; ims_S'; `s:armstate`; `s':armstate`; hexp;
      `ob:int64`; `nb:num`; ims_sec_tm; `ip:int64`; `iodata:int64`; `m:byte
      list`; k4_W; k4_chs] S2N_IMS_KEEP_K4 in
    let ants = conjuncts (lhand(concl inst)) in
    let prove_conj t =
      (if is_eq t && lhand t = rand t then REFL (lhand t) else ims_find t g) in
    MP inst (end_itlist CONJ (map prove_conj ants)));
  (* the rest and the invariant for the new ghost state *)
  ims_derive(fun g ->
    let rest = ims_find `s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv
      (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg conn recvf sendf
      rctx sctx (live:H->(int64#num)list) (h1:H) g (s':armstate)` g in
    let iff = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `pkv:num->int64->num option`; `ka:int64`; `kl:num`; `mds:num->int64`;
      `mdr:num->int64->num->byte list->bool`; `kv:num->int64->kex_obj option`;
      imwP; `cfg:tls_cfg`; `conn:int64`; `recvf:int64`; `sendf:int64`;
      `rctx:int64`; `sctx:int64`; `live:H->(int64#num)list`; `h1:H`;
      `g:tls_ghost`; ims_ro'; ims_S'; `s':armstate`] S2N_IMS_REST_WITH in
    EQ_MP (SYM iff) rest);
  SUBGOAL_THEN (subst [ims_gS,`gS:tls_ghost`] `tls_g_fl gS = [] ==> tls_g_S gS
    = tls_g_wire (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) gS`)
    ASSUME_TAC THENL
   [REWRITE_TAC[S2N_IMS_WITH_FIELDS; ASSUME `tls_g_fl g = [EvMsg F m]`;
     NOT_CONS_NIL]; ALL_TAC];
  ims_derive(fun g ->
    let iff = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `pkv:num->int64->num option`; `ka:int64`; `kl:num`; `mds:num->int64`;
      `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
      `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C option`;
      `kv:num->int64->kex_obj option`; imwP; `cfg:tls_cfg`; `conn:int64`;
      `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`; `io:int64`;
      `iol:num`; `inpf:num->byte list`; `outpf:num->byte list`;
      `live:H->(int64#num)list`; `h1:H`; ims_gS; `s':armstate`]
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
          MAP_EVERY EXISTS_TAC [`h1:H`; ims_gS] THEN REPEAT CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC]]];
    ims_derive(fun g ->
      let fr = ims_find ims_frc g in
      let ex = ims_find ims_frame_ex_tm g in
      let fr1 = REWRITE_RULE[GSYM S2N_IMS_MAYCHANGE_MAP_APPEND] fr in
      let th = MATCH_MP S2N_IMS_FRAME_LIFT (CONJ fr1 ex) in
      REWRITE_RULE[S2N_IMS_MAYCHANGE_MAP_APPEND; MAP] th) THEN
    FIRST_ASSUM ACCEPT_TAC]
];;

let k4_succ_steps = k4_posts_a @ k4_heap_steps @ k4_common_steps @ k4_posts_c;;

let k4_succ_tac = EVERY k4_succ_steps;;

(* ---- the outcome: the callee fails ---- *)
let k4_frame_tac =
  ims_derive(fun g ->
    let fr = ims_find ims_frc g in
    let ex = ims_find ims_frame_ex_tm g in
    let fr1 = REWRITE_RULE[GSYM S2N_IMS_MAYCHANGE_MAP_APPEND] fr in
    let th = MATCH_MP S2N_IMS_FRAME_LIFT (CONJ fr1 ex) in
    REWRITE_RULE[S2N_IMS_MAYCHANGE_MAP_APPEND; MAP] th) THEN
  FIRST_ASSUM ACCEPT_TAC;;

(* the post of the lift up to the failure disjunct *)
let k4_fin_tac (disj:tactic) =
  CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; disj]]];
    k4_frame_tac];;

(* the split of the failure *)
let k4_fail_split =
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && (try lhand(concl th) = `read X0 (s':armstate) =
      word 4294967295` with Failure _ -> false) then
      CONJUNCTS_THEN2 ASSUME_TAC
        (DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC))
          th
    else NO_TAC);;

(* F1: nothing was sent: the call is a failed step with the old ghost state *)
let k4_fA =
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && (try lhand(concl th) = `read (memory :> bytes
      (io:int64,iol:num)) (s':armstate) = st` with Failure _ -> false) then
      MAP_EVERY ASSUME_TAC (CONJUNCTS th)
    else NO_TAC) THEN
  ims_derive(fun g ->
    let a = ims_find `read (memory :> bytes (io:int64,iol:num)) (s':armstate) =
      st` g in
    let st_eq = ims_find `read (memory :> bytes (io:int64,iol:num))
      (s:armstate) = st` g in
    TRANS a (SYM st_eq)) THEN
  ims_derive(fun g ->
    let e = ims_find `read (memory :> bytes (io:int64,iol:num)) (s':armstate) =
      read (memory :> bytes (io,iol)) (s:armstate)` g in
    let inp = ims_find `(inpf:num->byte list) (read (memory :> bytes
      (io:int64,iol:num)) (s:armstate)) = tls_g_inp g` g in
    TRANS (AP_TERM `inpf:num->byte list` e) inp) THEN
  ims_derive(fun g ->
    let e = ims_find `read (memory :> bytes (io:int64,iol:num)) (s':armstate) =
      read (memory :> bytes (io,iol)) (s:armstate)` g in
    let out = ims_find `(outpf:num->byte list) (read (memory :> bytes
      (io:int64,iol:num)) (s:armstate)) = tls_g_S g` g in
    TRANS (AP_TERM `outpf:num->byte list` e) out) THEN
  k4_fin_tac
    (DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `g:tls_ghost` THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC TLS_STEP_FAILED_REFL THEN FIRST_ASSUM ACCEPT_TAC;
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* the facts of the ghost state, by name *)
let k4_prim = `s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`;;

let k4_xs = `SUB_LIST(0,val(irc:int32)) (m:byte list)`;;

let k4_tie_tm = `tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F
  (SUB_LIST(0,val(irc:int32)) (m:byte list))])) (tls_g_ro g)`;;

(* the instance of S2N_IMS_MSG_PART for the chunks chs1 recorded and the     *)
(* rest z (eqm: APPEND (APPEND x (cat chs1)) z = m)                         *)
let k4_part_inst (chs1:term) (z:term) (k:term) (eqm:thm) (necat:thm) (cok:thm)
  (g:goal) : thm =
  let inv = ims_find `tls_inv_abs (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
    dps) cfg g` g in
  let hd = ims_find `tls_head_ok (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
    dps) cfg g` g in
  let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
  let out = ims_find `tls_g_out (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
    dps) g = []` g in
  let nprot = ims_find `~tls_msg_prot (m:byte list)` g in
  let tie = ims_find k4_tie_tm g in
  let th0 = MATCH_MP S2N_IMS_MSG_PART (end_itlist CONJ [inv; hd; out; fl;
    nprot; eqm; necat; cok; tie]) in
  let (vs,_) = strip_forall (concl S2N_IMS_MSG_PART) in
  SPEC k th0;;

(* the ties of the callbacks' region in the form of the ghost state *)
let k4_ties_tac =
  ims_derive(fun g ->
    REWRITE_RULE[GSYM (ims_find `read (memory :> bytes (io:int64,iol:num))
      (s:armstate) = st` g)] (ims_find `(inpf:num->byte list) (read (memory :>
      bytes (io:int64,iol:num)) (s':armstate)) = inpf st` g)) THEN
  ims_derive(fun g ->
    TRANS (ims_find `(inpf:num->byte list) (read (memory :> bytes
      (io:int64,iol:num)) (s':armstate)) = inpf (read (memory :> bytes
      (io,iol)) (s:armstate))` g) (ims_find `(inpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s:armstate)) = tls_g_inp g` g))
      THEN
  ims_derive(fun g ->
    let e = ims_find `(outpf:num->byte list) (read (memory :> bytes
      (io:int64,iol:num)) (s:armstate)) = tls_g_S g` g in
    let a = ims_aft_find (fun c -> try lhand c = `(outpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s':armstate))` && has_const_named
      "SUB_LIST" c && can (find_term (fun t -> t = `(outpf:num->byte list)
      (read (memory :> bytes (io:int64,iol:num)) (s:armstate))`)) c with _ ->
      false) g in
    REWRITE_RULE[e] a);;

(* F3: a later record failed: a prefix of all the records was sent *)
let k4_fC =
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && (try is_binary "<" (lhand(concl th)) with Failure _
      -> false) then
      MAP_EVERY (fun c -> if is_exists(concl c) then X_CHOOSE_THEN `k:num`
        ASSUME_TAC c else ASSUME_TAC c) (CONJUNCTS th)
    else NO_TAC) THEN
  ims_derive(fun g ->
    let a = ims_aft_find (fun c -> try lhand c = `(outpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s':armstate))` && has_const_named
      "SUB_LIST" c with _ -> false) g in
    let th = ims_post_rewrite g a in
    REWRITE_RULE[GSYM (ims_find `read (memory :> bytes (io:int64,iol:num))
      (s:armstate) = st` g)] th) THEN
  ims_dera(fun g ->
    let cat1 = ims_find (mk_eq(mk_comb(`s2n_ims_cat`, k4_chs), `xl:byte list`))
      g in
    let xne = ims_find `~((xl:byte list) = [])` g in
    let split1 = ims_find `APPEND (SUB_LIST(0,val(irc:int32)) (m:byte list))
      (xl:byte list) = m` g in
    let cok = ims_find (mk_comb(`s2n_ims_chunks_ok`, k4_chs)) g in
    let lhs = list_mk_icomb "APPEND" [list_mk_icomb "APPEND" [k4_xs;
      mk_comb(`s2n_ims_cat`, k4_chs)]; `[]:byte list`] in
    let eqm = TRANS (REWRITE_CONV[APPEND_NIL; cat1] lhs) split1 in
    let necat = EQT_ELIM (REWRITE_CONV[cat1; xne]
      (mk_neg(mk_eq(mk_comb(`s2n_ims_cat`, k4_chs), `[]:byte list`)))) in
    k4_part_inst k4_chs `[]:byte list` `k:num` eqm necat cok g) THEN
  k4_ties_tac THEN
  k4_fin_tac
    (DISJ2_TAC THEN DISJ2_TAC THEN
     EXISTS_TAC (list_mk_icomb "s2n_ims_with" [`g:tls_ghost`; ims_ro';
        list_mk_icomb "APPEND" [`tls_g_S g`; list_mk_icomb "SUB_LIST"
          [mk_pair(`0`,`k:num`); k4_W]]]) THEN
     CONJ_TAC THENL
      [FIRST_ASSUM(fun th -> if is_forall(concl th) && (try has_const_named
        "OcFailed" (concl th) with Failure _ -> false) then MATCH_ACCEPT_TAC th
        else NO_TAC);
       REWRITE_TAC[S2N_IMS_WITH_FIELDS] THEN CONJ_TAC THEN FIRST_ASSUM
         ACCEPT_TAC]);;

(* the name of the cut of F2 in the assumptions *)
let k4_cut = `cut:num`;;

(* F2: the first record was written and its flush failed *)
let k4_k1 = `MIN (LENGTH (xl:byte list)) (s2n_record_writev_payload_gcc13_O2
  (mfl:int16) (ovr:int32) (htype:int32))`;;

let k4_c1 = mk_comb(mk_comb(`SUB_LIST:num#num->byte list->byte list`,
  mk_pair(`0`, k4_k1)), `xl:byte list`);;

let k4_z = mk_comb(mk_comb(`SUB_LIST:num#num->byte list->byte list`,
  mk_pair(k4_k1, mk_binop `(-):num->num->num` `LENGTH (xl:byte list)` k4_k1)),
  `xl:byte list`);;

let k4_chs1 = mk_list([k4_c1], `:byte list`);;

let k4_W1 = mk_comb(`s2n_ims_cat`, mk_comb(mk_comb(`MAP:(byte list->byte
  list)->(byte list)list->(byte list)list`, `tls_plain (word 22)`), k4_chs1));;

let k4_ro1 = list_mk_icomb "APPEND" [`tls_g_ro g`; list_mk_icomb "s2n_ims_recs"
  [`word 22:byte`; `F`; k4_chs1]];;

let k4_f2_pre =
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && can (find_term (fun t -> t = `read (memory :>
      bytes32 (word_add stackpointer (word 120))) (s':armstate) = word 2`))
      (concl th) then
      MAP_EVERY (fun c ->
        if is_exists(concl c) then
          (if can (find_term (fun t -> try fst(dest_const t) = "aead_frame"
            with _ -> false)) (concl c)
           then X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC c
           else X_CHOOSE_THEN `cut:num` STRIP_ASSUME_TAC c)
        else ASSUME_TAC c) (CONJUNCTS th)
    else NO_TAC) THEN
  ims_dera(fun g ->
    let pl = ims_find `1 <= s2n_record_writev_payload_gcc13_O2 (mfl:int16)
      (ovr:int32) (htype:int32) /\ s2n_record_writev_payload_gcc13_O2 mfl ovr
      htype <= 2 EXP 14` g in
    let xne = ims_find `~((xl:byte list) = [])` g in
    MP (SPECL [`xl:byte list`; `s2n_record_writev_payload_gcc13_O2 (mfl:int16)
      (ovr:int32) (htype:int32)`] S2N_IMS_FIRST_CHUNK) (CONJ xne pl));;

let k4_pl1 = mk_comb(mk_comb(`tls_plain:byte->byte list->byte list`, `word
  22:byte`), k4_c1);;

let k4_rec1_th g =
  let ne = ims_find `~(spv:byte = word 0)` g in
  MP (SPECL [`SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `ivb:byte list`; `bytelist_of_num 8 sv`; `spv:byte`] S2N_IMS_REC1) ne;;

(* the post facts of F2 in terms of the plain record of the first chunk *)
let k4_f2_norm =
  ims_dera(fun g ->
    let rec1 = k4_rec1_th g in
    let st_eq = ims_find `read (memory :> bytes (io:int64,iol:num))
      (s:armstate) = st` g in
    let osts = ims_find `(outpf:num->byte list) (read (memory :> bytes
      (io:int64,iol:num)) (s:armstate)) = tls_g_S g` g in
    let rw th = REWRITE_RULE[rec1; VAL_WORD_0; WORD_ADD_0; APPEND; ADD_CLAUSES;
      APPEND_NIL] th in
    let lt a b = try is_binary "<" a && lhand a = b with _ -> false in
    let p1 = ims_aft_find (fun c -> lt c k4_cut) g in
    let p2 = ims_aft_find (fun c -> try lhand c = `(outpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s':armstate))` && has_const_named
      "SUB_LIST" c && can (find_term (fun t -> t = k4_cut)) c with _ -> false)
      g in
    let p2' = REWRITE_RULE[osts] (REWRITE_RULE[GSYM st_eq] (rw p2)) in
    let p3 = ims_aft_find (fun c -> try has_const_named "bytelist" (lhand c) &&
      is_eq c && can (find_term (fun t -> t = `s':armstate`)) c && can
      (find_term (fun t -> t = `ob:int64`)) c with _ -> false) g in
    let p4 = ims_aft_find (fun c -> try lhand c = `read (memory :> bytes32
      (word_add (conn:int64) (word 1776))) (s':armstate)` && can (find_term
      (fun t -> t = k4_cut)) c with _ -> false) g in
    let p5 = ims_aft_find (fun c -> try lhand c = `read (memory :> bytes32
      (word_add (conn:int64) (word 1780))) (s':armstate)` && has_const_named
      "s2n_record_writev_record_gcc13_O2" c with _ -> false) g in
    let p6 = ims_aft_find (fun c -> try lhand c = `read (memory :> bytes32
      (word_add (conn:int64) (word 1784))) (s':armstate)` && has_const_named
      "s2n_record_writev_record_gcc13_O2" c with _ -> false) g in
    let p7 = ims_aft_find (fun c -> try is_binary "<=" c && has_const_named
      "s2n_record_writev_record_gcc13_O2" c && rand c = `nb:num` with _ ->
      false) g in
    end_itlist CONJ (map rw [p1; p3; p4; p5; p6; p7] @ [p2']));;

(* the abstract states after the first record *)
let k4_f2_ghost =
  ims_dera(fun g ->
    let split2 = ims_find (mk_eq(list_mk_icomb "APPEND" [k4_c1; k4_z], `xl:byte
      list`)) g in
    let split1 = ims_find `APPEND (SUB_LIST(0,val(irc:int32)) (m:byte list))
      (xl:byte list) = m` g in
    let nec1 = ims_find (mk_neg(mk_eq(k4_c1, `[]:byte list`))) g in
    let len1 = ims_find (mk_eq(mk_comb(`LENGTH:byte list->num`, k4_c1), k4_k1))
      g in
    let ge1 = ims_find (mk_binop `(<=):num->num->bool` `1` k4_k1) g in
    let le1 = ims_find (mk_binop `(<=):num->num->bool` k4_k1 `2 EXP 14`) g in
    let lhs = list_mk_icomb "APPEND" [list_mk_icomb "APPEND" [k4_xs;
      mk_comb(`s2n_ims_cat`, k4_chs1)]; k4_z] in
    let eqm = TRANS (REWRITE_CONV[s2n_ims_cat; APPEND_NIL; GSYM APPEND_ASSOC;
      split2] lhs) split1 in
    let necat = EQT_ELIM (REWRITE_CONV[s2n_ims_cat; APPEND_NIL; nec1]
      (mk_neg(mk_eq(mk_comb(`s2n_ims_cat`, k4_chs1), `[]:byte list`)))) in
    let cok = EQT_ELIM (REWRITE_CONV[S2N_IMS_CHUNKS_OK; len1; ge1; le1]
      (mk_comb(`s2n_ims_chunks_ok`, k4_chs1))) in
    let th = k4_part_inst k4_chs1 k4_z k4_cut eqm necat cok g in
    REWRITE_RULE[MAP; s2n_ims_cat; APPEND_NIL] th);;

let k4_g1 = list_mk_icomb "s2n_ims_with" [`g:tls_ghost`; k4_ro1; list_mk_icomb
  "APPEND" [`tls_g_S g`; list_mk_icomb "SUB_LIST" [mk_pair(`0`,k4_cut);
  k4_pl1]]];;

(* heap_repr at s' from the carved representation *)
let k4_heap_tac =
  ims_derive(fun g ->
    let pw = ims_find ccs_ne g in
    let th = MP (SPECL [ccs_bl; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `h1:H`; `s':armstate`] S2N_HSEE_CARVES_REPR)
      pw in
    CONJUNCT1 (EQ_MP th (ims_find (subst [`h1:H`,`h:H`] (vsubst
      [`s':armstate`,`s:armstate`] ccs_repr)) g)));;

(* the input tie of the callbacks' region *)
let k4_inp_tac =
  ims_derive(fun g ->
    REWRITE_RULE[GSYM (ims_find `read (memory :> bytes (io:int64,iol:num))
      (s:armstate) = st` g)] (ims_find `(inpf:num->byte list) (read (memory :>
      bytes (io:int64,iol:num)) (s':armstate)) = inpf st` g)) THEN
  ims_derive(fun g ->
    TRANS (ims_find `(inpf:num->byte list) (read (memory :> bytes
      (io:int64,iol:num)) (s':armstate)) = inpf (read (memory :> bytes
      (io,iol)) (s:armstate))` g) (ims_find `(inpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s:armstate)) = tls_g_inp g` g));;

(* F2 with the code IO: the first record was written, the flush failed *)
let k4_errno_tm = `read (memory :> bytes32 (word_add (tlsb:int64) (word 32)))
  (s':armstate)`;;

let k4_f2_io =
  k4_inp_tac THEN
  ims_derive(fun g ->
    let c = ims_aft_find (fun c -> try lhand c = k4_errno_tm && is_cond(rand c)
      with _ -> false) g in
    let ne = ims_find `~(read (memory :> bytes32 (eloc:int64)) (s':armstate) =
      word 11)` g in
    REWRITE_RULE[ne; COND_CLAUSES] c) THEN
  k4_fin_tac
    (DISJ2_TAC THEN DISJ1_TAC THEN
     MAP_EVERY EXISTS_TAC [`h1:H`; k4_g1] THEN
     REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN REPEAT CONJ_TAC
       THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM(fun th -> if is_forall(concl th) && (try has_const_named
         "OcFailed" (concl th) with Failure _ -> false) then MATCH_ACCEPT_TAC
         th else NO_TAC);
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[S2N_IMS_WITH_FIELDS] THEN FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[S2N_IMS_WITH_FIELDS] THEN FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM(fun th -> if (try concl th = mk_eq(k4_errno_tm, `word
         67108864:int32`) with Failure _ -> false) then REWRITE_TAC[th] THEN
         CONV_TAC WORD_REDUCE_CONV else NO_TAC)]);;

(* ---- F2 with the code IO_BLOCKED: the write is blocked --------------- *)
let k4_pl1len = mk_comb(`LENGTH:byte list->num`, k4_pl1);;

let k4_hwm1 = k4_pl1len;;

let k4_rch1 = mk_binop `(+):num->num->num` `val(irc:int32)` k4_k1;;

let k4_le_th a b th = MP (SPECL [a; b] (GENL [`a:num`;`b:num`] (ARITH_RULE `a <
  b ==> a <= b`))) th;;

(* facts of the blocked outcome in the forms of the keep lemma *)
let k4_blk_list = [
  k4_inp_tac;
  (* the flags word is as it was: eloc is 11, not 32 *)
  ims_derive(fun g ->
    let c = ims_aft_find (fun c -> try lhand c = `read (memory :> bytes32
      (conn:int64)) (s':armstate)` && is_cond(rand c) with _ -> false) g in
    let e11 = ims_find `read (memory :> bytes32 (eloc:int64)) (s':armstate) =
      word 11` g in
    let n32 = EQT_ELIM (WORD_REDUCE_CONV `~(word 11:int32 = word 32)`) in
    REWRITE_RULE[e11; n32; COND_CLAUSES] c);
  (* the cut is at most the length of the record *)
  ims_derive(fun g ->
    let lt = ims_aft_find (fun c -> try is_binary "<" c && lhand c = k4_cut &&
      rand c = k4_pl1len with _ -> false) g in
    k4_le_th k4_cut k4_pl1len lt);
  (* the bytes of the buffer from the cut on *)
  ims_derive(fun g ->
    let b = ims_aft_find (fun c -> try is_eq c && has_const_named "bytelist"
      (lhand c) && can (find_term (fun t -> t = `s':armstate`)) c && can
      (find_term (fun t -> t = `ob:int64`)) c with _ -> false) g in
    let le = ims_find (mk_binop `(<=):num->num->bool` k4_cut k4_pl1len) g in
    MP (SPECL [`ob:int64`; k4_pl1; k4_cut; `s':armstate`]
      S2N_IMS_BYTELIST_TAIL) (CONJ le b));
  (* the high water mark is at least the length of the record *)
  ims_derive(fun g ->
    ISPEC k4_pl1len LE_REFL);
  (* the output of the callbacks' region with the old value in the sum *)
  ims_derive(fun g ->
    let p2 = ims_aft_find (fun c -> try lhand c = `(outpf:num->byte list) (read
      (memory :> bytes (io:int64,iol:num)) (s':armstate))` && has_const_named
      "SUB_LIST" c && can (find_term (fun t -> t = k4_cut)) c && can (find_term
      (fun t -> t = `tls_g_S g`)) c with _ -> false) g in
    let osts = ims_find `(outpf:num->byte list) (read (memory :> bytes
      (io:int64,iol:num)) (s:armstate)) = tls_g_S g` g in
    REWRITE_RULE[GSYM osts] p2);
  (* the cursor of handshake.io is at most the write cursor *)
  ims_derive(fun g ->
    let wm = ims_find `val(iwc:int32) = LENGTH (m:byte list)` g in
    let l2 = ims_find `LENGTH (xl:byte list) = LENGTH (m:byte list) -
      val(irc:int32)` g in
    let ge = ims_find `val(irc:int32) <= val(iwc:int32)` g in
    let k1 = SPECL [`LENGTH (xl:byte list)`;
      `s2n_record_writev_payload_gcc13_O2 (mfl:int16) (ovr:int32)
      (htype:int32)`] (GENL [`a:num`;`b:num`] (ARITH_RULE `MIN a b <= a`)) in
    let eq = ims_find `read (memory :> bytes32 (word_add (conn:int64) (word
      1900))) (s:armstate) = iwc` g in
    let th = MP (SPECL [`val(irc:int32)`; `val(iwc:int32)`; k4_k1; `LENGTH
      (xl:byte list)`; `LENGTH (m:byte list)`] S2N_IMS_RCH_LE) (end_itlist CONJ
      [l2; wm; ge; k1]) in
    REWRITE_RULE[GSYM eq] th);
  (* the flags byte of handshake.io and the counter of the bytes sent *)
  ims_derive(fun g ->
    REWRITE_RULE[GSYM (ims_find `read (memory :> bytes8 (word_add (conn:int64)
      (word 1908))) (s:armstate) = iofl` g)] (ims_find `read (memory :> bytes8
      (word_add (conn:int64) (word 1908))) (s':armstate) = word_or iofl (word
      4)` g));
  ims_derive(fun g ->
    let a = ims_aft_find (fun c -> try lhand c = `read (memory :> bytes64
      (word_add (conn:int64) (word 2104))) (s':armstate)` && rand c =
      mk_comb(`word_add (wbo:int64)`, mk_comb(`word:num->int64`, k4_cut)) with
      _ -> false) g in
    REWRITE_RULE[GSYM (ims_find `read (memory :> bytes64 (word_add (conn:int64)
      (word 2104))) (s:armstate) = wbo` g)] a);
  (* the bytes pending in out *)
  ims_derive(fun g ->
    let wire = ims_aft_find (fun c -> try is_eq c && lhand c =
      mk_comb(mk_comb(`tls_g_wire:tls_prims->tls_ghost->byte list`,
      `s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`), k4_g1) with _ ->
      false) g in
    let le = ims_find (mk_binop `(<=):num->num->bool` k4_cut k4_pl1len) g in
    MATCH_MP S2N_IMS_OUT_PARTIAL (CONJ wire le))
];;

let k4_blk_facts = EVERY k4_blk_list;;

(* ---- F2 blocked: the keep part, the rest and the blocked post -------- *)
let k4_s1 = list_mk_icomb "APPEND" [`tls_g_S g`; list_mk_icomb "SUB_LIST"
  [mk_pair(`0`,k4_cut); k4_pl1]];;

let k4_blk_keep =
  ims_derive(fun g ->
    let split1 = ims_find `APPEND (SUB_LIST(0,val(irc:int32)) (m:byte list))
      (xl:byte list) = m` g in
    let len = ims_find `LENGTH (SUB_LIST(0,val(irc:int32)) (m:byte list)) = val
      irc` g in
    let cutl = MP (SPECL [`m:byte list`; `xl:byte list`; `val(irc:int32)`;
      k4_k1] S2N_IMS_SUB_LIST_CUT) (CONJ split1 len) in
    let ok = snd(find (fun (_,th) -> let c = concl th in has_const_named
      "tls_ro_ok" c && can (find_term (fun t -> t = k4_k1)) c) (fst g)) in
    REWRITE_RULE[GSYM cutl] ok) THEN
  ims_dera(fun g ->
    let hw = ims_find (mk_eq(`read (memory :> bytes32 (word_add (conn:int64)
      (word 1784))) (s':armstate)`, mk_comb(`word:num->int32`, k4_hwm1))) g in
    let inst = SPECL [`pc:num`; imwP; `conn:int64`; `io:int64`; `iol:num`;
      `inpf:num->byte list`; `outpf:num->byte list`; `ka:int64`; `kl:num`;
      `blkv:num->int64->num option`; `aeadv:num->int64->(num#byte list)option`;
      `cipv:num->int64->C option`; `live:H->(int64#num)list`; `h:H`; `h1:H`;
      `g:tls_ghost`; k4_ro1; k4_s1; `s:armstate`; `s':armstate`; k4_hwm1;
      k4_cut; k4_pl1len; k4_rch1; `ob:int64`; `nb:num`; ims_sec_tm; `ip:int64`;
      `iodata:int64`; `m:byte list`; k4_pl1; k4_chs1] S2N_IMS_KEEP_K4B in
    let ants = conjuncts (lhand(concl inst)) in
    let prove_conj t =
      (if is_eq t && lhand t = rand t then REFL (lhand t) else ims_find t g) in
    MP inst (end_itlist CONJ (map prove_conj ants)));;

let k4_g1_rest =
  ims_derive(fun g ->
    let rest = ims_find `s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv
      (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg conn recvf sendf
      rctx sctx (live:H->(int64#num)list) (h1:H) g (s':armstate)` g in
    let iff = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `pkv:num->int64->num option`; `ka:int64`; `kl:num`; `mds:num->int64`;
      `mdr:num->int64->num->byte list->bool`; `kv:num->int64->kex_obj option`;
      imwP; `cfg:tls_cfg`; `conn:int64`; `recvf:int64`; `sendf:int64`;
      `rctx:int64`; `sctx:int64`; `live:H->(int64#num)list`; `h1:H`;
      `g:tls_ghost`; k4_ro1; k4_s1; `s':armstate`] S2N_IMS_REST_WITH in
    EQ_MP (SYM iff) rest);;

let k4_blk_of =
  ims_dera(fun g ->
    let rest = ims_find (subst [k4_g1,`g1:tls_ghost`] `s2n_ims_rest pc imp hs12
      sm12 pkv ka kl mds mdr kv (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
      dps) cfg conn recvf sendf rctx sctx (live:H->(int64#num)list) (h1:H)
      (g1:tls_ghost) (s':armstate)`) g in
    let keep = ims_find (subst [k4_g1,`g1:tls_ghost`] `s2n_ims_keep pc
      (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) (conn:int64) (io:int64)
      (iol:num) (inpf:num->byte list) (outpf:num->byte list) (ka:int64)
      (kl:num) (blkv:num->int64->num option) (aeadv:num->int64->(num#byte
      list)option) (cipv:num->int64->C option) (live:H->(int64#num)list) (h1:H)
      (g1:tls_ghost) (s':armstate)`) g in
    let nf = ims_find `~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)` g in
    let tgt = subst [k4_g1,`g1:tls_ghost`] `~(tls_nfin (tls_ev_msgs (tls_g_tr
      (g1:tls_ghost))) = 2)` in
    let nf1 = EQ_MP (SYM (REWRITE_CONV[S2N_IMS_WITH_FIELDS] tgt)) nf in
    REWRITE_RULE[S2N_IMS_WITH_FIELDS] (MATCH_MP S2N_IMS_BLOCKED_OF (end_itlist
      CONJ [nf1; rest; keep])));;

(* facts for the closing of the blocked post *)
let k4_blk_closing =
  ims_derive(fun g ->
    let e11 = ims_find `read (memory :> bytes32 (eloc:int64)) (s':armstate) =
      word 11` g in
    let c = ims_aft_find (fun c -> try lhand c = k4_errno_tm && is_cond(rand c)
      with _ -> false) g in
    REWRITE_RULE[e11; COND_CLAUSES] c) THEN
  ims_derive(fun g ->
    let e11 = ims_find `read (memory :> bytes32 (eloc:int64)) (s':armstate) =
      word 11` g in
    let f = ims_aft_find (fun c -> try is_imp c && lhand c = `fair_w:bool` with
      _ -> false) g in
    REWRITE_RULE[e11] f) THEN
  ims_derive(fun g ->
    let lt = ims_aft_find (fun c -> try is_binary "<" c && lhand c = k4_cut &&
      rand c = k4_pl1len with _ -> false) g in
    MP (SPECL [k4_pl1; k4_cut] S2N_IMS_SUBLEN) lt) THEN
  ims_derive(fun g ->
    let lt = ims_find (mk_binop `(<):num->num->bool` (mk_comb(`LENGTH:byte
      list->num`, mk_comb(mk_comb(`SUB_LIST:num#num->byte list->byte list`,
      mk_pair(`0`,k4_cut)), k4_pl1))) k4_pl1len) g in
    let imp = ims_aft_find (fun c -> try is_imp c && lhand c = concl lt &&
      is_forall (rand c) with _ -> false) g in
    MP imp lt);;

(* the caller's *blocked is not touched by the call *)
let k4_blocked_tac =
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (blocked:int64,4))`,
    ims_wfull_app)) ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN
     ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN IMS_ATOM_TAC ccs_bl; ALL_TAC]
     THEN
  SUBGOAL_THEN (mk_comb(`ALL (nonoverlapping (blocked:int64,4))`, ims_rc))
    ASSUME_TAC THENL
   [IMS_ATOM_TAC ccs_bl; ALL_TAC] THEN
  ims_derive(fun g ->
    let th = MP (SPECL [ims_wfull_app; ims_rc; `blocked:int64`; `4`;
      `s:armstate`; `s':armstate`] S2N_IMS_FRAME_BYTES2)
       (end_itlist CONJ [ims_find (mk_comb(`ALL (nonoverlapping
         (blocked:int64,4))`, ims_wfull_app)) g;
                         ims_find (mk_comb(`ALL (nonoverlapping
                           (blocked:int64,4))`, ims_rc)) g;
                         ims_find ims_frc g]) in
    let (wd,rb) = ims_bk 4 in
    let th1 = REWRITE_RULE[GSYM rb] (AP_TERM wd th) in
    REWRITE_RULE[ims_find `read (memory :> bytes32 (blocked:int64))
      (s:armstate) = word 2` g] th1);;

(* the blocked post for the first record *)
let k4_f2_blk_post =
  k4_fin_tac
    (DISJ1_TAC THEN
     MAP_EVERY EXISTS_TAC [`h1:H`; k4_g1] THEN
     REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN
     REPEAT CONJ_TAC THEN REWRITE_TAC[S2N_IMS_WITH_FIELDS] THEN
     FIRST
      [FIRST_ASSUM ACCEPT_TAC;
       (* the abstract step: blocked, as the callback is not fair *)
       FIRST_ASSUM(fun th -> if is_forall(concl th) && (try has_const_named
         "OcBlockedWrite" (concl th) with Failure _ -> false) then MATCH_MP_TAC
         th else NO_TAC) THEN
       FIRST_ASSUM ACCEPT_TAC;
       (* the head, and the clause of the wire for a message in flight *)
       (REWRITE_TAC[ASSUME `tls_g_fl g = [EvMsg F m]`; NOT_CONS_NIL] THEN
         NO_TAC);
       (* conjunctions left by the unfolding *)
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;


let k4_xsplit_tac =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && has_const_named "X0" (concl th) then
      DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC th
    else NO_TAC);;

let k4_abbrev_tac =
  ABBREV_TAC `nb = s2n_iow_bufsize_gcc13_O2 mfl ovr htype` THEN
  ABBREV_TAC `ob = FST ((alloc:H->num->int64#H) h nb)` THEN
  ABBREV_TAC `h1 = SND ((alloc:H->num->int64#H) h nb)`;;

let k4_ant_tac =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC
    THEN
  S2N_IMW_FACTS_TAC THEN
  S2N_IMS_K4_PRE1_TAC THEN S2N_IMS_K4_PRE2_TAC THEN
  S2N_IMS_K4_PRE3_TAC THEN S2N_IMS_K4_PRE4_TAC THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN ims_report ims_k4_a_tac;
    REPEAT CONJ_TAC THEN ims_report ims_k4_p_tac];;

let k4_fail_tac =
  k4_fail_split THENL
   [k4_fA;
    k4_f2_pre THEN EVERY k4_heap_steps THEN k4_f2_norm THEN k4_f2_ghost THEN
    ASM_CASES_TAC `read (memory :> bytes32 (eloc:int64)) (s':armstate) =
                   word 11` THENL
     [EVERY k4_blk_list THEN k4_blocked_tac THEN k4_blk_closing THEN
      EVERY k4_common_steps THEN k4_blk_keep THEN k4_g1_rest THEN
      k4_blk_of THEN k4_f2_blk_post;
      k4_f2_io];
    k4_fC];;

let k4_after_tac =
  X_GEN_TAC `s:armstate` THEN X_GEN_TAC `s':armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  S2N_IMW_FACTS_TAC THEN
  S2N_IMS_K4_PRE1_TAC THEN S2N_IMS_K4_PRE2_TAC THEN
  S2N_IMS_K4_PRE3_TAC THEN S2N_IMS_K4_PRE4_TAC THEN
  ims_resolve_tac THEN k4_abbrev_tac THEN
  k4_case_tac THEN k4_spv_tac THEN k4_spvne_tac THEN k4_ghost_tac THEN
  k4_shared_tac THEN k4_ea_tac THEN
  k4_xsplit_tac THENL [EVERY k4_succ_steps; k4_fail_tac];;

let S2N_IMS_K4 = prove(S2N_IMS_K4_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN
  MAP_EVERY (fun (gv,rd) -> GHOST_INTRO_TAC gv rd) (ims_extra_steps @
    ims_steps_k4) THEN
  HSL_LIFT_TAC s2n_ims_k4_thm THEN
  CONJ_TAC THENL [k4_ant_tac; k4_after_tac]);;
