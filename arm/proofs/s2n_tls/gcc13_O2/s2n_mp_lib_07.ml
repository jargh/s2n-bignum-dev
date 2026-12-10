(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 7 of 10 of the tactics and the lemmas for the proofs of the paths of *)
(* the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_06.ml";;

(* ------------------------------------------------------------------------- *)
(* The post of an exit that has processed the head invariant: the ties of    *)
(* the callbacks' region from the head invariant (the first two conjuncts of *)
(* the part K), and small facts of the empty remainder.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_HEAD_TIES = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
       cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_MP_HEAD_SPLIT; s2n_mp_K] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_MP_INCOMPLETE_NIL0 = prove
 (`tls_hs_incomplete ([]:byte list)`,
  REWRITE_TAC[tls_hs_incomplete; LENGTH] THEN ARITH_TAC);;

let S2N_MP_ROOM_NIL = prove
 (`s2n_mp_room ([]:byte list) []`,
  REWRITE_TAC[s2n_mp_room; APPEND; LENGTH] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The success exit after s2n_finish_read: the abstract facts of the new     *)
(* ghost state g' (the trace with the message appended), from the invariant  *)
(* that s2n_finish_read gives, and the instance of S2N_MP_TAIL708 for it.    *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_gF =
 `TlsGhost (tls_g_ss (g:tls_ghost))
    (APPEND (tls_g_tr g) [EvMsg T (APPEND (hb:byte list) d)]) []
    (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
    (tls_g_inp g)`;;

(* the invariant inside the function for the new ghost state, at state sc *)

let s2n_mp_inv_mid_gF asl sc =
  snd(find (fun (_,th) ->
    let c = concl th in
    s2n_mp_hd c = "s2n_drv_inv_mid" &&
    (let args = snd(strip_comb c) in
     List.length args >= 4 &&
     el (List.length args - 4) args = s2n_mp_gF &&
     last args = sc)) asl);;

(* the wire of the trace does not change when a message of the client that  *)
(* is a ClientHello or the client's Finished is appended: S2N_MP_WIRE_RECV *)
(* of part42b.ml *)

let S2N_MP_SUCC_ABS = prove
 (`!P cfg (g:tls_ghost) (hb:byte list) (d:byte list) (ri':tls_rec list) p.
     tls_srv_reads P cfg g /\ tls_g_S g = tls_g_wire P g /\
     tls_g_ri g = APPEND ri' [TlsRec (word 22) d p] /\
     tls_g_fl g = [] /\ tls_g_rest g = [] /\ tls_hs_incomplete hb /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F) /\
     tls_hs_complete (APPEND hb d) /\
     (HD (APPEND hb d) = word 1 \/ HD (APPEND hb d) = word 20) /\
     (HD (APPEND hb d) = word 1
      ==> S2N_HCP_TR_SHAPE (tls_g_tr g) /\
          S2N_HCP_MS_SHAPE (tls_ev_msgs (tls_g_tr g))) /\
     tls_srv_next_event (tls_g_tr g)
       (s2n_hsl_recv_ev (HD (APPEND hb d))) /\
     (?st. tls_view_mid P cfg (tls_g_ss g)
             (APPEND (tls_g_tr g) [EvMsg T (APPEND hb d)]) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) [] st F)
     ==> tls_inv_abs P cfg
           (TlsGhost (tls_g_ss g)
              (APPEND (tls_g_tr g) [EvMsg T (APPEND hb d)]) []
              (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
              (tls_g_S g) (tls_g_inp g)) /\
         tls_cont P cfg g
           (TlsGhost (tls_g_ss g)
              (APPEND (tls_g_tr g) [EvMsg T (APPEND hb d)]) []
              (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
              (tls_g_S g) (tls_g_inp g)) /\
         tls_mp_shape g (APPEND hb d)
           (TlsGhost (tls_g_ss g)
              (APPEND (tls_g_tr g) [EvMsg T (APPEND hb d)]) []
              (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
              (tls_g_S g) (tls_g_inp g)) /\
         tls_head_ok P cfg
           (TlsGhost (tls_g_ss g)
              (APPEND (tls_g_tr g) [EvMsg T (APPEND hb d)]) []
              (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
              (tls_g_S g) (tls_g_inp g)) /\
         tls_g_S
           (TlsGhost (tls_g_ss g)
              (APPEND (tls_g_tr g) [EvMsg T (APPEND hb d)]) []
              (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
              (tls_g_S g) (tls_g_inp g)) =
         tls_g_wire P
           (TlsGhost (tls_g_ss g)
              (APPEND (tls_g_tr g) [EvMsg T (APPEND hb d)]) []
              (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
              (tls_g_S g) (tls_g_inp g))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `tls_inv_abs P cfg
      (TlsGhost (tls_g_ss (g:tls_ghost))
         (APPEND (tls_g_tr g) [EvMsg T (APPEND (hb:byte list) d)]) []
         (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
         (tls_g_S g) (tls_g_inp g))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_exists(concl th) &&
         free_in `EvMsg T (APPEND (hb:byte list) d)` (concl th)
      then X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC th else NO_TAC) THEN
    MATCH_MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`;
      `TlsGhost (tls_g_ss (g:tls_ghost))
         (APPEND (tls_g_tr g) [EvMsg T (APPEND (hb:byte list) d)]) []
         (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
         (tls_g_S g) (tls_g_inp g)`; `[]:byte list`;
      `st:tls_server_state`] S2N_MP_INV_OF_MID) THEN
    REWRITE_TAC S2N_MP_GHOST_FIELDS THEN
    ASM_REWRITE_TAC[S2N_MP_INCOMPLETE_NIL0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
    `TlsGhost (tls_g_ss (g:tls_ghost))
       (APPEND (tls_g_tr g) [EvMsg T (APPEND (hb:byte list) d)]) []
       (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
       (tls_g_S g) (tls_g_inp g)`; `hb:byte list`; `d:byte list`;
    `ri':tls_rec list`; `p:bool`] S2N_MP_DONE_ABS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                `APPEND (hb:byte list) d`] S2N_MP_WIRE_RECV) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[tls_g_S] THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Facts of the checkpoint call: the configuration is not NULL (a block of   *)
(* the allocator is apart from the first page), and the name of the message  *)
(* is not NULL (the relocated slots of the table of names).                  *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_NONNULL_OF_NOV = prove
 (`!(p:int64) n. 0 < n /\ nonoverlapping (p,n) (word 0:int64,4096)
                 ==> ~(p = word 0)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `nonoverlapping (p:int64,n) (word 0:int64,4096)` THEN
  ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo;
                  VAL_WORD_0; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `0`]) THEN
  REWRITE_TAC[CONG_REFL; ADD_CLAUSES] THEN ASM_ARITH_TAC);;

(* the configuration of the connection is not NULL: it is a block of the     *)
(* allocator, which are apart from the first page                            *)

let S2N_MP_CFG_NZ_TAC =
  W(fun (asl,g) ->
    let sc = s2n_mp_cur_s g in
    let am = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "allocator_model") in
    let regions,align,hrv,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),hh),s) -> s = sc | _ -> false) asl) in
    let h' = rand(rator(concl hr)) in
    let sz = mk_small_numeral(layout "s2n_config_size") in
    let memcfg = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("MEM",_),Comb(Comb(Const(",",_),a),n)),l) ->
          a = `cfgp:int64` && n = sz && l = mk_comb(live,h')
      | _ -> false) asl) in
    let eth = MP (ISPECL [regions;align;hrv;live;alloc;free;h';sc;
                          `cfgp:int64`; sz] S2N_MP_LIVE_REGION)
                 (CONJ am (CONJ hr memcfg)) in
    let ath0 = s2n_mp_asm asl
      (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                        `word 0:int64,4096`)),
               regions)) in
    let nov = MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth ath0) in
    let nz = MP (SPECL [`cfgp:int64`; sz] S2N_MP_NONNULL_OF_NOV)
                (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                         (mk_binop `(<):num->num->bool` `0` sz)))
                      nov) in
    let ctm = mk_cond(`cfgp:int64 = word 0`,`0`,sz) in
    let ifs = filter (fun (_,th) -> free_in ctm (concl th)) asl in
    ASSUME_TAC nz THEN
    MAP_EVERY (fun (_,th) ->
      ASSUME_TAC(REWRITE_RULE[nz; COND_CLAUSES] th)) ifs);;

(* the facts of the success exit at the state sc after s2n_finish_read: the  *)
(* cursors of `in` are equal (the test of the loop), and the abstract facts  *)
(* of the new ghost state                                                    *)

let S2N_MP_SUCC_FACTS_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let inv = s2n_mp_inv_mid_gF asl sc in
    let split = CONJUNCTS(REWRITE_RULE (S2N_MP_MID_SPLIT ::
      S2N_MP_GHOST_FIELDS)
                            inv) in
    let view = REWRITE_RULE[APPEND_NIL]
                 (find (fun th -> is_exists(concl th)) split) in
    let inrec = find (fun th -> s2n_mp_hd (concl th) = "s2n_drv_in_rec")
                     split in
    let eq = MATCH_MP S2N_MP_INREC_EQ inrec in
    let get tm = s2n_mp_asm asl tm in
    (* the type of the message: HD hb is 1 or 20, and HD (hb ++ d) = HD hb *)
    let hdth = s2n_mp_asm_p asl (fun c ->
      is_eq c && lhand c = `HD (hb:byte list)` &&
      (rand c = `word 1:byte` || rand c = `word 20:byte`)) in
    let ne = MP (ISPEC `hb:byte list` S2N_MP_LEN4_NE)
                (s2n_mp_asm asl `4 <= LENGTH (hb:byte list)`) in
    let hdapp = MP (SPECL [`hb:byte list`; `d:byte list`] S2N_MP_HD_APPEND) ne
      in
    let hdd =
      let e = REWRITE_RULE[GSYM hdapp] hdth in
      if rand(concl hdth) = `word 1:byte`
      then DISJ1 e `HD (APPEND (hb:byte list) d) = word 20`
      else DISJ2 `HD (APPEND (hb:byte list) d) = word 1` e in
    let prem = [
      s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_reads");
      get `tls_g_S (g:tls_ghost) = tls_g_wire (s2n_prims_of H SEAL OPEN pub pt
        dh ptv SIGN dps) g`;
      get `tls_g_ri (g:tls_ghost) = APPEND (ri':tls_rec list) [TlsRec (word 22)
        d p]`;
      get `tls_g_fl (g:tls_ghost) = []`;
      get `tls_g_rest (g:tls_ghost) = []`;
      get `tls_hs_incomplete (hb:byte list)`;
      s2n_mp_asm_p asl (fun c -> is_exists c && has_const_named "tls_view_mid"
        c
                                 && free_in `APPEND (hb:byte list) d` c
                                 && not (free_in `EvMsg T (APPEND (hb:byte
                                   list) d)` c));
      get `tls_hs_complete (APPEND (hb:byte list) d)`;
      hdd;
      view] in
    let th = MP (SPECL [s2n_mp_prims; `cfg:tls_cfg`; `g:tls_ghost`;
                        `hb:byte list`; `d:byte list`; `ri':tls_rec list`;
                        `p:bool`] S2N_MP_SUCC_ABS)
                (end_itlist CONJ prem) in
    MAP_EVERY ASSUME_TAC
      (eq :: map (REWRITE_RULE S2N_MP_GHOST_FIELDS) (CONJUNCTS th)));;

(* ------------------------------------------------------------------------- *)
(* The tail of the pass that has processed the whole message, from the *)
(* return of s2n_finish_read (offset 680: the test of its result, the test
   of *)
(* the cursors of `in`, the restore of the registers and the wipe of the *)
(* record): S2N_MP_TAIL680, with the invariant of s2n_finish_read. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_FACTS_NW_TAC =
  S2N_MP_STACK_NORM_TAC THEN
  W(fun (asl,w) ->
    let invth = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv_mid" (concl th)) asl) in
    let th = REWRITE_RULE (s2n_mp_ghost_eqs asl)
      (REWRITE_RULE[s2n_drv_inv_mid; s2n_drv_mem_mid; s2n_drv_in_rec;
                    s2n_drv_buf_in; s2n_srv_hs_in; s2n_srv_fields_in;
                    s2n_srv_heap; LET_DEF; LET_END_DEF] invth) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_MP_FLIP_TAC THEN
  W(fun (asl,w) ->
    let ic = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_int_core" (concl th)) asl) in
    let th = REWRITE_RULE (s2n_mp_ghost_eqs asl)
      (S2N_MP_ADDR_RULE
        (REWRITE_RULE[s2n_int_hio; s2n_int_bufs; s2n_int_stuffer; ALL;
                      LET_DEF; LET_END_DEF]
          (MATCH_MP S2N_MP_INT_CORE_HIO ic))) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_MP_OWNED_TAC THEN
  W(fun (asl,w) ->
    let envth = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Comb(Comb(Comb(Const("s2n_srv_env",_),_),_),_),_),_) -> true
      | _ -> false) asl) in
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT envth) THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_MP_ENV_GOT_MEMSET envth) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env] envth)) THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "tls_get_addr_contract" (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  S2N_PCREL_MEMORY_TAC;;

(* the test of the result of s2n_finish_read (W0 = 0) and of the cursors of *)
(* `in` (equal: the record is consumed) *)

let S2N_MP_CURSORS680_TAC =
  SUBGOAL_THEN `read W0 s0 = (word 0:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[WORD_ZX_0]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv_mid" (concl th)) asl) in
    let split = CONJUNCTS(REWRITE_RULE[S2N_MP_MID_SPLIT] inv) in
    let inrec = find (fun th -> s2n_mp_hd (concl th) = "s2n_drv_in_rec")
                     split in
    let eq = MATCH_MP S2N_MP_INREC_EQ inrec in
    let eq' = REWRITE_RULE (s2n_mp_ghost_eqs asl) eq in
    ASSUME_TAC eq');;

let S2N_MP_TAIL_TAC_GEN facts pre =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_MP_ENV_TAC THEN S2N_MP_GHOSTS_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_MP_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  facts THEN S2N_MP_INBUF_TAC THEN S2N_MP_HHWM_TAC THEN
  S2N_MP_KEEP_GH_TAC THEN S2N_MP_ENV_ATOM_TAC THEN S2N_MP_APART_TAC THEN
  pre THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A) [layout "s2n_record_wipe"] THEN
  S2N_MP_RW_FACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A) [] THEN
  S2N_MP_STACK_CANON_FROM "s0" THEN S2N_MP_TAIL_REGIONS_TAC THEN
  S2N_MP_FINAL_TAC THEN
  W(fun (asl,w) ->
    let se = rand(lhand(fst(dest_conj w))) in
    S2N_MP_FRAME_FACT_TO_TAC s2n_mp_tail_w1 se THEN
    SUBGOAL_THEN (s2n_mp_at se `(heap_repr:H->armstate->bool) h s9`)
      ASSUME_TAC THENL
     [S2N_MP_HEAP_KEEP_W S2N_MP_INBLOB_WIN_TAC; ALL_TAC] THEN
    S2N_MP_HIO_S0_TAC THEN S2N_MP_HIO_APART_TAC THEN
    S2N_MP_HIO_BYTES_TAC se THEN
    S2N_MP_WBUF_FRAME_TAC se THEN S2N_MP_WIPE_AFTER_TAC se THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_MP_SP_TAC; S2N_MP_OK_APPLY_TAC se]);;

let S2N_MP_TAIL680 = prove(S2N_MP_TAIL680_STMT,
  S2N_MP_TAIL_TAC_GEN S2N_MP_FACTS_NW_TAC S2N_MP_CURSORS680_TAC);;

(* the instance of a tail lemma for the new ghost state at the state sc *)

let s2n_mp_pc_sum_conv tm =
  match tm with
    Comb(Comb(Const("+",_),Comb(Comb(Const("+",_),Var("pc",_)),a)),b)
      when is_numeral a && is_numeral b ->
        (REWR_CONV (GSYM ADD_ASSOC) THENC RAND_CONV NUM_ADD_CONV) tm
  | _ -> failwith "s2n_mp_pc_sum_conv";;

let s2n_mp_tail_ens th asl sc =
  let hr = snd(find (fun (_,t) -> match concl t with
      Comb(Comb(Var("heap_repr",_),_),s) -> s = sc | _ -> false) asl) in
  let h' = rand(rator(concl hr)) in
  let vars,_ = strip_forall (concl th) in
  let args = map (fun v ->
    match fst(dest_var v) with
      "h" -> h' | "g" -> s2n_mp_gF | "hb" -> `[]:byte list`
    | "P" -> s2n_mp_prims | _ -> v) vars in
  let inst = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
               (REWRITE_RULE (S2N_MP_STACK_EQS @ S2N_MP_GHOST_FIELDS)
                  (SPECL args th)) in
  let known = [S2N_MP_INCOMPLETE_NIL0; S2N_MP_ROOM_NIL] in
  let get c =
    try find (fun th -> concl th = c) known with Failure _ ->
    try s2n_mp_asm asl c with Failure _ ->
    if is_eq c && lhand c = rand c then REFL (lhand c) else
    if is_disj c && rand c = `[]:byte list = []`
    then DISJ2 (lhand c) (REFL `[]:byte list`) else
    failwith ("s2n_mp_tail_ens: missing " ^ string_of_term c) in
  MP inst (end_itlist CONJ (map get (conjuncts(fst(dest_imp(concl inst))))));;

let S2N_MP_TAIL_RUN th =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let k = int_of_string(String.sub (fst(dest_var sc)) 1
              (String.length(fst(dest_var sc)) - 1)) + 1 in
    let ens = s2n_mp_tail_ens th asl sc in
    S2N_MP_DROP_WST_TAC THEN S2N_MP_UNMAP_FRAMES_TAC THEN
    S2N_MP_PRECALL_CLEAN_TAC THEN S2N_MP_CALL_HEAP2 S2N_MP_EXEC ens k);;

(* the post of the success exit at the state sv: the ghost state gF, the
   head *)
(* invariant from the tail lemma, the abstract facts from S2N_MP_SUCC_ABS    *)

let S2N_MP_SUCC_POST_TAC sv =
  S2N_MP_FINAL_HEAP_TAC sv THEN
  W(fun (asl,w) ->
    let head = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_drv_head" && vfree_in sv (concl th)) asl) in
    let ties = REWRITE_RULE S2N_MP_GHOST_FIELDS
                 (MATCH_MP S2N_MP_HEAD_TIES head) in
    let hr = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s) -> s = sv | _ -> false) asl) in
    let h' = rand(rator(concl hr)) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS ties) THEN
    DISJ1_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC s2n_mp_gF THEN
           REWRITE_TAC (s2n_drv_mp_post :: S2N_MP_GHOST_FIELDS) THEN
           EXISTS_TAC h' THEN REPEAT CONJ_TAC THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  DISJ1_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM
                    ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Helpers of the path of a complete message from the table dispatch to the *)
(* success exit (the call of the handler, the blinding, the checkpoint,      *)
(* s2n_finish_read and the return): the number of a state and its name, and  *)
(* the zero value of W0 after a call that returned 0.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_snum sv =
  int_of_string(String.sub (fst(dest_var sv)) 1
                  (String.length(fst(dest_var sv)) - 1));;

let s2n_mp_sname n = mk_var("s"^string_of_int n,`:armstate`);;

let S2N_MP_W0_ZERO_TAC sv =
  SUBGOAL_THEN (mk_eq(mk_comb(`read W0:armstate->int32`,sv),
                      `word 0:int32`)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_0]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The closing of the exits of a pass that leaves the unprocessed bytes u = *)
(* hb ++ d in handshake.io (an incomplete message) and wipes the record: the *)
(* heap, the frame, the after-facts, the head invariant (S2N_MP_OK_HEAD) and *)
(* the post of the statement, from the facts about handshake.io at the end *)
(* state se (cursors and bytes, as the callees left them). *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_OK_ARGS_D se =
  let vars,_ = strip_forall S2N_MP_OK_HEAD_STMT in
  map (fun v ->
    match fst(dest_var v) with
      "w" -> `130720`
    | "s" -> `s0:armstate`
    | "s'" -> se
    | "P" -> s2n_mp_prims
    | _ -> v) vars;;

(* the head invariant at se as an assumption *)

let S2N_MP_OK_HEAD_TAC se =
  W(fun (asl,_) ->
    let ghs = s2n_mp_gh_rules asl in
    let ok = SPECL (S2N_MP_OK_ARGS_D se) S2N_MP_OK_HEAD in
    let ant,head = dest_imp(concl ok) in
    let p11 = find (fun c ->
      match strip_comb c with
        Const("ALL",_),_ -> true | _ -> false) (conjuncts ant) in
    SUBGOAL_THEN p11 ASSUME_TAC THENL
     [REWRITE_TAC ghs THEN S2N_MP_P11_TAC; ALL_TAC] THEN
    SUBGOAL_THEN head ASSUME_TAC THENL
     [MATCH_MP_TAC ok THEN REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* s2n_mp_after for u from the facts at se: the cursors and bytes of         *)
(* handshake.io are given (H1..H4), the rest are those of the wipe           *)

(* the read cursor of handshake.io is 0 at the end (after a reread, or      *)
(* because it was 0 and nothing changed it)                                  *)

let S2N_MP_RC0_TAC se =
  W(fun (asl,_) ->
    let tm0 = s2n_mp_at se
      `read (memory :> bytes32 (word_add conn (word 1896))) s9 = word 0` in
    if exists (fun (_,th) -> concl th = tm0) asl then ALL_TAC
    else
      let tm1 = s2n_mp_at se
        `read (memory :> bytes32 (word_add conn (word 1896))) s9 = iorc` in
      let iorc0 = s2n_mp_asm asl `iorc:int32 = word 0` in
      ASSUME_TAC (REWRITE_RULE[iorc0] (s2n_mp_asm asl tm1)));;

let S2N_MP_AFTER_TAC se =
  S2N_MP_RC0_TAC se THEN
  W(fun (asl,_) ->
    let ghs = s2n_mp_gh_rules asl in
    let brc_eq = s2n_mp_asm asl `brc:int32 = bwc` in
    SUBGOAL_THEN (s2n_mp_at se
         `s2n_mp_after conn (APPEND (hb:byte list) d) s0 s9`) ASSUME_TAC THENL
     [REWRITE_TAC[s2n_mp_after] THEN REWRITE_TAC ghs THEN
      REWRITE_TAC[brc_eq; COND_CLAUSES] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

(* the abstract facts of an exit with g' = g: from the invariant at s0 and   *)
(* the incompleteness of hb ++ d *)

let S2N_MP_OK_ABS_TAC =
  W(fun (asl,w) ->
    let get tm = s2n_mp_asm asl tm in
    let prem = [
      s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_reads");
      get `tls_g_S (g:tls_ghost) = tls_g_wire (s2n_prims_of H SEAL OPEN pub pt
        dh ptv SIGN dps) g`;
      get `tls_g_ri (g:tls_ghost) = APPEND (ri':tls_rec list) [TlsRec (word 22)
        d p]`;
      get `tls_g_fl (g:tls_ghost) = []`;
      get `tls_g_rest (g:tls_ghost) = []`;
      get `tls_hs_incomplete (hb:byte list)`;
      s2n_mp_asm_p asl (fun c -> is_exists c && has_const_named "tls_view_mid"
        c
                                 && free_in `APPEND (hb:byte list) d` c);
      get `tls_hs_incomplete (APPEND (hb:byte list) d)`] in
    let th = MP (SPECL [s2n_mp_prims; `cfg:tls_cfg`; `g:tls_ghost`;
                        `hb:byte list`; `d:byte list`; `ri':tls_rec list`;
                        `p:bool`] S2N_MP_OK_ABS)
                (end_itlist CONJ prem) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* the post of the exit with g' = g at se: the head fact is an assumption    *)

let S2N_MP_OK_POST_TAC se =
  W(fun (asl,w) ->
    let head = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_drv_head" && vfree_in se (concl th)) asl) in
    let ties = MATCH_MP S2N_MP_HEAD_TIES head in
    MAP_EVERY ASSUME_TAC (CONJUNCTS ties) THEN
    DISJ1_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_MP_SP_TAC;
           EXISTS_TAC `g:tls_ghost` THEN
           REWRITE_TAC[s2n_drv_mp_post] THEN EXISTS_TAC `h:H` THEN
           REPEAT CONJ_TAC THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  DISJ1_TAC THEN REPEAT CONJ_TAC THEN
                  FIRST_ASSUM ACCEPT_TAC]]);;

(* the blob of handshake.io is empty or a live block: from the disjunction   *)
(* of s2n_int_hio (the second case: the handshake is complete and the blob   *)
(* freed)                                                                    *)

let s2n_mp_hiofact_tm =
 `val(iosz:int32) = 0 \/
  MEM (iodata:int64,val(iosz:int32)) ((live:H->(int64#num)list) h)`;;

let S2N_MP_HIOBLOB_FACT_TAC =
  W(fun (asl,_) ->
    if exists (fun (_,th) -> concl th = s2n_mp_hiofact_tm) asl then ALL_TAC
    else
      match (try Some(snd(find (fun (_,th) -> concl th =
               `MEM (iodata:int64,val(iosz:int32))
                    ((live:H->(int64#num)list) h)`) asl))
              with Failure _ -> None) with
        Some mem -> ASSUME_TAC (DISJ2 `val(iosz:int32) = 0` mem)
      | None ->
        let d184 = s2n_mp_asm_p asl (fun c ->
          is_disj c && free_in `ioall:int32` (rand c) &&
          free_in `ioall:int32` (lhand c)) in
        SUBGOAL_THEN s2n_mp_hiofact_tm ASSUME_TAC THENL
         [DISJ_CASES_THEN2
            (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN DISJ2_TAC THEN
                       FIRST_ASSUM ACCEPT_TAC)
            (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN DISJ1_TAC THEN
                       FIRST_ASSUM ACCEPT_TAC)
            d184;
          ALL_TAC]);;

(* the apartness of the blob of handshake.io from the stack window and the   *)
(* TLS block (S2N_MP_HIO_APART_TAC, from the fact that it is empty or live) *)

let s2n_mp_hio_e_tm =
  `(if iodata:int64 = word 0 then 0 else val(iosz:int32)) = val iosz`;;

let S2N_MP_HIO_APART2_BODY =
  let e_tm = s2n_mp_hio_e_tm in
  SUBGOAL_THEN e_tm (fun e_th ->
    ASSUME_TAC e_th THEN
    W(fun (asl,_) ->
      let ifs = filter (fun (_,th) ->
        free_in `if iodata:int64 = word 0 then 0 else val(iosz:int32)`
                (concl th) && not (concl th = e_tm)) asl in
      MAP_EVERY (fun (_,th) -> ASSUME_TAC(REWRITE_RULE[e_th] th)) ifs)) THENL
   [COND_CASES_TAC THENL
     [SUBGOAL_THEN `iosz:int32 = word 0` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[VAL_WORD_0];
      REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (iodata:int64,val(iosz:int32))
      (word_sub stackpointer (word (sk + 130720)),sk + 130720) /\
    nonoverlapping (iodata:int64,val(iosz:int32)) (tlsb:int64,36)`
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [FIRST_ASSUM(fun th ->
      if concl th = s2n_mp_hiofact_tm then
        DISJ_CASES_THEN2
          (fun z -> ASSUME_TAC z THEN CONJ_TAC THEN
                    MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
                    DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC)
          (fun m -> ASSUME_TAC m THEN
                    S2N_MP_APART_BLOCK_TAC
                      `MEM (iodata:int64,val(iosz:int32))
                           ((live:H->(int64#num)list) h)` THEN
                    CONJ_TAC THEN S2N_MP_NOV_TAC) th
      else NO_TAC);
    ALL_TAC];;

let S2N_MP_HIO_APART2_TAC =
  S2N_MP_HIOBLOB_FACT_TAC THEN
  W(fun (asl,_) ->
    if exists (fun (_,th) -> concl th = s2n_mp_hio_e_tm) asl then ALL_TAC
    else S2N_MP_HIO_APART2_BODY);;

(* the window of the heap preservation for the blob of handshake.io *)

let S2N_MP_HIOBLOB_LIVE_TAC =
  REWRITE_TAC[GSYM EX_MEM] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `val(iosz:int32) = 0 \/
                  MEM (iodata:int64,val(iosz:int32))
                      ((live:H->(int64#num)list) h)`
    then DISJ_CASES_THEN2
      (fun z -> ASSUME_TAC z THEN EXISTS_TAC `(conn:int64,4280)` THEN
                ASM_REWRITE_TAC[CONTAINED; LT] THEN
                FIRST_ASSUM ACCEPT_TAC)
      (fun m -> EXISTS_TAC `(iodata:int64,val(iosz:int32))` THEN
                ASM_REWRITE_TAC[CONTAINED_REFL]) th
    else NO_TAC);;

let S2N_MP_HIOBLOB_WIN_TAC = DISJ2_TAC THEN S2N_MP_HIOBLOB_LIVE_TAC;;

let S2N_MP_EXIT_WIN_TAC =
  FIRST [S2N_MP_INBLOB_WIN_TAC; S2N_MP_HIOBLOB_WIN_TAC];;

(* the blob of handshake.io is inside the regions of the allocator *)

let S2N_MP_HIOBLOB_REGION_TAC =
  W(fun (asl,w) ->
    let thms = map snd asl in
    let asm p = find (fun th -> p (concl th)) thms in
    let am = asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr0 = asm (fun c ->
      match strip_comb c with
        v,[_;Var("s0",_)] -> v = hr | _ -> false) in
    let h = hd(snd(strip_comb(concl hr0))) in
    let ex_conn = asm (fun c ->
      c = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                          `contained (conn:int64,4280)`),regions)) in
    SUBGOAL_THEN `EX (contained (iodata:int64,val(iosz:int32)))
                     ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
     [S2N_MP_HIOBLOB_LIVE_TAC; ALL_TAC] THEN
    W(fun (asl,_) ->
      let hl = s2n_mp_asm asl `EX (contained (iodata:int64,val(iosz:int32)))
                                  ((live:H->(int64#num)list) h)` in
      ASSUME_TAC(MP (ISPECL [regions;align;hr;live;alloc;free;h;
                             `s0:armstate`; `iodata:int64`;
                             `val(iosz:int32)`] S2N_MP_LIVE_CONT_REGION)
                    (CONJ am (CONJ hr0 hl)))));;

(* the frame of the exits with the regions that the callees write, as the    *)
(* explicit leaves, to be subsumed by the frame of the statement             *)

let s2n_mp_exit_w1 =
 `[word_sub stackpointer (word (sk + 130720)),sk + 130720; tlsb:int64,36;
   conn:int64,4280; idata:int64,val(ihwm:int32);
   iodata:int64,val(iosz:int32)]`;;

let S2N_MP_COARSE_FRAME_TAC se =
  W(fun (asl,w) ->
    let fr = snd(find (fun (_,th) ->
      maychange_term (concl th) && rand (concl th) = se &&
      has_const_named "MAP" (concl th)) asl) in
    ASSUME_TAC (BETA_RULE(PURE_REWRITE_RULE[MAP] fr)));;

let S2N_MP_DROP_COARSE_TAC se =
  W(fun (asl,w) ->
    let fr = snd(find (fun (_,th) ->
      maychange_term (concl th) && rand (concl th) = se &&
      has_const_named "MAP" (concl th)) asl) in
    let coarse = concl(BETA_RULE(PURE_REWRITE_RULE[MAP] fr)) in
    FIRST_X_ASSUM(fun th -> if concl th = coarse then ALL_TAC else NO_TAC));;

(* the whole closing of an exit that leaves u = hb ++ d in handshake.io:     *)
(* dtm is d, hio_tac se gives the facts about handshake.io at se, from the   *)
(* callees' posts (cursors 0, |u|, |u| and the bytes u), and the goal is the *)
(* state before the final state of the ensures                               *)

let S2N_MP_EXIT_TAC (hio_tac:term->tactic) =
  S2N_MP_STACK_CANON_FROM "s0" THEN
  S2N_MP_HIOBLOB_FACT_TAC THEN S2N_MP_TAIL_REGIONS_TAC THEN
  S2N_MP_HIOBLOB_REGION_TAC THEN
  W(fun (asl,w) ->
    let se = rand w in
    S2N_MP_FRAME_FACT_TO_TAC s2n_mp_exit_w1 se THEN
    S2N_MP_COARSE_FRAME_TAC se THEN S2N_MP_FINAL_TAC THEN
    S2N_MP_DROP_COARSE_TAC se THEN
    SUBGOAL_THEN (s2n_mp_at se `(heap_repr:H->armstate->bool) h s9`)
      ASSUME_TAC THENL
     [S2N_MP_HEAP_KEEP_W S2N_MP_EXIT_WIN_TAC; ALL_TAC] THEN
    S2N_MP_HIO_APART2_TAC THEN hio_tac se THEN
    S2N_MP_WBUF_FRAME_TAC se THEN S2N_MP_OK_ABS_TAC THEN
    S2N_MP_AFTER_TAC se THEN
    S2N_MP_OK_HEAD_TAC se THEN S2N_MP_OK_POST_TAC se);;

(* the side goal of the copy of nothing: the bytes read are those of d,
   which *)
(* is empty *)

let S2N_MP_T1A_SIDE_TAC =
  SUBGOAL_THEN `LENGTH (d:byte list) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word_sub (iwc:int32) (irc:int32)) =
                     val iwc - val irc`
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `word_sub (iwc:int32) (irc:int32) = word 0`
      then REWRITE_TAC[th; VAL_WORD_0] else NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH (d:byte list) = 0`
    then ASSUME_TAC(REWRITE_RULE[LENGTH_EQ_NIL] th) else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `d:byte list = []` then REWRITE_TAC[th] else NO_TAC) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL; num_of_bytelist];;

let S2N_MP_CP_T1A' k =
  S2N_MP_CP_T1A k THENL [S2N_MP_T1A_SIDE_TAC; ALL_TAC];;

let S2N_MP_SUBS_CPA' =
  S2N_MP_SUBS_PH_OK @ [layout "s2n_stuffer_copy", S2N_MP_CP_T1A'];;

let S2N_MP_SUBS_T1A' =
  S2N_MP_SUBS_CPA' @
  [layout "s2n_stuffer_reread", S2N_MP_RR;
   layout "s2n_record_wipe", S2N_MP_RW];;

(* the facts about handshake.io at the end of the path T1a (the copy of      *)
(* nothing and the reread): the cursors 0, |hb|, |hb| and the bytes hb       *)

let S2N_MP_T1A_HIO_TAC se =
  S2N_MP_FRAME_FACT_TO_TAC s2n_mp_tail_w1 se THEN
  S2N_MP_HIO_S0_TAC THEN S2N_MP_HIO_BYTES_TAC se THEN
  W(fun (asl,w) ->
    let get tm = s2n_mp_asm asl tm in
    let len_d = TRANS(TRANS
          (get `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`)
          (SYM(get `val(word_sub (iwc:int32) (irc:int32)) =
                    val iwc - val irc`)))
          (AP_TERM `val:int32->num`
             (get `word_sub (iwc:int32) (irc:int32) = word 0`)) in
    let d_nil = REWRITE_RULE[VAL_WORD_0; LENGTH_EQ_NIL] len_d in
    let lenf = get `LENGTH (hb:byte list) = val(iowc:int32)` in
    let wc = get (mk_eq(s2n_mp_at se `read (memory :> bytes32 (word_add conn
      (word 1900))) s9`,
                        `word_add (iowc:int32) (word 0)`)) in
    let hw = get (mk_eq(s2n_mp_at se `read (memory :> bytes32 (word_add conn
      (word 1904))) s9`,
                        `(if val(word_add (iowc:int32) (word 0)) <= val iowc
                          then iohwm else word_add iowc (word 0)):int32`)) in
    let iohwm_eq = REWRITE_RULE[VAL_EQ] (get `val(iohwm:int32) =
      val(iowc:int32)`) in
    let h2 = REWRITE_RULE[WORD_ADD_0; d_nil; APPEND_NIL; lenf; WORD_VAL] wc in
    let h3 = REWRITE_RULE[WORD_ADD_0; LE_REFL; COND_CLAUSES; iohwm_eq;
                          d_nil; APPEND_NIL; lenf; WORD_VAL] hw in
    ASSUME_TAC d_nil THEN ASSUME_TAC h2 THEN ASSUME_TAC h3 THEN
    SUBGOAL_THEN `tls_hs_incomplete (APPEND (hb:byte list) d)` ASSUME_TAC THENL
     [REWRITE_TAC[d_nil; APPEND_NIL] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    (* the facts in the form of s2n_mp_after for u = hb ++ d *)
    SUBGOAL_THEN (s2n_mp_at se `read (memory :> bytes32 (word_add conn
         (word 1900))) s9 = word (LENGTH (APPEND (hb:byte list) d))`)
      ASSUME_TAC THENL
     [REWRITE_TAC[d_nil; APPEND_NIL; lenf; WORD_VAL] THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (s2n_mp_at se `read (memory :> bytes32 (word_add conn
         (word 1904))) s9 = word (LENGTH (APPEND (hb:byte list) d))`)
      ASSUME_TAC THENL
     [REWRITE_TAC[d_nil; APPEND_NIL; lenf; WORD_VAL] THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (s2n_mp_at se `read (memory :> bytelist (iodata:int64,
         LENGTH (APPEND (hb:byte list) d))) s9 = APPEND hb d`)
      ASSUME_TAC THENL
     [REWRITE_TAC[d_nil; APPEND_NIL; lenf] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The exit INC: the copy of the bytes d behind a message hb of known length *)
(* leaves the message incomplete: reread, wipe, return. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_TLSN_BOUND = prove
 (`!x1 x2 x3:byte. tls_num [x1;x2;x3] < 2 EXP 24`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `[x1:byte;x2;x3]` TLS_NUM_BOUND) THEN
  REWRITE_TAC[LENGTH; ARITH]);;

let S2N_MP_COMPLETE_WORD = prove
 (`!(iowc:int32) (av:int32) (n:num).
     val iowc + val av = 4 + n /\ n < 2 EXP 24 /\ 4 <= val iowc /\
     val iowc + val av < 2 EXP 32
     ==> word_sub (word_add iowc av) (word 4) = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  MP_TAC(ISPECL [`iowc:int32`; `av:int32`] S2N_MP_VAL_ADD32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`word_add (iowc:int32) av`; `word 4:int32`]
              S2N_MP_VAL_SUB32) THEN
  REWRITE_TAC[S2N_MP_VAL_WORD4] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPEC `n:num` S2N_MP_VAL_WORD32) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* hb ++ d is incomplete: its length is at most the message length plus 4    *)
(* (the class X9 is excluded) and not equal (the test of the code)           *)

let S2N_MP_INC_INCOMPLETE_TAC =
  W(fun (asl,w) ->
    let get tm = s2n_mp_asm asl tm in
    let el4 = MP (SPECL [`hb:byte list`; `d:byte list`] S2N_MP_EL_APPEND4)
                 (get `4 <= LENGTH (hb:byte list)`) in
    let els = CONJUNCTS el4 in
    let f1 = REWRITE_RULE els
      (get `LENGTH (APPEND (hb:byte list) d) <=
            4 + tls_num [EL 1 (APPEND hb d); EL 2 (APPEND hb d);
                         EL 3 (APPEND hb d)]`) in
    let cmp = get `~(word_sub (word_add (iowc:int32)
                        (word_sub (iwc:int32) (irc:int32))) (word 4) =
                    word(tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]))` in
    let lenhb = get `LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`
      in
    let iorc0 = get `val(iorc:int32) = 0` in
    let lend = get `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)` in
    let vsub = get `val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`
      in
    let room = get `~(val(iosz:int32) < val(iowc:int32) + val(word_sub
      (iwc:int32) (irc:int32)))` in
    let len4 = get `4 <= LENGTH (hb:byte list)` in
    SUBGOAL_THEN `tls_hs_incomplete (APPEND (hb:byte list) d)` ASSUME_TAC THENL
     [REWRITE_TAC[tls_hs_incomplete] THEN DISJ2_TAC THEN
      REWRITE_TAC els THEN
      SUBGOAL_THEN `LENGTH (APPEND (hb:byte list) d) = LENGTH hb + LENGTH d`
        ASSUME_TAC THENL [REWRITE_TAC[LENGTH_APPEND]; ALL_TAC] THEN
      MP_TAC (ISPEC `iosz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      DISCH_TAC THEN
      MP_TAC f1 THEN
      SUBGOAL_THEN `~(LENGTH (APPEND (hb:byte list) d) =
                      4 + tls_num [EL 1 hb; EL 2 hb; EL 3 hb])` MP_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`iowc:int32`; `word_sub (iwc:int32) (irc:int32)`;
                       `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`]
                      S2N_MP_COMPLETE_WORD) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [MAP_EVERY MP_TAC [lenhb; iorc0; lend; vsub] THEN
            FIRST_ASSUM(fun th ->
              if concl th = `LENGTH (APPEND (hb:byte list) d) = LENGTH hb +
                LENGTH d`
              then MP_TAC th else NO_TAC) THEN
            FIRST_ASSUM(fun th ->
              if concl th = `LENGTH (APPEND (hb:byte list) d) =
                            4 + tls_num [EL 1 hb; EL 2 hb; EL 3 hb]`
              then MP_TAC th else NO_TAC) THEN
            ARITH_TAC;
            REWRITE_TAC[S2N_MP_TLSN_BOUND];
            MAP_EVERY MP_TAC [lenhb; iorc0; len4] THEN ARITH_TAC;
            MAP_EVERY MP_TAC [room] THEN
            FIRST_ASSUM(fun th ->
              if concl th = `val(iosz:int32) < 2 EXP 32` then MP_TAC th
              else NO_TAC) THEN ARITH_TAC];
          ALL_TAC] THEN
        DISCH_THEN(fun wth -> MP_TAC cmp THEN REWRITE_TAC[wth]);
        ALL_TAC] THEN
      ARITH_TAC;
      ALL_TAC]);;

(* the facts about handshake.io at the end state se of the path INC (the     *)
(* copy of d behind hb, the reread and the wipe): the cursors 0, |u|, |u|    *)
(* and the bytes u = hb ++ d, in the form of s2n_mp_after *)

let S2N_MP_INC_HIO_TAC se =
  let at = s2n_mp_at se in
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let iorc0 = get `val(iorc:int32) = 0` in
    let lenhb = REWRITE_RULE[iorc0; SUB_0]
      (get `LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`) in
    let vsub = get `val(word_sub (iwc:int32) (irc:int32)) =
                    val iwc - val irc` in
    let lend' = TRANS (get `LENGTH (d:byte list) = val(iwc:int32) -
                            val(irc:int32)`) (SYM vsub) in
    SUBGOAL_THEN `word(LENGTH (APPEND (hb:byte list) d)) =
                  word_add (iowc:int32) (word_sub (iwc:int32) (irc:int32))`
      ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND; lenhb; lend'; WORD_ADD; WORD_VAL]; ALL_TAC])
       THEN
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let room = get `~(val(iosz:int32) < val(iowc:int32) +
                      val(word_sub (iwc:int32) (irc:int32)))` in
    let vb = REWRITE_RULE[DIMINDEX_32] (ISPEC `iosz:int32` VAL_BOUND) in
    let nz = REWRITE_RULE[GSYM VAL_EQ_0]
               (get `~(word_sub (iwc:int32) (irc:int32) = word 0)`) in
    SUBGOAL_THEN `val(word_add (iowc:int32) (word_sub (iwc:int32) (irc:int32)))
      =
                  val iowc + val(word_sub iwc irc)` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_MP_VAL_ADD32 THEN MP_TAC room THEN MP_TAC vb THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(word_add (iowc:int32) (word_sub (iwc:int32)
                        (irc:int32))) <= val iowc)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `val(word_add (iowc:int32) (word_sub (iwc:int32)
                          (irc:int32))) = val iowc + val(word_sub iwc irc)`
        then REWRITE_TAC[th] else NO_TAC) THEN
      MP_TAC nz THEN ARITH_TAC;
      ALL_TAC]) THEN
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let wlen = get `word(LENGTH (APPEND (hb:byte list) d)) =
                    word_add (iowc:int32) (word_sub (iwc:int32) (irc:int32))`
                      in
    let nle = get `~(val(word_add (iowc:int32) (word_sub (iwc:int32)
                        (irc:int32))) <= val iowc)` in
    let wc = get (at `read (memory :> bytes32 (word_add conn (word 1900))) s9 =
                      word_add (iowc:int32) (word_sub (iwc:int32)
                        (irc:int32))`) in
    let hw = get (at `read (memory :> bytes32 (word_add conn (word 1904))) s9 =
                      (if val(word_add (iowc:int32) (word_sub (iwc:int32)
                               (irc:int32))) <= val iowc
                       then iohwm else word_add iowc (word_sub iwc
                         irc)):int32`) in
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1900))) s9 =
                      word(LENGTH (APPEND (hb:byte list) d))`) ASSUME_TAC THENL
     [REWRITE_TAC[wlen] THEN ACCEPT_TAC wc; ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1904))) s9 =
                      word(LENGTH (APPEND (hb:byte list) d))`) ASSUME_TAC THENL
     [REWRITE_TAC[wlen] THEN MP_TAC hw THEN REWRITE_TAC[nle; COND_CLAUSES];
      ALL_TAC]) THEN
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let irc0 = get `val(irc:int32) = 0` in
    let lend0 = REWRITE_RULE[irc0]
      (get `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`) in
    let xd = get `xd = num_of_bytelist (d:byte list)` in
    let hb_bytes = get (at `read (memory :> bytelist (word_add (iodata:int64)
                         (word 0),val(iowc:int32) - 0)) s9 = hb`) in
    let d_bytes = get (at `read (memory :> bytes (word_add (iodata:int64)
                         (word(val(iowc:int32))),val(iwc:int32) - 0)) s9 =
                         num_of_bytelist d`) in
    SUBGOAL_THEN (at `read (memory :> bytelist (iodata:int64,
                         LENGTH (APPEND (hb:byte list) d))) s9 = APPEND hb d`)
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`iodata:int64`; `iowc:int32`; `hb:byte list`;
                     `d:byte list`; se; `xd:num`] S2N_MP_HIO_CONTENT) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ACCEPT_TAC hb_bytes;
          ACCEPT_TAC xd;
          REWRITE_TAC[lend0; xd] THEN ACCEPT_TAC d_bytes];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The paths of the incomplete header (T2): the header is not complete in    *)
(* handshake.io (at most 3 bytes), the bytes that it lacks are copied from   *)
(* `in` (T2b: when `in` has them), or all of `in` (T2a: the header stays     *)
(* incomplete).                                                              *)
(* ------------------------------------------------------------------------- *)

(* the lengths of hb and d, the bytes of d as a number, the lack of the      *)
(* header *)

let S2N_MP_T2_PRE_TAC =
  S2N_MP_HB_LEN_TAC THEN
  FIRST_ASSUM(fun th0 ->
    if concl th0 = `val(iorc:int32) = 0` then
      RULE_ASSUM_TAC(fun th ->
        if (try is_eq(concl th) &&
                free_in `word_add (iodata:int64) (word(val(iorc:int32)))`
                        (lhand(concl th)) &&
                has_const_named "bytelist" (concl th)
            with Failure _ -> false)
        then REWRITE_RULE[th0] th else th)
    else NO_TAC) THEN
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    SUBGOAL_THEN `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`
     ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_add (idata:int64) (word(val(irc:int32)))`;
                    `val(iwc:int32) - val(irc:int32)`; s]
                   S2N_MP_LENGTH_BYTELIST) THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  SUBGOAL_THEN `val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_VAL_SUB32 THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_MP_XD_TAC THEN
  SUBGOAL_THEN `val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`word 4:int32`; `iowc:int32`] S2N_MP_VAL_SUB32) THEN
    REWRITE_TAC[S2N_MP_VAL_WORD4] THEN
    ANTS_TAC THENL [S2N_MP_ARITH_WITH [`~(3 < val(iowc:int32))`];
                    DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  S2N_MP_APART_TAC;;

(* the test of the code: the bytes of `in` are at least those that the *)
(* header lacks *)

let S2N_MP_T2_SPLIT_TAC =
  ASM_CASES_TAC `4 - val(iowc:int32) <= val(iwc:int32) - 0` THENL
   [S2N_PC_TAC[NOCARRY_WORD_SUB; WORD_ZX_ZX_32_64];
    S2N_PC_TAC[NOCARRY_WORD_SUB; WORD_ZX_ZX_32_64]];;

(* T2a: the bytes of `in` are fewer than those that the header lacks: the   *)
(* facts for the call of the copy of all of `in` (at the state of its entry) *)

let S2N_MP_T2A_CPFACTS_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,s),
                        `word_sub (iwc:int32) (irc:int32)`)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
      ALL_TAC]) THEN
  SUBGOAL_THEN `~(word_add (conn:int64) (word 1712) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_NONNULL_OFF THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (conn:int64) (word 1872) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_NONNULL_OFF THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(iowc:int32) <= val(iosz:int32)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(iowc:int32) + val(iwc:int32) <= val(iosz:int32)`
    ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(irc:int32) = 0`;
       `~(4 - val(iowc:int32) <= val(iwc:int32) - 0)`;
       `17413 <= val(iosz:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(idata:int64) + val(iwc:int32) <= 2 EXP 64` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(idata:int64) + val(isize:int32) < 2 EXP 64`;
       `val(iwc:int32) <= val(ihwm:int32)`;
       `val(ihwm:int32) <= val(isize:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iwc:int32) < val(irc:int32) + val(word_sub iwc irc))`
   ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`;
       `val(irc:int32) <= val(iwc:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iosz:int32) < val(iowc:int32) +
                  val(word_sub (iwc:int32) irc))` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`;
       `val(iowc:int32) + val(iwc:int32) <= val(iosz:int32)`;
       `val(irc:int32) = 0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(~(word_sub (iwc:int32) (irc:int32) = word 0) /\
                  (idata:int64) = word 0)` ASSUME_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `isize:int32 = word 0` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `(idata:int64) = word 0 ==> (isize:int32) = word 0`
        then MATCH_MP_TAC th else NO_TAC) THEN
      FIRST_ASSUM(fun th ->
        if concl th = `(idata:int64) = word 0` then ACCEPT_TAC th
        else NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN `val(isize:int32) = 0` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `(isize:int32) = word 0` then
          REWRITE_TAC[th; VAL_WORD_0]
        else NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN `val(iwc:int32) = 0 /\ val(irc:int32) = 0` MP_TAC THENL
     [S2N_MP_ARITH_WITH
        [`val(isize:int32) = 0`; `val(ihwm:int32) <= val(isize:int32)`;
         `val(iwc:int32) <= val(ihwm:int32)`;
         `val(irc:int32) <= val(iwc:int32)`];
      ALL_TAC] THEN
    REWRITE_TAC[VAL_EQ_0] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_neg(concl th) && is_eq(dest_neg(concl th)) &&
         (try lhand(dest_neg(concl th)) = `word_sub (iwc:int32) (irc:int32)`
          with Failure _ -> false)
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL];
    ALL_TAC];;

(* hb ++ d is shorter than a header, so it is incomplete *)

let S2N_MP_T2A_INCOMPLETE_TAC =
  SUBGOAL_THEN `tls_hs_incomplete (APPEND (hb:byte list) d)` ASSUME_TAC THENL
   [REWRITE_TAC[tls_hs_incomplete; LENGTH_APPEND] THEN DISJ1_TAC THEN
    S2N_MP_ARITH_WITH
      [`LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`;
       `val(iorc:int32) = 0`;
       `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`;
       `val(irc:int32) = 0`;
       `~(4 - val(iowc:int32) <= val(iwc:int32) - 0)`];
    ALL_TAC];;

(* T2a with nothing in `in` (d = []): the copy of nothing, the wipe, the *)
(* return: as T1a *)

let S2N_MP_T2A0_TAC =
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPA') [layout "s2n_record_wipe"] THEN
  S2N_MP_RW_FACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [] THEN
  S2N_MP_EXIT_TAC S2N_MP_T1A_HIO_TAC;;

(* T2a with bytes in `in` (d not empty): the copy of d, the wipe, the
   return: *)
(* as INC (the message is incomplete: shorter than a header) *)

let S2N_MP_T2A1_TAC =
  S2N_MP_HIO_APART2_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPB) [layout "s2n_record_wipe"] THEN
  S2N_MP_RW_FACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [] THEN
  S2N_MP_EXIT_TAC S2N_MP_INC_HIO_TAC;;
