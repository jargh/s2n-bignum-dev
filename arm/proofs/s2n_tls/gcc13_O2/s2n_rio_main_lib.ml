(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* TOOLS OF THE PROOFS OF s2n_handshake_read_io AND OF ITS TAIL FOR          *)
(* HANDSHAKE RECORDS: the sequencing at labels, the frames of the stack, the *)
(* carrying of an invariant through a segment by its blindness lemma, the    *)
(* facts of s2n_rio_rdok that the code needs as plain facts of the memory,   *)
(* the dispatch on the type of the record and the proved trial exit.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* The code, the goal stack and the tactics of the frames.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_read_io"; "plt_tls_get_addr"];;

let s2n_rio_ee tac = ignore(refine(by tac));;
let s2n_rio_top_gl () =
  match !current_goalstack with
    (_,g::_,_)::_ -> g
  | _ -> failwith "s2n_rio_top_gl";;
let s2n_rio_top_asl () = fst(s2n_rio_top_gl ());;

(* ------------------------------------------------------------------------- *)
(* The sequencing, the frames and the carrying of the invariants.            *)
(* ------------------------------------------------------------------------- *)

(* helpers of the main proof (dev) *)
let S2N_RIO_SEQ_TAC n q =
  W(fun (asl,w) ->
    let c = rand w in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE c in
    MATCH_MP_TAC S2N_RIO_SEQ_PTH THEN MAP_EVERY EXISTS_TAC [n;q] THEN
    BETA_TAC THEN CONJ_TAC THENL [ACCEPT_TAC idem; ALL_TAC]);;

(* sequencing at an intermediate assertion that is a whole state description *)
let S2N_RIO_SEQ2_TAC (mid:term) =
  W(fun (asl,w) ->
    let c = rand w in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE c in
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC mid THEN
    CONJ_TAC THENL [ACCEPT_TAC idem; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* ALLOC_CONTAINED_TAC with the addresses below the stack pointer of the     *)
(* function (the frame of the function itself): a = sp + d for d of either   *)
(* sign, in the window word_sub sp (word(sk + c)).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_CONTAINED_TAC =
  let plus = `(+):num->num->num` in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t =
          if a = b then `0` else
          match a with
            Comb(Comb(Const("word_add",_),b'),Comb(Const("word",_),j))
              when b' = b -> j
          | _ ->
            let sp,wsk = (match b with
                Comb(Comb(Const("word_sub",_),sp),wsk) -> sp,wsk
              | _ -> failwith "S2N_RIO_CONTAINED_TAC: window") in
            let sk = rand wsk in
            let rec offset a =
              if a = sp then 0 else
              match a with
                Comb(Comb(Const("word_add",_),a'),Comb(Const("word",_),j))
                  when is_numeral j -> offset a' + dest_small_numeral j
              | Comb(Comb(Const("word_sub",_),a'),Comb(Const("word",_),j))
                  when is_numeral j -> offset a' - dest_small_numeral j
              | _ -> failwith "S2N_RIO_CONTAINED_TAC: address" in
            (match a with
               _ when a = sp -> sk
             | Comb(Comb(Const("word_sub",_),
                         Comb(Comb(Const("word_add",_),sp'),
                              Comb(Const("word",_),j))),wsk')
                 when sp' = sp && wsk' = wsk -> j
             | _ ->
               let d = offset a in
               (match sk with
                  Comb(Comb(Const("+",_),skv),c) when is_numeral c ->
                    let e = dest_small_numeral c + d in
                    if e < 0 then failwith "S2N_RIO_CONTAINED_TAC: below"
                    else mk_binop plus skv (mk_small_numeral e)
                | _ ->
                    if is_numeral sk && dest_small_numeral sk + d >= 0
                    then mk_small_numeral (dest_small_numeral sk + d)
                    else failwith "S2N_RIO_CONTAINED_TAC: window size")) in
        let nty = hd(snd(dest_type(type_of a))) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(mk_const("word",[nty,`:N`]),t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [nty,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_RIO_CONTAINED_TAC");;

let S2N_RIO_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_RIO_CONTAINED_TAC) in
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

let S2N_RIO_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RIO_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RIO_MONOTONE_TAC idem_th =
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_RIO_ALLOC_SUBSUMED_TAC idem_th]);;

let S2N_RIO_SUBSUMED_TAC =
  CONV_TAC(LAND_CONV(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID])) THEN
  W(fun (asl,w) -> S2N_RIO_ALLOC_SUBSUMED_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rand
    w)));;

(* the frame goal C s s' from the frame assumption between s and s' *)
let S2N_RIO_FRAME_TAC =
  REWRITE_TAC[GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    S2N_RIO_MONOTONE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator w))));;

(* the hypotheses of the statement among the assumptions *)
let s2n_rio_h0 asl = snd(find (fun (_,th) -> concl th = s2n_rio_hyps) asl);;

let S2N_RIO_INST th extras asl =
  MP (SPECL (s2n_rio_vars @ extras) th) (s2n_rio_h0 asl);;

let s2n_rio_j1_conjs = conjuncts s2n_rio_j_head;;

let s2n_rio_c_stk =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; SP]
      ,,
    MAYCHANGE [memory :> bytes(word_sub stackpointer (word (sk + 130832)),sk +
      130832)] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) ([]:(int64#num)list))`;;

let s2n_rio_c_low = parse_term
 "(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; \
      SP] ,,
    MAYCHANGE [memory :> bytes(word_sub stackpointer (word (sk + 130832)),sk \
      + 130720)] ,,
    MAYCHANGE (MAP (\\r. memory :> bytes r) ([]:(int64#num)list)))";;

(* STRIP_TAC without the case splits of disjunctions (the posts have them) *)
let S2N_RIO_CONJS_TAC =
  DISCH_THEN(fun th ->
    let rec conjs th =
      (try let (a,b) = CONJ_PAIR th in conjs a @ conjs b
       with Failure _ -> [th]) in
    MAP_EVERY ASSUME_TAC (conjs th));;

let S2N_RIO_INV_TAC (jcs:term list) (extra:term list) (blind:goal -> thm)
  (dtac:tactic) : tactic =
  fun (asl,w as g) ->
    let _,args = strip_comb w in
    let p = el 1 args and q = el 2 args in
    let sv,pb = dest_abs p and _,qb = dest_abs q in
    let rest b = list_mk_conj (filter (fun t -> not (mem t jcs)) (conjuncts b))
      in
    let jj = list_mk_conj jcs in
    let pnew = mk_abs(sv,mk_conj(mk_conj(rest pb,list_mk_conj extra),jj))
    and qnew = mk_abs(sv,mk_conj(rest qb,jj)) in
    (MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
     EXISTS_TAC pnew THEN EXISTS_TAC qnew THEN
     REPEAT CONJ_TAC THENL
      [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN S2N_RIO_CONJS_TAC THEN
       REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; dtac];
       X_GEN_TAC `s:armstate` THEN BETA_TAC THEN S2N_RIO_CONJS_TAC THEN
       REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
        [MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
         STRIP_TAC THEN (fun g' -> MATCH_MP_TAC(blind g') g') THEN
         ASM_REWRITE_TAC[CONTAINED_REFL];
         ALL_TAC]]) g;;

let S2N_RIO_ENV1_TAC =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_srv_env_hyp" (concl th) &&
       not(is_conj (concl th)) then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

let S2N_RIO_ENV2_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `P:tls_prims`
    then SUBST_ALL_TAC th else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the head invariant and rdok.                                 *)
(* ------------------------------------------------------------------------- *)

(* the abstract part of the head invariant (the pure facts of the ghost
   state) *)
let S2N_RIO_HEAD_ABS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> tls_inv_abs P cfg g /\ tls_head_ok P cfg g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_head; s2n_drv_inv; s2n_drv_core] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the facts about the ghost state that the tails need, as one atom (so that *)
(* the rewriting with the assumptions does not use the equation)             *)
let s2n_rio_pf = new_definition
 `s2n_rio_pf (P:tls_prims) (cfg:tls_cfg) (g:tls_ghost) <=>
    tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ tls_srv_reads P cfg g /\
    tls_g_S g = tls_g_wire P g`;;

(* ---- the facts of rdok that the S branch needs ---- *)
let S2N_RIO_ENV_GOT_CLOCK = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_clock_gettime))) s =
         imp "clock_gettime"`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xff6d0]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

let S2N_RIO_RDOK_FACTS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) stackpointer g
    (ty:byte) (d:byte list) (p:bool) (k:num) (hb:byte list) (h':H) s.
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr
       live stackpointer g ty d p k hb h' s
     ==> heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
         MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s,
              s2n_config_size) (live h') /\
         read (memory :> bytes64 (word_add (read (memory :> bytes64
           (word_add conn (word s2n_connection__config))) s)
           (word s2n_config__on_timing_checkpoint_cb))) s = word 0 /\
         read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
           s = word 0 /\
         read (memory :> bytes64(word(pc + got_clock_gettime))) s =
         imp "clock_gettime" /\
         read (memory :> bytes32 (word_sub stackpointer (word 36))) s =
         word 0 /\
         read (memory :> bytes8 (word_sub stackpointer (word 37))) s = ty`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_rdok; s2n_rio_recm; s2n_drv_mem_mid; s2n_cfg_ok;
              s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_srv_env" (concl th) && not(is_conj (concl th))
    then STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th) THEN
         ASSUME_TAC(MATCH_MP S2N_RIO_ENV_GOT_CLOCK th)
    else NO_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_RIO_RDOK_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
    (cipv:num->int64->C option) kv P cfg fair_r fair_w conn recvf sendf rctx
    sctx io iol inpf outpf stackpointer g (ty:byte) (d:byte list) (p:bool)
    (k:num) (hb:byte list) (h':H) s (y:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr
       live stackpointer g ty d p k hb h' s /\
     ALL (nonoverlapping y) regions
     ==> nonoverlapping (conn,s2n_connection_size) y /\
         nonoverlapping (read (memory :> bytes64
           (word_add conn (word s2n_connection__config))) s,
           s2n_config_size) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_rio_rdok" (concl th) && not(is_conj (concl th))
    then STRIP_ASSUME_TAC(MATCH_MP S2N_RIO_RDOK_FACTS th) else NO_TAC) THEN
  CONJ_TAC THEN MATCH_MP_TAC S2N_RIO_LIVE_APART THEN
  MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h':H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[]);;

(* The unclaimed continuation of the trial decryption of early data: the    *)
(* code at +564 is the first that only that error executes (a site of       *)
(* s2n_drv_ufail_sites), with the error code in X0 and in the TLS block.    *)

let S2N_RIO_UFAIL_TRIAL = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf
    outpf (heap_repr:H->armstate->bool) (live:H->(int64#num)list) g
    (g':tls_ghost) (h':H) s.
     read PC s = word (pc + 431860) /\ read X0 s = word 335544399 /\
     read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
     word 335544399 /\
     s2n_rio_rdf pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf outpf
       heap_repr live g g' h' s
     ==> s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_rdf; s2n_drv_ufail; s2n_drv_ufail_sites; MEM] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `word 201326592:int32`
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    CONJ_TAC THENL
     [EXISTS_TAC `431296 + 564` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [DISJ2_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the parts of the proof.                                    *)
(* ------------------------------------------------------------------------- *)

(* the facts about the ghost state that the tails need: assumptions of the  *)
(* whole proof (the case where the precondition is impossible is closed)   *)
let S2N_RIO_ENSURES_FALSE_PRE = prove
 (`!Q C. ensures arm (\s:armstate. F) Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN BETA_TAC THEN
  REWRITE_TAC[]);;

let s2n_rio_pure = `s2n_rio_pf P cfg g`;;

(* carry the head invariant *)
let blind_head (asl,w) =
  S2N_RIO_INST S2N_RIO_BLIND_HEAD [`word_sub stackpointer (word (sk +
    130832)):int64`; `sk + 130832`; `s:armstate`; `s':armstate`] asl;;

let S2N_RIO_FROM_LEMMA th =
  MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let s2n_rio_head_apart_th =
  SPECL [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
         `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
           `free:H->int64->H`;
         `pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
           `pkv:num->int64->num option`;
         `ka:int64`; `kl:num`; `mds:num->int64`;
         `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
         `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C
           option`;
         `kv:num->int64->kex_obj option`; `P:tls_prims`; `cfg:tls_cfg`;
           `conn:int64`;
         `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`; `io:int64`;
           `iol:num`;
         `inpf:num->byte list`; `outpf:num->byte list`; `h:H`; `g:tls_ghost`;
           `s:armstate`;
         `(word_sub stackpointer (word (sk + 130832)):int64),sk + 130832`]
           S2N_RIO_HEAD_APART;;

let S2N_RIO_STACK_EQS =
  map (fun k ->
    let a = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `word_sub stackpointer (word 112):int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
    let b =
      mk_comb(mk_comb(`word_sub:int64->int64->int64`,`stackpointer:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral(112 - k))) in
    prove(mk_eq(a,b),CONV_TAC WORD_RULE)) [8;16;24;75;76];;

let S2N_RIO_STACK_NORM_TAC = RULE_ASSUM_TAC(REWRITE_RULE S2N_RIO_STACK_EQS);;

(* the stack facts of the epilogue loads: the address as the loads compute
   it *)
let S2N_RIO_STACK_DENORM_TAC =
  let k104 = `word_sub stackpointer (word 104):int64`
  and k96 = `word_sub stackpointer (word 96):int64`
  and k88 = `word_sub stackpointer (word 88):int64` in
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
       let c = concl th in
       if not (can (find_term (fun t -> t = k104 || t = k96 || t = k88)) c)
       then failwith "skip"
       else REWRITE_RULE (map SYM S2N_RIO_STACK_EQS) th) asl in
    MAP_EVERY ASSUME_TAC ths);;

let s2n_rv n = find (fun v -> fst(dest_var v) = n) s2n_rio_vars;;

let blind_rdf (asl,w) =
  S2N_RIO_INST S2N_RIO_BLIND_RDF [`g':tls_ghost`; `h':H`; `word_sub
    stackpointer (word (sk + 130832)):int64`; `sk + 130832`; `s:armstate`;
    `s':armstate`] asl;;

let blind_rec (asl,w) =
  S2N_RIO_INST S2N_RIO_BLIND_REC [`ty:byte`; `d:byte list`; `p:bool`; `k:num`;
    `hb:byte list`; `h':H`; `word_sub stackpointer (word (sk + 130832)):int64`;
    `sk + 130720`; `s:armstate`; `s':armstate`] asl;;

let s2n_rio_rdok_apart_th y =
  SPECL [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
         `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
           `free:H->int64->H`;
         `pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
           `pkv:num->int64->num option`;
         `ka:int64`; `kl:num`; `mds:num->int64`;
         `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
         `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C
           option`;
         `kv:num->int64->kex_obj option`; `P:tls_prims`; `cfg:tls_cfg`;
           `fair_r:bool`; `fair_w:bool`; `conn:int64`;
         `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`; `io:int64`;
           `iol:num`;
         `inpf:num->byte list`; `outpf:num->byte list`; `stackpointer:int64`;
           `g:tls_ghost`;
         `ty:byte`; `d:byte list`; `p:bool`; `k:num`; `hb:byte list`; `h':H`;
           `s:armstate`; y] S2N_RIO_RDOK_APART;;

let stkwin = `(word_sub stackpointer (word (sk + 130832)):int64),sk + 130832`;;

let s2n_rio_rdok_dtac =
  FIRST [
    REWRITE_TAC S2N_RIO_STACK_EQS THEN
    FIRST_ASSUM(fun th ->
      if has_const_named "s2n_rio_rdok" (concl th) && not(is_conj (concl th))
      then MP_TAC(MATCH_MP S2N_RIO_RDOK_FACTS th) THEN STRIP_TAC THEN
           FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    S2N_RIO_FROM_LEMMA (s2n_rio_rdok_apart_th stkwin);
    S2N_RIO_FROM_LEMMA (s2n_rio_rdok_apart_th `eloc:int64,4`)];;

let S2N_RIO_CLOCK_CONTRACT_TAC =
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_lib_prims" (concl th) && not(is_conj (concl th))
      then
      let th' = REWRITE_RULE[s2n_lib_prims; s2n_lib_libc] th in
      let cs = filter (fun t ->
        try fst(dest_const(fst(strip_comb (concl t)))) =
              "s2n_default_monotonic_clock_clock_gettime_contract"
        with Failure _ -> false) (CONJUNCTS th') in
      ASSUME_TAC (hd cs)
    else NO_TAC);;

let s2n_rio_rec_jcs () =
  let (asl,w) = s2n_rio_top_gl () in
  let pre = el 1 (snd(strip_comb w)) in
  let cs = conjuncts (snd(dest_abs pre)) in
  [`read (memory :> bytes(ea,el)) s = ev`; hd (filter (fun t -> has_const_named
    "s2n_rio_rdok" t) cs)];;

let S2N_RIO_NOEXTRA_DTAC = FIRST [FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC TRUTH];;

(* the tail statement at the label, its post as the post of the goal *)
let S2N_RIO_TAIL_ACCEPT_TAC (inst:(string*thm) list -> thm) =
  W(fun (asl,w) ->
    let th = inst asl in
    let post = el 2 (snd(strip_comb (concl th))) in
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC
      THENL
     [GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[RIGHT_AND_EXISTS_THM] THEN
       CONV_TAC TAUT;
      ACCEPT_TAC th]);;

let S2N_RIO_DISPATCH_FIN_TAC =
  FIRST [
    CONJ_TAC THENL
     [TRY(CONV_TAC(DEPTH_CONV NUM_ADD_CONV)) THEN REPEAT CONJ_TAC THEN
      FIRST [REFL_TAC; CONV_TAC WORD_BLAST];
      S2N_RIO_FRAME_TAC];
    S2N_RIO_FRAME_TAC];;

let S2N_RIO_DISPATCH_END_TAC =
  FIRST_X_ASSUM(fun th -> if has_const_named "s2n_rio_pf" (concl th) then
    ASSUME_TAC(REWRITE_RULE[s2n_rio_pf] th) else NO_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    S2N_RIO_DISPATCH_FIN_TAC;;

(* the segment from the dispatch to a tail label, up to the steps of the
   branches *)
let S2N_RIO_DISPATCH_START_TAC =
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC s2n_rio_c_low THEN
  CONJ_TAC THENL [S2N_RIO_SUBSUMED_TAC; ALL_TAC];;

let S2N_RIO_NORM_ASSUMS_TAC =
  RULE_ASSUM_TAC(fun th -> try CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th with
    Failure _ -> th);;

let s2n_rio_case (cond:term) (inst:(string*thm) list -> thm) (nsteps:int) =
  s2n_rio_ee (MATCH_MP_TAC S2N_RIO_ENSURES_CASES THEN EXISTS_TAC cond THEN
    CONJ_TAC);
  s2n_rio_ee (CONV_TAC(DEPTH_CONV BETA_CONV));
  let th = inst (s2n_rio_top_asl ()) in
  let pre = el 1 (snd(strip_comb(concl th))) in
  s2n_rio_ee (S2N_RIO_SEQ2_TAC pre);
  s2n_rio_ee CONJ_TAC;
  s2n_rio_ee S2N_RIO_DISPATCH_START_TAC;
  s2n_rio_ee (S2N_RIO_INV_TAC (s2n_rio_rec_jcs ()) [`T`] blind_rec
    S2N_RIO_NOEXTRA_DTAC);
  s2n_rio_ee (ENSURES_INIT_TAC "s0");
  s2n_rio_ee S2N_RIO_NORM_ASSUMS_TAC;
  s2n_rio_ee (ARM_STEPS_TAC S2N_RIO_EXEC (1--nsteps));
  s2n_rio_ee S2N_RIO_DISPATCH_END_TAC;
  s2n_rio_ee (S2N_RIO_TAIL_ACCEPT_TAC inst);;

(* the comparisons of the type with the constants (a byte, as w0) *)
let zxzx_eq c = prove(subst [mk_small_numeral c, `22`] `(word_zx (word_zx
  (ty:byte):int64):int32 = word 22) <=> (ty = word 22)`, CONV_TAC WORD_BLAST);;

let zxzx_eqs = map zxzx_eq [20;21;22;23];;

let hi22 = GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) (ISPECL
  [`a:int32`; `word 22:int32`] S2N_WORD_HI_LEMMA));;

let zv = prove(`val (word_zx (word_zx (ty:byte):int64):int32) = val ty`,
  SUBGOAL_THEN `val (ty:byte) < 256` ASSUME_TAC THENL
   [MP_TAC (ISPEC `ty:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
     CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `val (ty:byte) < 2 EXP 64 /\ val ty < 2 EXP 32` STRIP_ASSUME_TAC
    THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let pcrules = zxzx_eqs @ [hi22; zv; WORD_ZX_ZX_32_64; VAL_EQ_0;
  WORD_SUB_EQ_0];;
