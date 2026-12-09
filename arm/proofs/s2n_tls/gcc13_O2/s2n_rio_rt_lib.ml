(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* TOOLS OF THE PIECES T21, T23 AND TX OF THE PROOF OF                       *)
(* s2n_handshake_read_io (statements in s2n_rio_stmts_spec.ml): the pieces   *)
(* that end in an error report (BAD_MESSAGE, the error of the alert          *)
(* fragment) and return -1.                                                  *)
(*                                                                           *)
(* The postcondition of such a piece is the failed outcome of the read:      *)
(* the result -1 with an error that is not of the type blocked, the heap and *)
(* the two ties of the callbacks' region (the bytes read and the bytes sent) *)
(* those of the ghost state s2n_rio_gf g k (the record that has been read is *)
(* the rest: read and not accepted), and the step of the abstract machine    *)
(* to it with the outcome failed, which s2n_rio_rdok gives.                  *)
(*                                                                           *)
(*  - S2N_RT_RDOK_FAIL_FACTS: what rdok gives for such a piece (the heap,    *)
(*    the connection live, the GOT slot of __tls_get_addr, the flag of the   *)
(*    stack traces, the two ties and the failed step).                       *)
(*  - S2N_RT_FAIL_POST: the postcondition of the statements from the facts   *)
(*    about the state at the return and the failed outcome.                  *)
(*  - S2N_RT_J_FRAME: the heap and the ties survive a frame with a window   *)
(*    of the stack and the thread-local block.                               *)
(*  - S2N_RT_CFGOK_KEEP (assumed): the same frame keeps s2n_cfg_ok and the   *)
(*    block of the configuration, which the failed outcome of the read       *)
(*    (s2n_drv_rd_post, D3 of D1b-xii) has; S2N_RT_ENSURES_POST_FRAME lets   *)
(*    a postcondition use the precondition and the frame, which the          *)
(*    wrapper uses for it.                                                   *)
(*  - S2N_RT_FAIL_TAC: the proof of a piece for the frame of the stack      *)
(*    window and the thread-local block: the facts of the heap and of the    *)
(*    ties are carried by their invariance, the pure facts of rdok are a     *)
(*    case, and the simulation (core) proves what is left.                   *)
(* The tactics of the frames and of the stack slots are those of the proof   *)
(* of the read driver.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RT_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_read_io"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The environment of the statement, as assumptions.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_RT_ENV1_TAC =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_srv_env_hyp" (concl th) &&
       not(is_conj (concl th)) then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The facts of rdok that the error exits need: the heap, the connection     *)
(* live, the GOT slot of __tls_get_addr, the flag of the stack traces, the   *)
(* ties of the callbacks' region and the failed step to the ghost state of   *)
(* the rest.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RT_RDOK_FAIL_FACTS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) stackpointer g
    (ty:byte) (d:byte list) (p:bool) (k:num) (hb:byte list) (h':H) s.
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr
       live stackpointer g ty d p k hb h' s
     ==> heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
         read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
           s = word 0 /\
         inpf (read (memory :> bytes(io,iol)) s) =
           tls_g_inp (s2n_rio_gf g k) /\
         outpf (read (memory :> bytes(io,iol)) s) =
           tls_g_S (s2n_rio_gf g k) /\
         tls_step P cfg fair_r fair_w g (s2n_rio_gf g k) OcFailed`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_rdok; s2n_rio_recm; s2n_drv_mem_mid; LET_DEF;
              LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_srv_env" (concl th) && not(is_conj (concl th))
    then STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT th) else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_rio_g1; tls_g_inp; tls_g_S]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[s2n_rio_gf; tls_g_inp; tls_g_S] THEN
         FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The postcondition of the statements (the state variable s free).          *)
(* ------------------------------------------------------------------------- *)

let s2n_rt_post_body = snd(dest_abs s2n_rio_post);;

(* ------------------------------------------------------------------------- *)
(* A failed call that returns -1 with an error that is not of the type       *)
(* blocked: the postcondition from the facts about the final state.          *)
(* ------------------------------------------------------------------------- *)

let S2N_RT_FAIL_POST_STMT =
  let sv = `s:armstate` in
  let facts = parse_term
   "read PC s = returnaddress /\\ read SP s = stackpointer /\\
    read X29 s = x29_0 /\\ read X30 s = returnaddress /\\
    read X19 s = x19_0 /\\ read X20 s = x20_0 /\\ read X21 s = x21_0 /\\
    read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ read X24 s = x24_0 /\\
    read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ read X27 s = x27_0 /\\
    read X28 s = x28_0 /\\
    (heap_repr:H->armstate->bool) (h':H) s /\\
    MEM (conn,s2n_connection_size) ((live:H->(int64#num)list) h') /\\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp (s2n_rio_gf g k) /\\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S (s2n_rio_gf g k) /\\
    read X0 s = word 0xffffffff /\\
    ~s2n_drv_blocked_type
      (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s) /\\
    tls_step P cfg fair_r fair_w g (s2n_rio_gf g k) OcFailed /\\
    s2n_cfg_ok pc conn s /\\
    MEM (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s,
        s2n_config_size) ((live:H->(int64#num)list) h')" in
  list_mk_forall(s2n_rio_vars @ [`k:num`; `h':H`; sv],
    mk_imp(facts,s2n_rt_post_body));;

let S2N_RT_FAIL_POST = prove(S2N_RT_FAIL_POST_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `s2n_rio_gf g k` THEN
  REWRITE_TAC[s2n_drv_rd_post] THEN
  EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ALLOC_CONTAINED_TAC with the addresses below the stack pointer of the     *)
(* function (the frame of the function itself): a = sp + d for d of either   *)
(* sign, in the window word_sub sp (word(sk + c)).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RT_CONTAINED_TAC =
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
              | _ -> failwith "S2N_RT_CONTAINED_TAC: window") in
            let sk = rand wsk in
            let rec offset a =
              if a = sp then 0 else
              match a with
                Comb(Comb(Const("word_add",_),a'),Comb(Const("word",_),j))
                  when is_numeral j -> offset a' + dest_small_numeral j
              | Comb(Comb(Const("word_sub",_),a'),Comb(Const("word",_),j))
                  when is_numeral j -> offset a' - dest_small_numeral j
              | _ -> failwith "S2N_RT_CONTAINED_TAC: address" in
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
                    if e < 0 then failwith "S2N_RT_CONTAINED_TAC: below"
                    else mk_binop plus skv (mk_small_numeral e)
                | _ ->
                    if is_numeral sk && dest_small_numeral sk + d >= 0
                    then mk_small_numeral (dest_small_numeral sk + d)
                    else failwith "S2N_RT_CONTAINED_TAC: window size")) in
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
    | _ -> failwith "S2N_RT_CONTAINED_TAC");;

let S2N_RT_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_RT_CONTAINED_TAC) in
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

let S2N_RT_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RT_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RT_MONOTONE_TAC idem_th =
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_RT_ALLOC_SUBSUMED_TAC idem_th]);;

let S2N_RT_SUBSUMED_TAC =
  CONV_TAC(LAND_CONV(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID])) THEN
  W(fun (asl,w) ->
    S2N_RT_ALLOC_SUBSUMED_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rand w)));;

(* the frame goal C s s' from the frame assumption between s and s' *)
let S2N_RT_FRAME_TAC =
  REWRITE_TAC[GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    S2N_RT_MONOTONE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator w))));;

(* ------------------------------------------------------------------------- *)
(* The registers of the frame of the statements do not touch the memory,     *)
(* and the bytes apart from the regions W of a frame are kept; the heap      *)
(* and the ties of the callbacks' region survive a frame that has only a     *)
(* window of the stack and the thread-local block.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RT_REGS_KEEP = prove
 (`!(a:int64) k (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP]) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  let seq_tac =
    MATCH_MP_TAC S2N_HSL_SEQ_KEEP THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!s s'. (R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,num)component) s' = read c s)
    ==> (R s s' ==> read c s' = read c s)`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

(* the bytes apart from the regions W are kept by a frame with the registers *)
(* of the statements and W                                                   *)
let S2N_RT_FRAME_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                  MAYCHANGE [X18] ,,
                  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                             X29; X30; SP]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_HSL_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_RT_REGS_KEEP];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;

(* the heap and the ties of the callbacks' region survive a frame that has   *)
(* only a window of the stack and the thread-local block                     *)
let S2N_RT_J_FRAME = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free (h':H) (io:int64) iol (a:int64) n (tlsb:int64)
    (inpf:num->byte list) (outpf:num->byte list) (x:byte list) (y:byte list)
    (s:armstate) s'.
     allocator_model regions align heap_repr live alloc free /\
     ALL (nonoverlapping (a,n)) regions /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) regions /\
     nonoverlapping (io,iol) (a,n) /\
     nonoverlapping (io,iol) (tlsb,libs2n_tls_size) /\
     heap_repr h' s /\
     inpf (read (memory :> bytes(io,iol)) s) = x /\
     outpf (read (memory :> bytes(io,iol)) s) = y /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE [memory :> bytes(a,n); memory :> bytes(tlsb,libs2n_tls_size)])
     s s'
     ==> heap_repr h' s' /\
         inpf (read (memory :> bytes(io,iol)) s') = x /\
         outpf (read (memory :> bytes(io,iol)) s') = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r)
        [(a:int64),n; (tlsb:int64),libs2n_tls_size])) s (s':armstate)`
   ASSUME_TAC THENL
   [REWRITE_TAC[MAP] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(io,iol)) (s':armstate) =
                read (memory :> bytes(io,iol)) s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RT_FRAME_BYTES THEN
    EXISTS_TAC `[(a:int64),n; (tlsb:int64),libs2n_tls_size]` THEN
    ASM_REWRITE_TAC[ALL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h':H`; `s:armstate`;
    `s':armstate`; `[(a:int64),n; (tlsb:int64),libs2n_tls_size]`]
    S2N_HSL_HEAP_KEEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN
    X_GEN_TAC `x:int64` THEN DISCH_TAC THEN
    REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC S2N_RT_FRAME_BYTES THEN
    EXISTS_TAC `[(a:int64),n; (tlsb:int64),libs2n_tls_size]` THEN
    ASM_REWRITE_TAC[ALL];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The stack slots of the frame of the function as the loads of the epilogue *)
(* compute their addresses.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RT_STACK_EQS =
  map (fun k ->
    let a = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `word_sub stackpointer (word 112):int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
    let b = mk_comb(mk_comb(`word_sub:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral(112 - k))) in
    prove(mk_eq(a,b),CONV_TAC WORD_RULE)) [8;16;24;75;76];;

let S2N_RT_STACK_DENORM_TAC =
  let k104 = `word_sub stackpointer (word 104):int64`
  and k96 = `word_sub stackpointer (word 96):int64`
  and k88 = `word_sub stackpointer (word 88):int64` in
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
       let c = concl th in
       if not (can (find_term (fun t -> t = k104 || t = k96 || t = k88)) c)
       then failwith "skip"
       else REWRITE_RULE (map SYM S2N_RT_STACK_EQS) th) asl in
    MAP_EVERY ASSUME_TAC ths);;

(* ------------------------------------------------------------------------- *)
(* The frame of the pieces that only write the stack and the thread-local    *)
(* block: the frame of the statement without the other regions.              *)
(* ------------------------------------------------------------------------- *)

let s2n_rt_seq_elems =
  let rec go t =
    match t with
      Comb(Comb(Const(",,",_),a),b) -> a :: go b
    | _ -> [t] in
  go;;

let s2n_rt_c0 =
  let op = rator(rator s2n_rio_frame) in
  let es = s2n_rt_seq_elems s2n_rio_frame in
  let regs = butlast(butlast es) in
  let m1 = el (length es - 2) es in
  let (mc,l) = dest_comb m1 in
  let win = el 0 (dest_list l) and tls = el 1 (dest_list l) in
  let lty = type_of l in
  let l' = mk_list([win; tls],hd(snd(dest_type lty))) in
  let m1' = mk_comb(mc,l') in
  end_itlist (fun x acc -> mk_comb(mk_comb(op,x),acc)) (regs @ [m1']);;

let s2n_rt_win =
  let (_,l) = dest_comb (el 3 (s2n_rt_seq_elems s2n_rt_c0)) in
  dest_pair(rand(rand(el 0 (dest_list l))));;

(* ------------------------------------------------------------------------- *)
(* The configuration of the connection survives the writes of the pieces     *)
(* that end in an error report: the stack window and the thread-local        *)
(* block. The failed outcome of the read has s2n_cfg_ok and the block of    *)
(* the configuration (the part that the failed read keeps, D3 of D1b-xii);   *)
(* neither region is read by s2n_cfg_ok or lies in the blocks that it reads  *)
(* (assumed: a lemma of the agreement of the invariant with the states that  *)
(* agree outside a frame, like the blindness lemmas of the read driver).     *)
(* ------------------------------------------------------------------------- *)

let s2n_rt_vars = s2n_rio_vars @ s2n_rio_tail_extras @ [`s:armstate`];;

let s2n_rt_rdok =
  let pre = s2n_rio_tail_pre 488 "ty = word 21" in
  let r = el 24 (conjuncts pre) in
  if has_const_named "s2n_rio_rdok" r then r
  else failwith "s2n_rt_rdok";;

let S2N_RT_CFGOK_KEEP_STMT =
  list_mk_forall(s2n_rt_vars @ [`s':armstate`],
    mk_imp(list_mk_conj
             [s2n_rio_hyps; s2n_rt_rdok;
              mk_comb(mk_comb(s2n_rt_c0,`s:armstate`),`s':armstate`)],
      parse_term
       "s2n_cfg_ok pc conn (s':armstate) /\\
        MEM (read (memory :> bytes64
              (word_add conn (word s2n_connection__config))) s',
             s2n_config_size) ((live:H->(int64#num)list) (h':H))"));;

let S2N_RT_CFGOK_KEEP = assume_spec S2N_RT_CFGOK_KEEP_STMT;;

let s2n_rt_got_t =
 `read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
  imp "__tls_get_addr"`;;
let s2n_rt_flag_t =
 `read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
  word 0`;;
let s2n_rt_j_t = parse_term
 "(heap_repr:H->armstate->bool) (h':H) s /\\
  inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp (s2n_rio_gf g k) /\\
  outpf (read (memory :> bytes(io,iol)) s) = tls_g_S (s2n_rio_gf g k)";;
let s2n_rt_q_t = parse_term
 "read PC s = returnaddress /\\ read SP s = stackpointer /\\
  read X29 s = x29_0 /\\ read X30 s = returnaddress /\\
  read X19 s = x19_0 /\\ read X20 s = x20_0 /\\ read X21 s = x21_0 /\\
  read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ read X24 s = x24_0 /\\
  read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ read X27 s = x27_0 /\\
  read X28 s = x28_0 /\\ read X0 s = word 0xffffffff /\\
  ~s2n_drv_blocked_type
    (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s)";;
let s2n_rt_mem_t =
 `MEM (conn,s2n_connection_size) ((live:H->(int64#num)list) (h':H))`;;
let s2n_rt_step_t =
 `tls_step P cfg fair_r fair_w g (s2n_rio_gf g k) OcFailed`;;
let s2n_rt_phi = mk_conj(s2n_rt_mem_t,s2n_rt_step_t);;

let S2N_RT_ENSURES_FALSE_PRE = prove
 (`!Q C. ensures arm (\s:armstate. F) Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN BETA_TAC THEN
  REWRITE_TAC[]);;

(* the facts of the lemma th about rdok as assumptions *)
let S2N_RT_RDOK_ASM_TAC th_lemma =
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_rio_rdok" (concl th) && not(is_conj (concl th))
    then STRIP_ASSUME_TAC(MATCH_MP th_lemma th) else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The frame of a piece that ends in an error exit with the result -1: the   *)
(* statement is proved for the frame c0 (the stack window and the thread-    *)
(* local block), with the facts that the postcondition needs from the heap  *)
(* and the callbacks' region carried through by their invariance (J), and   *)
(* the pure facts of rdok as a case. xs are facts of the precondition that  *)
(* the code of the piece needs (they follow from the lemma th about rdok,    *)
(* which also gives the facts of J, the GOT slot and the flag of the stack   *)
(* traces, MEM of the connection and the failed step), and core is the       *)
(* simulation, from the state s0.                                            *)
(* ------------------------------------------------------------------------- *)

(* a postcondition may use the precondition and the frame between the states *)
let S2N_RT_ENSURES_POST_FRAME = prove
 (`!(step:A->A->bool) (P:A->bool) (Q:A->bool) (R:A->bool) (C:A->A->bool).
     ensures step P Q C /\ (!s s'. P s /\ Q s' /\ C s s' ==> R s')
     ==> ensures step P R C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`step:A->A->bool`;
                `\s':A. (Q:A->bool) s' /\ (C:A->A->bool) s s'`;
                `\s':A. (R:A->bool) s' /\ (C:A->A->bool) s s'`]
               EVENTUALLY_MONO) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `s':A` THEN BETA_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o SPEC `s:A`) THEN ASM_MESON_TAC[]]);;

(* the facts that the old postcondition had: the final state, the heap, the  *)
(* ties, the result, the error and the failed step                           *)
let s2n_rt_qold = parse_term
 "read PC s = returnaddress /\\ read SP s = stackpointer /\\
  read X29 s = x29_0 /\\ read X30 s = returnaddress /\\
  read X19 s = x19_0 /\\ read X20 s = x20_0 /\\ read X21 s = x21_0 /\\
  read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ read X24 s = x24_0 /\\
  read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ read X27 s = x27_0 /\\
  read X28 s = x28_0 /\\
  (heap_repr:H->armstate->bool) (h':H) s /\\
  MEM (conn,s2n_connection_size) ((live:H->(int64#num)list) h') /\\
  inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp (s2n_rio_gf g k) /\\
  outpf (read (memory :> bytes(io,iol)) s) = tls_g_S (s2n_rio_gf g k) /\\
  read X0 s = word 0xffffffff /\\
  ~s2n_drv_blocked_type
    (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s) /\\
  tls_step P cfg fair_r fair_w g (s2n_rio_gf g k) OcFailed";;

(* the lemma th instantiated with the variables of the statement, the states *)
(* s and s' by the given terms                                               *)
let s2n_rt_spec th overrides =
  let (vs,_) = strip_forall (concl th) in
  SPECL (map (fun v -> try assoc v overrides with Failure _ -> v) vs) th;;

let S2N_RT_FAIL_TAC (xs:term list) (th_lemma:thm) (core:tactic) : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_RT_ENV1_TAC THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "tls_get_addr_contract" (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC s2n_rt_c0 THEN
  CONJ_TAC THENL [S2N_RT_SUBSUMED_TAC; ALL_TAC] THEN
  MATCH_MP_TAC S2N_RT_ENSURES_POST_FRAME THEN
  EXISTS_TAC (mk_abs(`s:armstate`,s2n_rt_qold)) THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC s2n_rt_phi THENL
     [ALL_TAC;
      MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
      EXISTS_TAC `\s:armstate. F` THEN CONJ_TAC THENL
       [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
        DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
        S2N_RT_RDOK_ASM_TAC th_lemma THEN
        W(fun (asl,w) ->
          let fc c = snd(find (fun (_,th) -> concl th = c) asl) in
          ACCEPT_TAC (MP (NOT_ELIM (fc (mk_neg s2n_rt_phi)))
                         (CONJ (fc s2n_rt_mem_t) (fc s2n_rt_step_t))));
        MATCH_ACCEPT_TAC S2N_RT_ENSURES_FALSE_PRE]] THEN
    W(fun (asl,w) ->
      let (_,args) = strip_comb w in
      let (sv,prebody) = dest_abs (el 1 args) in
      let prec = conjuncts prebody in
      let pre_rest = list_mk_conj (map (fun i -> el i prec) (0 -- 19)) in
      let p1 = mk_abs(sv,mk_conj(list_mk_conj
                 ([pre_rest; s2n_rt_got_t; s2n_rt_flag_t] @ xs),s2n_rt_j_t))
      and q1 = mk_abs(sv,mk_conj(s2n_rt_q_t,s2n_rt_j_t)) in
      MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
      EXISTS_TAC p1 THEN EXISTS_TAC q1 THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
        DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
        S2N_RT_RDOK_ASM_TAC th_lemma THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
        DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
        FIRST_ASSUM(fun th ->
          if concl th = s2n_rt_phi then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
          else NO_TAC) THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
         [MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN BETA_TAC THEN
          STRIP_TAC THEN
          MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
            `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
            `alloc:H->num->int64#H`; `free:H->int64->H`; `h':H`; `io:int64`;
            `iol:num`; fst s2n_rt_win; snd s2n_rt_win; `tlsb:int64`;
            `inpf:num->byte list`; `outpf:num->byte list`;
            `tls_g_inp (s2n_rio_gf g k)`; `tls_g_S (s2n_rio_gf g k)`;
            `s:armstate`; `s':armstate`] S2N_RT_J_FRAME) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN
            FIRST [FIRST_ASSUM ACCEPT_TAC;
                   ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
                   FIRST_ASSUM ACCEPT_TAC];
            DISCH_THEN ACCEPT_TAC];
          core]]);
    (* the postcondition of the statement: the configuration is kept by the  *)
    (* frame (S2N_RT_CFGOK_KEEP), the rest is that of the facts              *)
    MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN BETA_TAC THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    MP_TAC(s2n_rt_spec S2N_RT_CFGOK_KEEP []) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if concl th = s2n_rio_hyps then ACCEPT_TAC th else NO_TAC);
        CONJ_TAC THENL
         [FIRST_ASSUM(fun th ->
            if has_const_named "s2n_rio_rdok" (concl th) &&
               not(is_conj (concl th)) then ACCEPT_TAC th else NO_TAC);
          FIRST_ASSUM ACCEPT_TAC]];
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      MP_TAC(SPECL (s2n_rio_vars @ [`k:num`; `h':H`; `s':armstate`])
                   S2N_RT_FAIL_POST) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC]]];;
