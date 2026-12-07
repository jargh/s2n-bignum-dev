(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_post_handshake_write_records_spec.ml. The     *)
(* paths are split by whether handshake.io has unread bytes (iwc = irc or    *)
(* not). With no unread byte there is no flush: s2n_handshake_message_send   *)
(* is called with the empty message, for which the lemma S2N_PHWR_HMS_EMPTY  *)
(* (the 14 instructions of s2n_handshake_message_send that return at once,   *)
(* writing only its frame of 96 bytes) keeps the state of the allocator that *)
(* its general theorem does not, and then s2n_stuffer_wipe. Otherwise the    *)
(* calls of s2n_flush, s2n_handshake_message_send (through the heap, with    *)
(* the tactics of utils/alloc_call.ml, adapted as in s2n_free_proof.ml: the  *)
(* helpers S2N_PHWR_FRAME_SPLIT_CONV ... SUB_TAC are copies of those of      *)
(* s2n_connection_dynamic_free_out_buffer_proof.ml) and s2n_stuffer_wipe     *)
(* split into three kinds of paths, by the first callee that fails or not:   *)
(* the flush (a prefix of the bytes that it sends), the message (the bytes   *)
(* of the flush and a prefix of those of the message) and the success. The   *)
(* facts that the callees need are made plain before the call: that the      *)
(* fields of the crypto parameters and the message are apart from what the   *)
(* regions that contain them are apart from, the implications that the case  *)
(* iwc != irc decides, and the flags byte of handshake.io, which the message *)
(* may change, as a ghost before the wipe.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_write_records_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_helpers.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_post_handshake_write_records"; "plt_tls_get_addr"];;

let S2N_PHWR_HMS_EMPTY_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_message_send"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_free_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,            *)
(* IDEMPOT_TAC, FINAL_TAC, STACK_BOUND, STACK_NORM_CONV, SNAPSHOT_TAC,       *)
(* SIDE_TAC and SUB_TAC are copies of the helpers there, by way of           *)
(* s2n_stuffer_free_proof.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWR_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_PHWR_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PHWR_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_PHWR_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PHWR_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PHWR_FINAL_TAC sv =
  S2N_PHWR_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

let S2N_PHWR_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_PHWR_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_PHWR_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_PHWR_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_PHWR_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_PHWR_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   PAIRWISE; VAL_WORD_0; ADD_CLAUSES; LE_0; LE_REFL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PHWR_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PHWR_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_PHWR_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


(* ------------------------------------------------------------------------- *)
(* Lemmas (as in s2n_stuffer_free_proof.ml and s2n_realloc_proof.ml): the   *)
(* live blocks after free h p and that they are in the owned regions, the 40 *)
(* bytes of a stuffer as its 24 bytes of blob and two 64-bit words, and the  *)
(* addresses in a range that does not contain 0.                             *)
(* ------------------------------------------------------------------------- *)


(* ------------------------------------------------------------------------- *)
(* Lemmas: the stack pointer of a callee does not wrap around if that of the *)
(* function does not; the low byte of the 32-bit flags word of the           *)
(* connection; the difference of two cursors; the records of an appended     *)
(* list of fragments; the sublists of an appended list.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWR_NOWRAP = prove
 (`!N v m. v < N /\ m < N /\ m <= (v + m) MOD N ==> v + m < N`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `v + m < N` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`v:num`; `m:num`; `N:num`] MOD_ADD_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_ARITH_TAC);;

let S2N_PHWR_SP_LEMMA = prove
 (`!sp:int64 m n. m <= val(word_add sp (word m)) /\ n <= m
                  ==> n <= val(word_add sp (word n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  SPEC_TAC(`val(sp:int64)`,`v:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `m < 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN
    EXISTS_TAC `(v + m MOD 2 EXP 64) MOD 2 EXP 64` THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `m MOD 2 EXP 64 = m` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `m <= (v + m) MOD 2 EXP 64` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `m <= (v + m MOD 2 EXP 64) MOD 2 EXP 64`
      then ACCEPT_TAC(REWRITE_RULE[ASSUME `m MOD 2 EXP 64 = m`] th)
      else NO_TAC); ALL_TAC] THEN
  SUBGOAL_THEN `v + m < 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PHWR_NOWRAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `v + n < 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `v + m:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_handshake_message_send for the empty message           *)
(* (iwc = irc): the function returns 0 at once, writing only its frame.      *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWR_HMS_EMPTY_STMT =
 `!conn irc pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ~(conn = word 0) /\
     nonoverlapping (conn,s2n_connection_size)
                    (word_sub stackpointer (word 96),96) /\
     nonoverlapping (word_sub stackpointer (word 96),96)
                    (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               irc)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96)])`;;

let S2N_PHWR_HMS_EMPTY = prove
 (S2N_PHWR_HMS_EMPTY_STMT,
  let run = S2N_RUN_TAC (S2N_PHWR_HMS_EMPTY_EXEC,[]) in
  let pcres = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_REFL;
                         WORD_ZX_ZX_32_64] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `irc:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN pcres THEN run THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE));;

(* ------------------------------------------------------------------------- *)
(* The start of the proof: the variables, the stack pointer as the bottom of *)
(* the window plus 4416, and the hypotheses as assumptions.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWR_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
    `fflags:byte`; `w:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`;
    `odata:int64`; `osize:int32`; `oalloc:int32`; `og:byte`; `orc:int32`;
    `owc:int32`; `ohwm:int32`; `ofl:byte`; `p:byte list`; `wbo:int64`;
    `iodata:int64`; `irc:int32`; `iwc:int32`; `ihwm:int32`; `iofl:byte`;
    `xl:byte list`; `mx:num`; `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `sv:num`;
    `io:int64`; `iol:num`; `st:num`; `outp:num->byte list`;
    `intr:num->num`; `h:H`; `cont:int64#num->num`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
    `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`;
    `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`;
    `encf:int64`; `a:num`; `k:byte list`; `mst:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 4416 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `errf:int64`; `eloc:int64`; `mmf:int64`;
    `msf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbig,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let wva,rest = CONJ_PAIR rest in
    let facts,sl8,_ = s2n_rwh_assume_all wvc in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbig THEN ASSUME_TAC model THEN ASSUME_TAC mc THEN
    ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    ASSUME_TAC sc THEN ASSUME_TAC wvc THEN ASSUME_TAC wva THEN facts THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest) THEN sl8);;

(* ------------------------------------------------------------------------- *)
(* The message of handshake.io (the bytes from the read cursor to the write  *)
(* cursor) is inside its buffer, so apart from what the buffer is apart      *)
(* from.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWR_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_PHWR_CONTAINED_ALL = prove
 (`!(x:int64#num) (c:int64#num) (l:(int64#num)list).
     contained x c /\ ALL (nonoverlapping c) l
     ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `c:int64#num` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_PHWR_NOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_PHWR_ADD_LE = prove
 (`!a b c n:num. a + b <= n /\ c <= b ==> a + c <= n`,
  ARITH_TAC);;

let S2N_PHWR_NOT_LT = prove
 (`!a b:num. a <= b ==> ~(b < a)`,
  ARITH_TAC);;

let S2N_PHWR_MSG_LEN = prove
 (`!(irc:int32) (iwc:int32) (ihwm:int32).
     val irc <= val iwc /\ val iwc <= val ihwm
     ==> val irc + val(word_sub iwc irc) <= val ihwm`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_PHWR_MSG_NOV = prove
 (`!(iodata:int64) (irc:int32) (iwc:int32) (ihwm:int32) (y:int64#num).
     val irc + val(word_sub iwc irc) <= val ihwm /\
     nonoverlapping (iodata,val ihwm) y
     ==> nonoverlapping (word_add iodata (word(val irc)),val(word_sub iwc irc))
                        y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(iodata:int64),val(ihwm:int32)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN
     `word_sub (word_add iodata (word(val(irc:int32)))) iodata:int64 =
      word(val irc)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `val(irc:int32) MOD 2 EXP 64 = val irc` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `irc:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ONCE_REWRITE_TAC[S2N_PHWR_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_PHWR_MSG_ALL = prove
 (`!(iodata:int64) (irc:int32) (iwc:int32) (ihwm:int32)
    (l:(int64#num)list).
     val irc + val(word_sub iwc irc) <= val ihwm /\
     ALL (nonoverlapping (iodata,val ihwm)) l
     ==> ALL (nonoverlapping (word_add iodata (word(val irc)),
                              val(word_sub iwc irc))) l`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_PHWR_MSG_NOV THEN EXISTS_TAC `ihwm:int32` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the bytes sent and the record layer after the two callees:     *)
(* the records of an appended list of fragments, the fragments of a message  *)
(* when no alert is pending, sublists of appended lists.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWR_RECORDS_APPEND = prove
 (`!rcd nxt (l1:(byte#byte list)list) l2 sv.
     s2n_records_gcc13_O2 rcd nxt sv (APPEND l1 l2) =
     APPEND (s2n_records_gcc13_O2 rcd nxt sv l1)
            (s2n_records_gcc13_O2 rcd nxt
              (s2n_record_state_gcc13_O2 nxt sv l1) l2) /\
     s2n_record_state_gcc13_O2 nxt sv (APPEND l1 l2) =
     s2n_record_state_gcc13_O2 nxt (s2n_record_state_gcc13_O2 nxt sv l1) l2`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`h:byte#byte list`,`h:byte#byte list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2;
                  APPEND_ASSOC]);;

let S2N_PHWR_SUB_LIST_APPEND_RIGHT = prove
 (`!(l:A list) r m.
     SUB_LIST(0,LENGTH l + m) (APPEND l r) = APPEND l (SUB_LIST(0,m) r)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_PHWR_FLUSH_ALERTS0 = prove
 (`!q. s2n_flush_alerts_gcc13_O2 q (word 0) = []`,
  REWRITE_TAC[s2n_flush_alerts_gcc13_O2]);;

let S2N_PHWR_FRAGMENTS_W0 = prove
 (`!ct q ch. s2n_handshake_fragments_gcc13_O2 ct q (word 0) ch =
             MAP (\d. ct,d) ch`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_handshake_fragments_gcc13_O2; S2N_PHWR_FLUSH_ALERTS0;
              MAP; APPEND]);;

(* ------------------------------------------------------------------------- *)
(* The disjointness facts, hidden from the simulation (a step checks each    *)
(* memory fact against all of them) except those about the stack window      *)
(* (the frame of the function and the windows of the callees), which the     *)
(* stores and the loads after them need; the memory facts that a path does   *)
(* not need are dropped.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_phwr_hide = new_definition `s2n_phwr_hide (p:bool) <=> p`;;

let s2n_phwr_contains str sub =
  let n = String.length sub and m = String.length str in
  let rec go i = i + n <= m && (String.sub str i n = sub || go (i + 1)) in
  go 0;;

let s2n_phwr_has_const names th =
  can (find_term (fun t -> is_const t && mem (fst(dest_const t)) names))
      (concl th);;

let s2n_phwr_is_nov th =
  s2n_phwr_has_const ["nonoverlapping"; "nonoverlapping_modulo"] th &&
  not (s2n_phwr_has_const ["read"; "ensures"] th);;

let s2n_phwr_is_stack_image th =
  s2n_phwr_contains (string_of_term (concl th)) "stackpointer";;

let S2N_PHWR_HIDE =
  W(fun (asl,w) ->
    let ths = filter (fun th -> s2n_phwr_is_nov th &&
                                not (s2n_phwr_is_stack_image th))
                     (map snd asl) in
    if ths = [] then ALL_TAC else
    let conj = end_itlist CONJ ths in
    MAP_EVERY (fun th -> let c = concl th in
      FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = c))) ths THEN
    ASSUME_TAC (EQ_MP (SYM (SPEC (concl conj) s2n_phwr_hide)) conj));;

let S2N_PHWR_UNHIDE =
  W(fun (asl,w) ->
    let hs = filter (fun (_,th) -> match concl th with
       Comb(Const("s2n_phwr_hide",_),_) -> true | _ -> false) asl in
    MAP_EVERY (fun (_,th) -> let c = concl th in
      FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = c)) THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_phwr_hide] th))) hs);;

(* Drop the facts read (memory :> ...) s0 = ... whose address is not one of  *)
(* those that keeps lists (as substrings of the term)                        *)

let S2N_PHWR_KEEP keeps =
  W(fun (asl,w) ->
    let drops = filter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),
              (Comb(Comb(Const("read",_),
                         Comb(Comb(Const(":>",_),Const("memory",_)),_)),
                    Var("s0",_)) as l)),_) ->
          let s = string_of_term l in
          not (exists (s2n_phwr_contains s) keeps)
      | _ -> false) asl in
    MAP_EVERY (fun (_,th) -> let c = concl th in
      FIRST_X_ASSUM(K ALL_TAC o check (fun th' -> concl th' = c))) drops);;

(* ------------------------------------------------------------------------- *)
(* The fields of the crypto parameters (the sequence number at sa, the IV at *)
(* ivp, the AEAD context pointer at keyp + 8) are apart from what cpar is    *)
(* apart from, and the message of handshake.io (from the read cursor to the  *)
(* write cursor) from what the buffer of handshake.io is apart from.         *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWR_FIELDS_TAC =
  MAP_EVERY (fun x -> MAP_EVERY (s2n_rwh_field_fact_gen `cpar:int64` x)
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`; `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`; `(cfg:int64),s2n_config_size`;
    `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    `(iodata:int64),val(ihwm:int32)`;
    `(word_sub (stackpointer:int64) (word sk):int64),sk + 4416`;
    `(word 0:int64),1`])
   [`(sa:int64),8`; `(ivp:int64),12`;
    `(word_add (keyp:int64) (word 8):int64),8`] THEN
  ASSUME_TAC(MATCH_MP S2N_PHWR_CONTAINED_ALL
    (CONJ (ASSUME `contained (sa:int64,8) (cpar:int64,952)`)
          (ASSUME `ALL (nonoverlapping (cpar:int64,952))
                       (regions:(int64#num)list)`)));;

let s2n_phwr_msg_fact y =
  SUBGOAL_THEN
   (subst [y,`y:int64#num`]
     `nonoverlapping (word_add iodata (word(val(irc:int32))):int64,
                      val(word_sub (iwc:int32) irc)) (y:int64#num)`)
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PHWR_MSG_NOV THEN EXISTS_TAC `ihwm:int32` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             ONCE_REWRITE_TAC[S2N_PHWR_NOV_SYM] THEN
             FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC];;

let S2N_PHWR_MSG_TAC =
  ASSUME_TAC(MATCH_MP S2N_PHWR_MSG_LEN
    (CONJ (ASSUME `val(irc:int32) <= val(iwc:int32)`)
          (ASSUME `val(iwc:int32) <= val(ihwm:int32)`))) THEN
  MAP_EVERY s2n_phwr_msg_fact
   [`(word_sub (stackpointer:int64) (word sk):int64),sk + 4416`;
    `(tlsb:int64),libs2n_tls_size`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`;
    `(cpar:int64),s2n_crypto_parameters_size`; `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`;
    `(ka:int64),(kl:num)`; `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    `(word 0:int64),1`; `(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`; `(ea:int64),(el:num)`;
    `(cfg:int64),s2n_config_size`] THEN
  ASSUME_TAC(MATCH_MP S2N_PHWR_MSG_ALL
    (CONJ (ASSUME `val(irc:int32) + val(word_sub (iwc:int32) irc) <=
                   val(ihwm:int32)`)
          (ASSUME `ALL (nonoverlapping (iodata:int64,val(ihwm:int32)))
                       (regions:(int64#num)list)`)));;

(* ------------------------------------------------------------------------- *)
(* The preparation: the facts about the stack window, the preserved          *)
(* registers, the initial state and the snapshot of the allocator.           *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWR_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4416):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 4416 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PHWR_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP (SPECL [`stackpointer:int64`; `4416`; `4368`]
                             S2N_PHWR_SP_LEMMA)
    (CONJ (ASSUME `4416 <= val(word_add stackpointer (word 4416):int64)`)
          (ARITH_RULE `4368 <= 4416`))) THEN
  S2N_PHWR_FIELDS_TAC THEN S2N_PHWR_MSG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PHWR_SNAPSHOT_TAC `s0:armstate`;;

(* ------------------------------------------------------------------------- *)
(* The simulation of the paths.                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_phwr_ex = S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_EXEC;;

let s2n_phwr_sim th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_phwr_ex, th);;

let s2n_phwr_cs = S2N_CALCULATE_STACKTRACE_TAC s2n_phwr_ex;;

(* The address of handshake.io is not NULL (the connection is apart from the *)
(* address 0)                                                                *)

let S2N_PHWR_IO_NONZERO_TAC =
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word 1872):int64,1) (word 0,1)`
   ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RWH_NONZERO THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC];;

(* The call of s2n_stuffer_wipe(&handshake.io)                               *)

let s2n_phwr_wipe_call k =
  S2N_PHWR_UNHIDE THEN
  s2n_phwr_sim S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word 1872):int64`; `iodata:int64`; `ihwm:int32`;
    `read (memory :> bytes8(word_add conn
       (word s2n_connection__handshake__io__alloced))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_PHWR_HIDE;;

(* The call of s2n_handshake_message_send with no message                    *)

let s2n_phwr_hmse_call k =
  S2N_PHWR_UNHIDE THEN
  s2n_phwr_sim S2N_PHWR_HMS_EMPTY
   [`conn:int64`; `irc:int32`; `pc:num`; `read X30 s`; `read SP s`] k THEN
  S2N_PHWR_HIDE;;

let s2n_phwr_run = S2N_RUN_TAC (s2n_phwr_ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> s2n_phwr_cs [`pc:num`; `read X30 s`] k);
    layout "s2n_handshake_message_send", s2n_phwr_hmse_call;
    layout "s2n_stuffer_wipe", s2n_phwr_wipe_call]);;

(* The branch on the cursors of handshake.io when they are equal: the        *)
(* equation is hidden from the simulation, and used here                     *)

let s2n_phwr_eq_hide_tac =
  FIRST_ASSUM(fun th -> REWRITE_TAC[EQT_INTRO th]) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `iwc:int32 = irc`
    then ASSUME_TAC(EQ_MP (SYM (SPEC (concl th) s2n_phwr_hide)) th)
    else NO_TAC);;

let s2n_phwr_eq_pc =
  W(fun (asl,w) ->
    let (_,th) = find (fun (_,th) -> match concl th with
       Comb(Const("s2n_phwr_hide",_),Comb(Comb(Const("=",_),_),_)) -> true
     | _ -> false) asl in
    S2N_PC_TAC [VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64;
                REWRITE_RULE[s2n_phwr_hide] th]);;

(* The end of a path, as in s2n_connection_dynamic_free_out_buffer_proof.ml  *)

let s2n_phwr_final =
  W(fun (asl,w) -> S2N_PHWR_FINAL_TAC (rand w)) THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The path of an empty handshake.io (iwc = irc): no flush, the call of      *)
(* s2n_handshake_message_send with no message and the wipe.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_phwr_keep_a =
  S2N_PHWR_KEEP ["(word 1896)"; "(word 1900)"; "(word 1872)"; "(word 1904)";
                 "(word 1908)"; "1047856"; "1048016"; "1147304"; "(ea,el)";
                 "(io,iol)"; ",1748)"];;

let S2N_PHWR_CASE_A_TAC =
  s2n_phwr_eq_hide_tac THEN s2n_phwr_keep_a THEN S2N_PHWR_HIDE THEN
  s2n_phwr_run THEN s2n_phwr_eq_pc THEN s2n_phwr_run THEN
  S2N_PHWR_UNHIDE THEN s2n_phwr_final THEN CONV_TAC WORD_BLAST;;

(* ------------------------------------------------------------------------- *)
(* The path of a non-empty message (iwc != irc): s2n_flush, then             *)
(* s2n_handshake_message_send and s2n_stuffer_wipe.                          *)
(* ------------------------------------------------------------------------- *)

(* The call of s2n_flush(conn, blocked) with the state of the function       *)

let s2n_phwr_flush_args =
  [`conn:int64`; `blocked:int64`; `cfl:int32`; `cfg:int64`; `fflags:byte`;
   `w:byte`; `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
   `p:byte list`; `wbo:int64`; `sendf:int64`; `ctx:int64`; `cv1:num`;
   `mx:num`; `rcd:num->byte->byte list->byte list`;
   `nxt:num->byte->byte list->num`; `sa:int64`; `8`; `sv:num`; `st:num`;
   `ovr:int32`; `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`;
   `ip:int64`; `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`;
   `ra:int64`; `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`;
   `riv:byte`; `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`;
   `actx:int64`; `encf:int64`; `a:num`; `k:byte list`; `mst:num`;
   `ka:int64`; `kl:num`; `aeadv:num->int64->(num#byte list)option`;
   `blkv:num->int64->num option`; `cipv:num->int64->C option`;
   `ko:num->K`;
   `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
   `eloc:int64`; `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`; `io:int64`; `iol:num`; `outp:num->byte list`;
   `intr:num->num`];;

let s2n_phwr_flush_call k =
  S2N_PHWR_UNHIDE THEN
  SUBGOAL_THEN `4272 <= val(word_add stackpointer (word 4368):int64)`
   ASSUME_TAC THENL
   [MP_TAC(ASSUME `4368 <= val(word_add stackpointer (word 4368):int64)`) THEN
    ARITH_TAC; ALL_TAC] THEN
  s2n_phwr_sim S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   s2n_phwr_flush_args k THEN
  TRY s2n_rwh_view_back_tac;;

(* The call of s2n_handshake_message_send(conn, TLS_HANDSHAKE, blocked)     *)
(* after a successful s2n_flush: out is empty (cursors 0), no alert is      *)
(* pending, the state of out, the high water mark of out, the counter       *)
(* wire_bytes_out and the record layer are as the flush left them (read at  *)
(* the state before the call)                                               *)

let s2n_phwr_hms_args =
  [`conn:int64`; `word 22:byte`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
   `fflags:byte`; `word 0:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`;
   `odata:int64`; `osize:int32`; `oalloc:int32`; `og:byte`; `word 0:int32`;
   `word 0:int32`;
   `read (memory :> bytes32(word_add conn (word 1784))) s`; `ofl:byte`;
   `[]:byte list`;
   `read (memory :> bytes64(word_add conn (word 2104))) s`;
   `iodata:int64`; `irc:int32`; `iwc:int32`; `iofl:byte`; `xl:byte list`;
   `mx:num`; `rcd:num->byte->byte list->byte list`;
   `nxt:num->byte->byte list->num`; `sa:int64`; `8`;
   `read (memory :> bytes(sa,8)) s`; `io:int64`; `iol:num`;
   `read (memory :> bytes(io,iol)) s`; `outp:num->byte list`;
   `intr:num->num`; `h:H`; `cont:int64#num->num`; `ovr:int32`; `mfl:int16`;
   `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`; `cp:int64`;
   `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`; `c:int64`;
   `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`; `tag:byte`;
   `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`; `encf:int64`;
   `a:num`; `k:byte list`; `read (memory :> bytes(ka,kl)) s`; `ka:int64`;
   `kl:num`; `aeadv:num->int64->(num#byte list)option`;
   `blkv:num->int64->num option`; `cipv:num->int64->C option`;
   `ko:num->K`;
   `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
   `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
   `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `sk:num`; `tga:int64`; `errf:int64`; `eloc:int64`; `mmf:int64`;
   `msf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

(* The implications that the case iwc != irc makes plain facts             *)

let s2n_phwr_b_facts =
  ASSUME_TAC(MATCH_MP S2N_PHWR_ADD_LE
    (CONJ (ASSUME `val(iodata:int64) + val(ihwm:int32) <= 2 EXP 64`)
          (ASSUME `val(iwc:int32) <= val(ihwm:int32)`))) THEN
  W(fun (asl,w) ->
    let ne = snd(find (fun (_,th) -> concl th = `~(iwc:int32 = irc)`) asl) in
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("==>",_),a),_) when a = concl ne ->
          MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th ne))
      | _ -> ALL_TAC) asl) THEN
  ASSUME_TAC(MATCH_MP S2N_PHWR_NOT_LT
    (ASSUME `val(word_sub (iwc:int32) irc) <= val(osize:int32)`));;

let s2n_phwr_hms_call k =
  S2N_PHWR_UNHIDE THEN
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN
     (subst [s,`s:armstate`]
       `read (W1 :> bottom_16 :> bottom_8) s = word 22`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     (subst [s,`s:armstate`]
       `read (memory :> bytelist(word_add odata (word 0):int64,0 - 0)) s = []`)
     ASSUME_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses];
      ALL_TAC]) THEN
  S2N_PHWR_SUB_TAC (s2n_phwr_ex,
    S2N_HANDSHAKE_MESSAGE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   s2n_phwr_hms_args k THEN
  TRY s2n_rwh_view_back_tac;;

(* The call of s2n_stuffer_wipe(&handshake.io) after s2n_handshake_message_ *)
(* send: the flags byte of handshake.io may have been changed by it, and    *)
(* its value at the call is named, as the wipe clears one bit of it         *)

let s2n_phwr_ghost_tac v t =
  X_CHOOSE_TAC v (EXISTS (mk_exists(v,mk_eq(t,v)),t) (REFL t));;

let s2n_phwr_wipe_call_b k =
  S2N_PHWR_UNHIDE THEN
  W(fun (asl,w) ->
    let s = rand w in
    s2n_phwr_ghost_tac `fl1:byte`
      (subst [s,`s:armstate`]
        `read (memory :> bytes8(word_add conn (word 1908))) s`)) THEN
  s2n_phwr_sim S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word 1872):int64`; `iodata:int64`; `ihwm:int32`;
    `fl1:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths of a non-empty message. The state sN at the return  *)
(* has the callees' facts; the goal is the postcondition of the statement    *)
(* with the facts of the heap (s2n_phwr_final). Three kinds of paths:        *)
(* success (flush, message and wipe), failure of the message (the bytes sent *)
(* by the flush, and a prefix of those of the message) and failure of the    *)
(* flush (a prefix of the bytes that it sends).                              *)
(* ------------------------------------------------------------------------- *)

let s2n_phwr_b_defs =
  [S2N_PHWR_RECORDS_APPEND; s2n_phwr_fragments_gcc13_O2;
   S2N_PHWR_FRAGMENTS_W0; s2n_records_gcc13_O2; s2n_record_state_gcc13_O2;
   s2n_flush_alerts_gcc13_O2; APPEND; APPEND_NIL; APPEND_ASSOC; LENGTH;
   LENGTH_APPEND; ADD_CLAUSES; MAP];;

let s2n_phwr_q = `bit 2 (cfl:int32) \/ bit 1 (fflags:byte)`;;

(* The AEAD context after the flush and the message: the composition of    *)
(* the two changes allowed by the contracts                                  *)

let s2n_phwr_aead_tac =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let n = lhand(lhand bod) in
    EXISTS_TAC n THEN CONJ_TAC THENL
     [REFL_TAC;
      CONJ_TAC THENL
       [s2n_rwh_aead_chain_tac; ASM_REWRITE_TAC[]]]);;

let s2n_phwr_b_ok_tac =
  ASM_CASES_TAC s2n_phwr_q THEN ASM_REWRITE_TAC s2n_phwr_b_defs THEN
  (DISJ1_TAC THEN
   (REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE; CONV_TAC WORD_BLAST; s2n_phwr_aead_tac]));;

(* The message fails after m bytes: the witness is the number of bytes of   *)
(* the flush (p and the records of the alert) and m                          *)

let s2n_phwr_fail_witness_tac =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let l = lhs bod in
    let ra = rand(rand(lhand l)) in
    let m = rand(lhand(rand l)) in
    let p = rand(rator(rand(lhand l))) in
    let lp = mk_comb(`LENGTH:byte list->num`,p)
    and lra = mk_comb(`LENGTH:byte list->num`,ra) in
    EXISTS_TAC (mk_binop `(+):num->num->num` lp
                 (mk_binop `(+):num->num->num` lra m)));;

let s2n_phwr_b_msgfail_tac =
  DISJ2_TAC THEN s2n_phwr_fail_witness_tac THEN
  ASM_CASES_TAC s2n_phwr_q THEN
  ASM_REWRITE_TAC (S2N_PHWR_SUB_LIST_APPEND_RIGHT :: s2n_phwr_b_defs);;

(* The flush fails after m bytes of p and the records of the alert         *)

let s2n_phwr_b_flushfail_tac =
  DISJ2_TAC THEN EXISTS_TAC `m:num` THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "<=" (concl th) &&
                                          lhand(concl th) = `m:num`)) THEN
  ASM_CASES_TAC s2n_phwr_q THEN
  ASM_REWRITE_TAC s2n_phwr_b_defs THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SUB_LIST_APPEND_LEFT THEN ASM_REWRITE_TAC[LENGTH_APPEND];;

(* ------------------------------------------------------------------------- *)
(* The path of a non-empty message: s2n_flush, s2n_handshake_message_send    *)
(* and s2n_stuffer_wipe, with the three kinds of ends.                       *)
(* ------------------------------------------------------------------------- *)

let s2n_phwr_run_b = S2N_RUN_TAC (s2n_phwr_ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> s2n_phwr_cs [`pc:num`; `read X30 s`] k);
    layout "s2n_flush", s2n_phwr_flush_call;
    layout "s2n_handshake_message_send", s2n_phwr_hms_call;
    layout "s2n_stuffer_wipe", s2n_phwr_wipe_call_b]);;

let s2n_phwr_b_open =
  REWRITE_TAC[EQF_INTRO (ASSUME `~(iwc:int32 = irc)`)] THEN
  s2n_rwh_view_ghost_tac THEN s2n_phwr_b_facts THEN S2N_PHWR_HIDE;;

let S2N_PHWR_CASE_B_TAC =
  s2n_phwr_b_open THEN s2n_phwr_run_b THEN
  S2N_PC_TAC [VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
  s2n_phwr_run_b THEN S2N_PHWR_UNHIDE THEN s2n_phwr_final THEN
  FIRST [s2n_phwr_b_ok_tac THEN NO_TAC;
         s2n_phwr_b_msgfail_tac THEN NO_TAC;
         s2n_phwr_b_flushfail_tac THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
   (S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    S2N_PHWR_INTRO_TAC THEN S2N_PHWR_PREP_TAC THEN
    S2N_PHWR_IO_NONZERO_TAC THEN
    ASM_CASES_TAC `iwc:int32 = irc` THENL
     [S2N_PHWR_CASE_A_TAC; S2N_PHWR_CASE_B_TAC]);;
