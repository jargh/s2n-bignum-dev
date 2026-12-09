(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_key_schedule_ws_spec.ml: that of       *)
(* s2n_server_key_schedule_proof.ml with the record pointers, IVs and        *)
(* sequence numbers of the modes that no key names carried from the entry to *)
(* the end (the calls of s2n_tls13_key_schedule_set_key write the fields of  *)
(* their own mode only), and the decoders pkv and kv of AWS-LC's region kept *)
(* by the calls of s2n_tls13_key_schedule_set_key_ws_spec.ml. Split on the   *)
(* NULL test, on the mode md (0 or 1, substituted), on the message type mt   *)
(* (SERVER_HELLO, SERVER_FINISHED, END_OF_EARLY_DATA, CLIENT_FINISHED or     *)
(* another) and for SERVER_FINISHED on the early data, so that keys is an    *)
(* explicit list on each path. The stack pointer is the bottom of the fixed  *)
(* part of the stack region (WORD_FORALL_OFFSET_TAC 1888): the frame of the  *)
(* function is at 1856, the window of s2n_tls13_key_schedule_set_key (sk +   *)
(* 1856 bytes) and the 32 bytes of s2n_handshake_type_check_tls13_flag at    *)
(* 1824 below it. The calls of set_key split on their outcomes; before a     *)
(* second call the AEAD context of its mode is still one by the frame of the *)
(* first, at the end the frames of the two calls are composed (COMPOSE), and *)
(* the record pointer, the IV and the sequence number that the first call    *)
(* wrote are kept by the second, whose frame has only the fields of the      *)
(* other mode. Last, the lemma that the theorem gives the contract           *)
(* s2n_key_schedule_contract_gcc13_O2 of the key schedule update (see        *)
(* s2n_tls13_key_schedule_update_spec.ml), and the committed statement as a  *)
(* corollary.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_set_key_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_schedule_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_key_schedule"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the message types are below 2 EXP 32 and their comparisons (as in *)
(* s2n_is_early_data_io_proof.ml), the two modes, the length of the digests  *)
(* of the PRFs of TLS 1.3, and the frames of two calls of set_key composed.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_TYPE_BOUND = prove
 (`!sm hs t k. k < 32
               ==> s2n_conn_message_type_gcc13_O2 sm hs t k < 2 EXP 32`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
    REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2; MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_SKW_EQ = prove
 (`!e k. e < 2 EXP 32 /\ k < 2 EXP 32
         ==> (val(word_sub (word_zx (word e:int64):int32) (word k)) = 0 <=>
              e = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `e MOD 2 EXP 64 = e` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `e < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 32 = 32`] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_SKW_MODE_CASES = prove
 (`!md:int32. val md <= 1 ==> md = word 0 \/ md = word 1`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_SKW_HL = prove
 (`!prf:int32. val prf = 4 \/ val prf = 5
               ==> EL (val prf) s2n_hmac_digest_sizes_gcc13_O2 <= 48 /\
                   ~(EL (val prf) s2n_hmac_digest_sizes_gcc13_O2 = 0)`,
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SKW_COMPOSE = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) m m1 m2 a1 a2.
     (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs) /\
     (!p. ~(p = a1) ==> aeadv m1 p = aeadv m p) /\
     (!q a bs. ~(q = word 0) /\ mdr m1 q a bs ==> mdr m2 q a bs) /\
     (!p. ~(p = a2) ==> aeadv m2 p = aeadv m1 p) /\
     ~(a1 = a2)
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m2 q a bs) /\
         (!p. ~(p = a1) /\ ~(p = a2) ==> aeadv m2 p = aeadv m p) /\
         aeadv m2 a1 = aeadv m1 a1`,
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Stack regions of symbolic size (from                                      *)
(* s2n_tls13_key_schedule_set_key_proof.ml): CONTAINED_TAC for contained     *)
(* (a,m) (b,n) with a and b sums and differences of a common base, numerals  *)
(* and sk; SUBREGION and SUBSTACK_TAC k k' for the facts about the window    *)
(* (sp - sk,sk + k') from those about (sp - sk,sk + k); REBASE for a callee  *)
(* at sp + k; STACK_TAC n d for the bound sk + n <= 2 EXP 64 and the frame   *)
(* at sp + d apart from the window below it.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_CONTAINED_TAC =
  let skv = `sk:num` in
  let rec off t =
    match t with
      Comb(Comb(Const("word_add",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b1 <> None && b2 <> None then failwith "off" else
        ((if b1 = None then b2 else b1), c1 + c2, e1 + e2)
    | Comb(Comb(Const("word_sub",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b2 <> None then failwith "off" else (b1, c1 - c2, e1 - e2)
    | Comb(Const("word",_),n) ->
        if is_numeral n then (None, dest_small_numeral n, 0)
        else if n = skv then (None, 0, 1)
        else (match n with
                Comb(Comb(Const("+",_),x),y) when x = skv && is_numeral y ->
                  (None, dest_small_numeral y, 1)
              | _ -> failwith "off")
    | Var(_,_) -> (Some t, 0, 0)
    | _ -> failwith "off" in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let (ba,ca,ea) = off a and (bb,cb,eb) = off b in
        if ba <> bb then failwith "S2N_SKW_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_SKW_CONTAINED_TAC" else
        let t = if e = 0 then mk_small_numeral c
                else mk_binop `(+):num->num->num` skv (mk_small_numeral c) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(`word:num->int64`,t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_SKW_CONTAINED_TAC");;

let S2N_SKW_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_SKW_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_SKW_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_SKW_SUBSTACK_TAC k k' =
  let mk_region j =
    mk_pair(`word_sub stackpointer (word sk):int64`,
            mk_binop `(+):num->num->num` `sk:num`
                     (mk_small_numeral j)) in
  let big = mk_region k and small = mk_region k' in
  let le =
    ARITH_RULE(mk_binop `(<=):num->num->bool` (rand small) (rand big)) in
  ASSUM_LIST(fun ths ->
    let left th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),_) when a = big ->
          MATCH_MP S2N_SKW_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_SKW_FLIP (MATCH_MP S2N_SKW_SUBREGION
                         (CONJ (S2N_SKW_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_SKW_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_SKW_STACK_BOUND = prove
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

let S2N_SKW_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_SKW_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_SKW_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The fact read wr s = v for a 32-bit register at the current state, the    *)
(* value of a component in the assumptions, and the removal of the facts     *)
(* about a callee's window after its call (as in                             *)
(* s2n_tls13_key_schedule_set_key_proof.ml).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_SKW_VALUE asl c s =
  let l = mk_comb(c,s) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                      asl)));;

let S2N_SKW_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

(* ------------------------------------------------------------------------- *)
(* Frame subsumption for frames whose leaves have a length bounded by an     *)
(* assumption (from s2n_tls13_key_schedule_set_key_proof.ml).                *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_LEAF2_TAC =
  let cont_tac =
    S2N_SKW_CONTAINED_TAC ORELSE
    W(fun (asl,w) ->
      match w with
        Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
             Comb(Comb(Const(",",_),b),n)) when a = b ->
          MATCH_MP_TAC CONTAINED_VAL_SUB THEN
          REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE
           FIRST_ASSUM(fun th ->
             if concl th = mk_neg(mk_binop `(<):num->num->bool` n m)
             then MP_TAC th THEN ARITH_TAC else NO_TAC))
      | _ -> NO_TAC) in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_SKW_SUBSUMED2_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> S2N_SKW_LEAF2_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_SKW_FRAME2_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_SKW_SUBSUMED2_TAC;;

(* ------------------------------------------------------------------------- *)
(* The pc-relative form of the GOT slot of __tls_get_addr, the only memory   *)
(* the code itself reads relative to pc (in the PLT stub); the callees take  *)
(* the other facts in the form word(pc + n) (from                            *)
(* s2n_tls13_key_schedule_set_key_proof.ml).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_PCREL_TAC =
  let wth = INST_TYPE [`:64`,`:N`] WORD_ADD in
  let g = mk_small_numeral(layout "got_tls_get_addr") in
  let conv t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),k))
        when k = g -> REWR_CONV wth t
    | _ -> failwith "S2N_SKW_PCREL_TAC" in
  let is_memfact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),
                 Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
     | _ -> false) &&
    can (find_term (fun t -> can conv t)) (lhand tm) in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      if is_memfact (concl th)
      then ASSUME_TAC(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV conv)) th)
      else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The calls. SK_TH: the theorem of s2n_tls13_key_schedule_set_key for the   *)
(* secret type tyv and the mode mdv, at the stack pointer of the call (sp +  *)
(* 1856), with the numerals reduced as in the assumptions. SK_TAC: its call  *)
(* with the connection mode cmv, the slot slotv and the secret svv, with the *)
(* facts about its window added before the call and removed after it.        *)
(* AEAD_TAC: for a second call, the context actx of its mode (still an AEAD  *)
(* context) in the memory after the first call. SK_HANDLER: the call for the *)
(* values of w1 and w2, with the slot of that pair in the list slots.        *)
(* FLAG_TAC: s2n_handshake_type_check_tls13_flag(conn, WITH_EARLY_DATA).     *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_SK_TH tyv mdv =
  let th = S2N_SKW_REBASE 1856
   S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th)) in
  let tv = find (fun v -> fst(dest_var v) = "ty") vs
  and mv = find (fun v -> fst(dest_var v) = "md") vs in
  GENL (filter (fun v -> v <> tv && v <> mv) vs)
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[ARITH_EQ]
       (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)
         (INST [tyv,tv; mdv,mv] (SPEC_ALL th)))));;

let S2N_SKW_AWS =
  [`tga:int64`; `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
   `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
   `mmf:int64`; `msf:int64`; `agf5:int64`; `agf6:int64`; `agf7:int64`;
   `itf:int64`; `sk:num`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
   `aeadv:num->int64->(num#byte list)option`;
   `blkv:num->int64->num option`; `cipv:num->int64->C option`;
   `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_SKW_SK_TAC tyv mdv cmv slotv svv k =
  let ex = S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_EXEC
  and lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  S2N_SKW_WREG_TAC `read W1` tyv THEN S2N_SKW_WREG_TAC `read W2` mdv THEN
  S2N_SKW_SUBSTACK_TAC 1888 1856 THEN
  S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_SKW_SK_TH tyv mdv)
   ([`conn:int64`; `sec:int64`; `cs:int64`; `ra:int64`; `ciph:int64`;
     `prf:int32`; `kms:byte`; `est:int32`; slotv; svv; cmv;
     `fenc:int64`; `fdec:int64`; `calg:num`; `actxc:int64`; `actxs:int64`;
     `fips:byte`; `mds:num->int64`; `H:num->byte list->byte list`;
     `HL:num->num`; `read (memory :> bytes(ka,kl)) s`; `pc:num`;
     `read X30 s`; `stackpointer:int64`] @ S2N_SKW_AWS @
    [`pkv:num->int64->num option`; `kv:num->int64->kex_obj option`]) k THEN
  S2N_SKW_DROP_TAC `word_sub (stackpointer:int64) (word sk),sk + 1856`;;

let S2N_SKW_AEAD_TAC actx =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_frame th =
      match concl th with
        Comb(Const("!",_),Abs(p,Comb(Comb(Const("==>",_),
             Comb(Const("~",_),Comb(Comb(Const("=",_),p'),a))),
             Comb(Comb(Const("=",_),Comb(Comb(Var("aeadv",_),_),_)),_))))
          -> p' = p && not(a = actx)
      | _ -> false in
    match filter is_frame ths with
      [] -> ALL_TAC
    | fth::_ ->
        let a = rand(dest_neg(lhand(snd(dest_forall(concl fth))))) in
        let neq = find (fun th -> concl th = mk_neg(mk_eq(actx,a)) ||
                                  concl th = mk_neg(mk_eq(a,actx))) ths in
        let neq' = if concl neq = mk_neg(mk_eq(actx,a)) then neq
                   else GSYM neq in
        let eq1 = MP (SPEC actx fth) neq' in
        let nz = find (fun th -> match concl th with
            Comb(Const("~",_),Comb(Comb(Const("=",_),l),_)) ->
              l = rhs(concl eq1)
          | _ -> false) ths in
        ASSUME_TAC(REWRITE_RULE[GSYM eq1] nz));;

let S2N_SKW_SK_HANDLER cmv slots k =
  W(fun (asl,w) ->
    let s = rand w in
    let x1 = S2N_SKW_VALUE asl `read X1:armstate->int64` s
    and x2 = S2N_SKW_VALUE asl `read X2:armstate->int64` s in
    let red t = rhs(concl((WORD_REDUCE_CONV ORELSEC REFL) t)) in
    let tyv = red(mk_comb(`word_zx:int64->int32`,x1))
    and mdv = red(mk_comb(`word_zx:int64->int32`,x2)) in
    let slotv = assoc (tyv,mdv) slots in
    let svv = list_mk_comb(`secret:int32->int32->byte list`,[tyv;mdv]) in
    let actx = if mdv = `word 1:int32` then `actxc:int64`
               else `actxs:int64` in
    S2N_SKW_AEAD_TAC actx THEN
    S2N_SKW_SK_TAC tyv mdv cmv slotv svv k);;

let S2N_SKW_FLAG_TAC cmv k =
  let ex = S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_EXEC
  and lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  S2N_SKW_WREG_TAC `read W1` `word 64:int32` THEN
  S2N_SUBROUTINE_SIM_TAC
   (lth,ex,
    S2N_HANDSHAKE_TYPE_CHECK_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `word 64:int32`; `actual:byte`; cmv; `cv:byte`; `sv:byte`;
    `htype:int32`; `pc:num`; `read X30 s`;
    `word_add stackpointer (word 1856):int64`] k;;

let S2N_SKW_RUN_TAC cmv slots =
  let ex = S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_EXEC
  and lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cst = S2N_CALCULATE_STACKTRACE_TAC ex
  and mtt = S2N_SUBROUTINE_SIM_TAC (lth,ex,
    S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cst [`pc:num`; `read X30 s`] k);
    layout "s2n_conn_get_current_message_type",
    (fun k -> mtt [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`;
                   `hs12:num`; `pc:num`; `read X30 s`] k);
    layout "s2n_tls13_key_schedule_set_key", S2N_SKW_SK_HANDLER cmv slots;
    layout "s2n_handshake_type_check_tls13_flag", S2N_SKW_FLAG_TAC cmv]);;

(* ------------------------------------------------------------------------- *)
(* The setup, the cases and the preparation of a path. CONN_TAC: the facts   *)
(* for a non-NULL conn and the cases of the mode; MT_TAC: the message type   *)
(* mt; KEYS_TAC: keys as the explicit list of a case, substituted, and the   *)
(* hypotheses for it; PREP_TAC: the length hl, the slots of the calls (as    *)
(* variables, for NONOVERLAPPING_TAC), the facts about the stack, the        *)
(* preserved registers and the start, with the sums of numerals of the       *)
(* addresses folded as in SK_TH.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `md:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `actual:byte`; `cv:byte`; `sv:byte`;
    `keys:(int32#int32)list`; `sec:int64`; `cs:int64`; `ra:int64`;
    `ciph:int64`; `prf:int32`; `kms:byte`; `est:int32`; `fenc:int64`;
    `fdec:int64`; `calg:num`; `actxc:int64`; `actxs:int64`; `fips:byte`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `slot:int32->int32->int64`;
    `secret:int32->int32->byte list`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1888 THEN
  MAP_EVERY X_GEN_TAC
   (`stackpointer:int64`::(S2N_SKW_AWS @
    [`cptr0:int64`; `sptr0:int64`; `civ0:byte list`; `siv0:byte list`;
     `cseq0:int64`; `sseq0:int64`; `pkv:num->int64->num option`;
     `kv:num->int64->kex_obj option`])) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_SKW_CONN_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(conn:int64 = word 0)`
    then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC]) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
                MATCH_MP S2N_SKW_MODE_CASES);;

let S2N_SKW_MT_TAC =
  ABBREV_TAC `mt = s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
                     (val(mn:int32))` THEN
  (SUBGOAL_THEN `mt < 2 EXP 32` ASSUME_TAC THENL
   [EXPAND_TAC "mt" THEN MATCH_MP_TAC S2N_SKW_TYPE_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]);;

let S2N_SKW_NUM_CONV =
  DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
  REWRITE_CONV[ARITH_EQ] THENC DEPTH_CONV NUM_SUB_CONV;;

let S2N_SKW_KEYS_TAC =
  let is_case tm =
    let t = if is_neg tm then dest_neg tm else tm in
    not(free_in `keys:(int32#int32)list` t) &&
    ((is_eq t && lhand t = `mt:num`) ||
     free_in `word_and (word 64) (htype:int32)` t) in
  let is_keys tm =
    is_eq tm && rand tm = `keys:(int32#int32)list` in
  let is_keys_imp tm =
    is_imp tm && is_neg(lhand tm) &&
    (match dest_neg(lhand tm) with
       Comb(Comb(Const("=",_),_),Const("NIL",_)) -> true
     | _ -> false) in
  W(fun (asl,w) ->
    let cases = filter (is_case o concl) (map snd asl) in
    FIRST_X_ASSUM(fun th ->
      if is_keys(concl th) then
        SUBST_ALL_TAC(SYM(CONV_RULE(LAND_CONV
         (REWRITE_CONV(s2n_server_key_schedule_keys_gcc13_O2::cases) THENC
          S2N_SKW_NUM_CONV)) th))
      else NO_TAC)) THEN
  REWRITE_TAC[NOT_CONS_NIL; ALL; LAST] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC S2N_SKW_NUM_CONV THEN
  FIRST_X_ASSUM(fun th ->
    if is_keys_imp(concl th) then MP_TAC th else NO_TAC) THEN
  REWRITE_TAC[NOT_CONS_NIL; ALL; MAP] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC S2N_SKW_NUM_CONV THEN
  TRY(DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)));;

let S2N_SKW_START_TAC =
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1888):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  S2N_SKW_STACK_TAC 1888 1856 THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      if can (find_term (fun t -> match t with
                Comb(Comb(Const("word_add",_),_),Comb(Const("word",_),n))
                  -> n = `0` | _ -> false)) (concl th) &&
         is_eq(concl th)
      then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC) ths) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_SKW_PCREL_TAC;;

let S2N_SKW_PREP_TAC slots =
  FIRST_ASSUM(fun th ->
    if concl th = `val(prf:int32) = 4 \/ val prf = 5`
    then STRIP_ASSUME_TAC(MATCH_MP S2N_SKW_HL th) else NO_TAC) THEN
  ABBREV_TAC `hl = EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2` THEN
  MAP_EVERY (fun ((t,d),v) ->
    ABBREV_TAC(mk_eq(v,list_mk_comb(`slot:int32->int32->int64`,[t;d]))))
   slots THEN
  S2N_SKW_START_TAC;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frames of two calls composed (COMPOSE_TAC), then   *)
(* the frame, the memory of AWS-LC (the value at the end as the witness) and *)
(* the rest of the postcondition.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_COMPOSE_TAC =
  let mpat = `!q a bs. ~(q = word 0) /\
                       (mdr:num->int64->num->byte list->bool) x q a bs
                       ==> mdr y q a bs`
  and apat = `!p. ~(p = a:int64)
                  ==> (aeadv:num->int64->(num#byte list)option) y p =
                      aeadv x p` in
  let vx = `x:num` and vy = `y:num` and va = `a:int64` in
  W(fun (asl,w) ->
    let ths = map snd asl in
    let msteps = mapfilter (fun th ->
      let i = term_match [] mpat (concl th) in
      (instantiate i vx,instantiate i vy,th)) ths
    and asteps = mapfilter (fun th ->
      let i = term_match [] apat (concl th) in
      (instantiate i vx,instantiate i vy,instantiate i va,th)) ths in
    match msteps with
      [(x1,y1,t1);(x2,y2,t2)] ->
        let (m0,m1,f1),(_,m2,f2) =
          if y1 = x2 then (x1,y1,t1),(x2,y2,t2) else (x2,y2,t2),(x1,y1,t1) in
        let (_,_,a1,g1) = find (fun (x,y,_,_) -> x = m0 && y = m1) asteps
        and (_,_,a2,g2) = find (fun (x,y,_,_) -> x = m1 && y = m2) asteps in
        let neq =
          try find (fun th -> concl th = mk_neg(mk_eq(a1,a2))) ths
          with Failure _ ->
            GSYM(find (fun th -> concl th = mk_neg(mk_eq(a2,a1))) ths) in
        STRIP_ASSUME_TAC(MATCH_MP S2N_SKW_COMPOSE
          (end_itlist CONJ [f1; g1; f2; g2; neq]))
    | _ -> ALL_TAC);;

let S2N_SKW_KA_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let x,body = dest_exists w in
    let c1 = fst(dest_conj body) in
    if is_eq c1 && rand c1 = x then
      let v = lhand c1 in
      let is_frame th =
        match concl th with
          Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),_),
               Comb(Comb(Const("=",_),Comb(Comb(Var("aeadv",_),v'),_)),_))))
            -> v' = v
        | _ -> false in
      let fths = filter is_frame (map snd asl) in
      EXISTS_TAC v THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY MP_TAC fths THEN MESON_TAC[]
    else NO_TAC);;

let S2N_SKW_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN S2N_SKW_COMPOSE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_SKW_FRAME2_TAC;
         S2N_SKW_KA_TAC;
         CONV_TAC WORD_RULE;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The paths. NULL_TAC: the error report for a NULL conn. NOKEYS_TAC: the    *)
(* message types with no call (the four comparisons resolved by EQ).         *)
(* PATH_TAC: a path with calls, for the mode cmv and the slots of its pairs. *)
(* MD_TAC: the paths of the mode cmv, with peer its other value.             *)
(* ------------------------------------------------------------------------- *)

let S2N_SKW_NULL_TAC =
  S2N_SKW_START_TAC THEN S2N_SKW_RUN_TAC `word 0:int32` [] THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_SKW_NOKEYS_TAC =
  let eqs = map (fun k ->
    let kt = mk_small_numeral k in
    MP (SPECL [`mt:num`; kt] S2N_SKW_EQ)
       (CONJ (ASSUME `mt < 2 EXP 32`)
             (EQT_ELIM(NUM_REDUCE_CONV
               (mk_binop `(<):num->num->bool` kt `2 EXP 32`)))))
   [1; 15; 19; 13] in
  let rec drive n =
    if n = 0 then ALL_TAC else
    S2N_SKW_RUN_TAC `word 0:int32` [] THEN
    W(fun (asl,w) ->
      let pc = S2N_SKW_VALUE asl `read PC:armstate->int64` (rand w) in
      if is_cond pc then S2N_PC_TAC eqs THEN drive (n - 1)
      else ALL_TAC) in
  S2N_SKW_START_TAC THEN drive 5 THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_SKW_PATH_TAC cmv slots =
  S2N_SKW_PREP_TAC slots THEN S2N_SKW_RUN_TAC cmv slots THEN S2N_SKW_END_TAC;;

let S2N_SKW_MD_TAC cmv pv =
  let path = S2N_SKW_PATH_TAC cmv in
  let w k = mk_comb(`word:num->int32`,mk_small_numeral k) in
  let early = subst [cmv,`md:int32`]
   `33 < val(s2n_connection_protocol_version_gcc13_O2 actual md cv sv) /\
    ~(word_and (word 64) (htype:int32) = word 0)` in
  S2N_SKW_MT_TAC THEN
  ASM_CASES_TAC `mt = SERVER_HELLO` THENL
   [S2N_SKW_KEYS_TAC THEN path [(w 2,cmv),`sl1:int64`]; ALL_TAC] THEN
  ASM_CASES_TAC `mt = SERVER_FINISHED` THENL
   [ASM_CASES_TAC early THEN S2N_SKW_KEYS_TAC THENL
     [path [(w 3,cmv),`sl1:int64`; (w 1,pv),`sl2:int64`];
      path [(w 3,cmv),`sl1:int64`; (w 2,pv),`sl2:int64`]];
    ALL_TAC] THEN
  ASM_CASES_TAC `mt = END_OF_EARLY_DATA` THENL
   [S2N_SKW_KEYS_TAC THEN path [(w 2,pv),`sl1:int64`]; ALL_TAC] THEN
  ASM_CASES_TAC `mt = CLIENT_FINISHED` THENL
   [S2N_SKW_KEYS_TAC THEN path [(w 3,pv),`sl1:int64`]; ALL_TAC] THEN
  S2N_SKW_KEYS_TAC THEN S2N_SKW_NOKEYS_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SKW_SETUP_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SKW_NULL_TAC; ALL_TAC] THEN
  S2N_SKW_CONN_TAC THENL
   [S2N_SKW_MD_TAC `word 0:int32` `word 1:int32`;
    S2N_SKW_MD_TAC `word 1:int32` `word 0:int32`]);;

(* ------------------------------------------------------------------------- *)
(* The contract s2n_key_schedule_contract_gcc13_O2 of the key schedules of   *)
(* s2n_tls13_key_schedule_update_spec.ml for s2n_server_key_schedule: the    *)
(* window of sk + 1888 bytes apart from the regions nl that the hypotheses   *)
(* about the stack name (the image, the data, the thread-local block,        *)
(* (ea,el), (ka,kl), the address 0, the connection, its crypto parameters,   *)
(* their cipher suite, its record algorithm and cipher, and the secrets of   *)
(* keys), ws the regions of the frame for a nonempty keys, P the             *)
(* precondition after x0 and Q r the postcondition with the result r in w0   *)
(* in place of x0. The statement is built from that of the theorem: its      *)
(* hypotheses without those about the stack, then the contract.              *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_CONTRACT_STMT =
  let stmt =
    S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,body = strip_forall stmt in
  let hyps,ens = dest_imp body in
  let spv = `stackpointer:int64` and rav = `returnaddress:int64` in
  let stack = `word_sub (stackpointer:int64) (word(sk + 1888)),sk + 1888` in
  let rec strip tm =
    match tm with
      Comb(Comb(Const("aligned",_),_),x) when x = spv -> `T`
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
        when r = stack -> `T`
    | Comb(Comb(Const("ALL",_) as a,(Comb(Const("nonoverlapping",_),_) as p)),
           l) when is_list l ->
        mk_comb(mk_comb(a,p),
                mk_list(filter ((<>) stack) (dest_list l),type_of stack))
    | Comb(f,x) -> mk_comb(strip f,strip x)
    | Abs(v,b) -> mk_abs(v,strip b)
    | _ -> tm in
  let hyps' = rhs(concl(REWRITE_CONV[] (strip hyps))) in
  let _ = if free_in spv hyps' then failwith "CONTRACT_STMT: stack" in
  let pre,post = match ens with
      Comb(Comb(Comb(Comb(Const("ensures",_),_),p),q),_) -> p,q
    | _ -> failwith "CONTRACT_STMT" in
  let s,pbody = dest_abs pre in
  let rest = funpow 5 (rand) pbody in
  let s',qbody = dest_abs post in
  let rv = `r:int32` in
  let qbody' = subst [mk_eq(rv,`word 0:int32`),`read X0 s = word 0`;
                      mk_eq(rv,`word 4294967295:int32`),
                      `read X0 s = word 4294967295`] (rand qbody) in
  let nl = `APPEND [word pc,libs2n_size;
                    word(pc + libs2n_data),libs2n_data_size;
                    tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
                    conn,s2n_connection_size; sec,s2n_crypto_parameters_size;
                    cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
                    ciph,s2n_cipher_size]
                   (MAP (\(ty,d). (slot:int32->int32->int64) ty d,
                          EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2)
                        keys)`
  and ws = `[word_add (conn:int64) (word s2n_connection__client),16;
             word_add (sec:int64)
               (word s2n_crypto_parameters__client_implicit_iv),48;
             ka:int64,kl:num; tlsb:int64,libs2n_tls_size]` in
  let c = list_mk_comb(`s2n_key_schedule_contract_gcc13_O2`,
           [`word(pc + s2n_server_key_schedule):int64`; `sk + 1888`;
            `pc:num`; `conn:int64`; nl; ws; mk_abs(s,rest);
            mk_abs(rv,mk_abs(s',qbody'))]) in
  list_mk_forall(filter (fun v -> v <> spv && v <> rav) vs,
                 mk_imp(hyps',c));;

let S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_CONTRACT = prove
 (S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_CONTRACT_STMT,
  let vs = fst(strip_forall
    S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT) in
  let pre_tac = GEN_TAC THEN REWRITE_TAC[] in
  let post_tac =
    GEN_TAC THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_CASES_TAC `keys:(int32#int32)list = []` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV in
  let frame_tac =
    REWRITE_TAC[MAP; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT COND_CASES_TAC THEN S2N_SKW_SUBSUMED2_TAC in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (ASSUME_TAC o REWRITE_RULE[ALL]) (CONJUNCTS th)) THEN
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN STRIP_TAC THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),_) ->
          ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th)
      | _ -> ALL_TAC) ths) THEN
  MP_TAC(SPECL vs S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  THEN ANTS_TAC THENL [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    match concl th with
      Comb(Comb(Comb(Comb(Const("ensures",_),_),p),q),c) ->
        MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC c THEN
        CONJ_TAC THENL
         [frame_tac;
          MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
          MAP_EVERY EXISTS_TAC [p; q] THEN REWRITE_TAC[th] THEN
          TRY(CONJ_TAC THENL [pre_tac; ALL_TAC]) THEN post_tac]
    | _ -> failwith "S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_CONTRACT"));;

(* ------------------------------------------------------------------------- *)
(* The committed statement of s2n_server_key_schedule_spec.ml from the       *)
(* theorem: pkv and kv the functions with the value NONE make the four new   *)
(* ties true, the ghosts of the six fields are the values read at the entry  *)
(* (instantiated at the state of the precondition), and the conjuncts about  *)
(* them and about pkv and kv are dropped.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  let stmt =
    S2N_SERVER_KEY_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs = fst(strip_forall stmt) in
  let pk = `(\m p. NONE):num->int64->num option`
  and kk = `(\m p. NONE):num->int64->kex_obj option` in
  let rds = map (fun t -> mk_comb(t,`s:armstate`))
   [`read (memory :> bytes64(word_add conn (word s2n_connection__client)))`;
    `read (memory :> bytes64(word_add conn (word s2n_connection__server)))`;
    `read (memory :> bytelist(word_add sec
       (word s2n_crypto_parameters__client_implicit_iv),12))`;
    `read (memory :> bytelist(word_add sec
       (word s2n_crypto_parameters__server_implicit_iv),12))`;
    `read (memory :> bytes64(word_add sec
       (word s2n_crypto_parameters__client_sequence_number)))`;
    `read (memory :> bytes64(word_add sec
       (word s2n_crypto_parameters__server_sequence_number)))`] in
  prove(stmt,
    MAP_EVERY X_GEN_TAC vs THEN DISCH_TAC THEN
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL (vs @ rds @ [pk; kk])
      S2N_SERVER_KEY_SCHEDULE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[]) THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    GEN_TAC THEN BETA_TAC THEN
    ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `keys:(int32#int32)list = []` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `m':num` THEN
    ASM_REWRITE_TAC[]);;
