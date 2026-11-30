(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_tls13_generate_unsigned_cert_verify_content_spec.ml. The hash         *)
(* algorithm ha of the PRF stays symbolic (one path for all the algorithms): *)
(* the handshake hashes are split at the initial state into the memory of    *)
(* the seven transcript states, carried as a fact for any state with the     *)
(* same 440 bytes at hs (s2n_guc_states_mem), their relations                *)
(* (s2n_guc_states_rel), and the workspace's context; the state of ha is     *)
(* taken from that fact at the call of s2n_handshake_copy_hash_state, and    *)
(* the representation is rebuilt at the end (S2N_GUC_HH_REBUILD) with the    *)
(* composed frame of AWS-LC's region. The callees' theorems are instantiated *)
(* in full and reduced with the facts val(word ha) = ha, 1 <= ha <= 7 and 16 *)
(* <= HL ha <= 64. s2n_stuffer_alloc goes through the heap with the tactics  *)
(* of utils/alloc_call.ml (copies of the helpers of                          *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml, and the snapshot frame tactic *)
(* for writes inside a live block of                                         *)
(* s2n_quic_write_handshake_message_proof.ml); the three writes of           *)
(* s2n_stuffer_write_bytes make the content, from the strings of the image   *)
(* and the digest. The paths: s2n_tls13_keys_from_conn, the copy, the digest *)
(* or the allocation fails, or the content is made, for the client (mode 1)  *)
(* or the server.                                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_generate_unsigned_cert_verify_content_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_tls13_generate_unsigned_cert_verify_content"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes as the memory of the seven transcript states (the    *)
(* hash states of the algorithms 1 to 7, in the first 392 of 440 bytes at    *)
(* hs), their relations, the workspace and the distinct contexts; the memory *)
(* part only depends on the 440 bytes.                                       *)
(* ------------------------------------------------------------------------- *)

(* Bytes inside a range that two states agree on                             *)

let S2N_GUC_SUBBYTES = prove
 (`!(a:int64) n k l (s:armstate) s'.
     k + l <= n /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(word_add a (word k),l)) s' =
         read (memory :> bytes(word_add a (word k),l)) s`,
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* The bytesN of memory as words of bytes                                    *)

let S2N_GUC_READ_WORDS = prove
 (`!(x:int64) s.
     read (memory :> bytes64 x) s = word(read (memory :> bytes(x,8)) s) /\
     read (memory :> bytes32 x) s = word(read (memory :> bytes(x,4)) s) /\
     read (memory :> bytes8 x) s = word(read (memory :> bytes(x,1)) s)`,
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE; asword;
              through; read]);;

(* A property of the algorithms 1 to 7                                       *)

let S2N_GUC_SEVEN = prove
 (`!P. (!a. 1 <= a /\ a <= 7 ==> P a) <=>
       P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC;
    STRIP_TAC THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7`
     (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]]);;

(* The memory of the seven transcript states                                 *)

let s2n_guc_states_mem = new_definition
 `s2n_guc_states_mem (pc:num) (hs:int64) (ctx:num->int64)
     (bss:num->byte list) (s:armstate) <=>
    !a. 1 <= a /\ a <= 7
        ==> read (memory :> bytes64(word_add hs (word(56 * (a - 1))))) s =
            word(pc + data_s2n_evp_hash) /\
            read (memory :> bytes32(word_add hs (word(56 * (a - 1) + 8)))) s =
            word a /\
            read (memory :> bytes8(word_add hs (word(56 * (a - 1) + 12)))) s =
            word 1 /\
            read (memory :> bytes64(word_add hs (word(56 * (a - 1) + 16))))
                 s = word(LENGTH(bss a)) /\
            read (memory :> bytes64(word_add hs (word(56 * (a - 1) + 32))))
                 s = ctx a`;;

(* The pure facts of the seven transcript states, at the contents m of AWS-  *)
(* LC's region                                                               *)

let s2n_guc_states_rel = new_definition
 `s2n_guc_states_rel (mds:num->int64) (mdr:num->int64->num->byte list->bool)
     (m:num) (ctx:num->int64) (bss:num->byte list) <=>
    !a. 1 <= a /\ a <= 7
        ==> LENGTH(bss a) < 2 EXP 64 /\ ~(ctx a = word 0) /\
            mdr m (ctx a) a (bss a) /\ ~(mds a = word 0) /\
            mdr m (ctx a) 0 []`;;

(* The handshake hashes as these parts, the workspace and the distinct       *)
(* contexts                                                                  *)

let S2N_GUC_HH_SPLIT = prove
 (`!pc mds mdr m hs ctx bss wa wr s.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s <=>
     s2n_guc_states_mem pc hs ctx bss s /\
     s2n_guc_states_rel mds mdr m ctx bss /\
     s2n_hash_state_gcc13_O2 pc mds mdr m (word_add hs (word 440)) (ctx 0)
       wa wr (bss 0) s /\
     PAIRWISE (\x y. ~(x = y)) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2; s2n_guc_states_mem;
              s2n_guc_states_rel; S2N_GUC_SEVEN] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2; WORD_ADD_0; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The memory of the transcript states depends only on the 440 bytes at hs   *)

let S2N_GUC_STATES_MEM_FRAME = prove
 (`!pc hs ctx bss s s'.
     read (memory :> bytes(hs,440)) s' = read (memory :> bytes(hs,440)) s /\
     s2n_guc_states_mem pc hs ctx bss s
     ==> s2n_guc_states_mem pc hs ctx bss s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_guc_states_mem] THEN
  ONCE_REWRITE_TAC[S2N_GUC_READ_WORDS] THEN
  STRIP_TAC THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(a' = a) /\ (b' = b) /\ (c' = c) /\ (d' = d) /\ (e' = e)
    ==> (a /\ b /\ c /\ d /\ e ==> a' /\ b' /\ c' /\ d' /\ e')`) THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_GUC_SUBBYTES THEN EXISTS_TAC `440` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* The handshake hashes at the end, with the workspace's new state and no    *)
(* bytes in it                                                               *)

let S2N_GUC_HH_REBUILD = prove
 (`!pc mds mdr m hs ctx bss wa wr s.
     s2n_guc_states_mem pc hs ctx bss s /\
     s2n_guc_states_rel mds mdr m ctx bss /\
     PAIRWISE (\x y. ~(x = y)) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) /\
     s2n_hash_state_gcc13_O2 pc mds mdr m (word_add hs (word 440)) (ctx 0)
       wa wr [] s
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx
           (\a. if a = 0 then [] else bss a) wa wr s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_GUC_HH_SPLIT] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `s2n_guc_states_mem pc hs ctx bss s` THEN
    REWRITE_TAC[s2n_guc_states_mem] THEN MATCH_MP_TAC MONO_FORALL THEN
    X_GEN_TAC `a:num` THEN ASM_CASES_TAC `a = 0` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    UNDISCH_TAC `s2n_guc_states_rel mds mdr m ctx bss` THEN
    REWRITE_TAC[s2n_guc_states_rel] THEN MATCH_MP_TAC MONO_FORALL THEN
    X_GEN_TAC `a:num` THEN ASM_CASES_TAC `a = 0` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* The workspace's context is not that of a transcript state                 *)

let S2N_GUC_CTX_NE = prove
 (`!(ctx:num->int64) a.
     PAIRWISE (\x y. ~(x = y)) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) /\
     1 <= a /\ a <= 7
     ==> ~(ctx 0 = ctx a) /\ ~(ctx a = ctx 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7`
   (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* The relations of the transcript states along a frame that keeps all but   *)
(* NULL and the workspace's context                                          *)

let S2N_GUC_STATES_REL_FRAME = prove
 (`!mds mdr (ko:num->K) m m' ctx bss.
     s2n_guc_states_rel mds mdr m ctx bss /\
     PAIRWISE (\x y. ~(x = y)) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m [word 0; ctx 0] m'
     ==> s2n_guc_states_rel mds mdr m' ctx bss`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_guc_states_rel; s2n_handshake_hashes_frame_gcc13_O2;
              MEM] THEN
  STRIP_TAC THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ctx:num->int64`; `a:num`] S2N_GUC_CTX_NE) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* Frames of several contexts: a call that works on one of them              *)

let S2N_GUC_HFRAME_EVP = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 p ps.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m1 /\
     evp_md_ctx_frame mdr ko m1 p m2 /\ MEM p ps
     ==> s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m2`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; evp_md_ctx_frame] THEN
  MESON_TAC[]);;

(* Frames of several contexts: s2n_tls13_keys_free, whose contexts are new   *)
(* or NULL                                                                   *)

let S2N_GUC_HFRAME_KEYS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 ps cs.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m1 /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 cs m2 /\
     s2n_tls13_keys_fresh_gcc13_O2 mdr m cs /\ MEM (word 0) ps
     ==> s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m2`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2;
              s2n_tls13_keys_fresh_gcc13_O2; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

(* The relation of the workspace's context across s2n_tls13_keys_free        *)

let S2N_GUC_CTX0_KEYS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m mk mn cs q.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko mk cs mn /\
     s2n_tls13_keys_fresh_gcc13_O2 mdr m cs /\ mdr m q 0 [] /\
     ~(q = word 0) /\ mdr mk q 0 []
     ==> mdr mn q 0 []`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2;
              s2n_tls13_keys_fresh_gcc13_O2; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets, in the tactics of       *)
(* utils/alloc_call.ml (ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC, copied with *)
(* that leaf).                                                               *)
(* ------------------------------------------------------------------------- *)

(* The stack region (word_sub sp (word 128),128) of s2n_stuffer_write_bytes  *)
(* inside the stack region of the callees                                    *)

let S2N_GUC_WB_INSIDE = prove
 (`!(sp:int64) sk.
     sk + 208 <= 2 EXP 64
     ==> contained (word_sub sp (word 128),128)
                   (word_sub sp (word(sk + 208)),sk + 208)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub sp (word 128)) (word_sub sp (word(sk + 208))):int64 =
    word(sk + 80)`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + 80) MOD 2 EXP 64 = sk + 80` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `sk + 208 <= 2 EXP 64` THEN
    ARITH_TAC;
    ARITH_TAC]);;

let S2N_GUC_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC
    | _ -> failwith "S2N_GUC_CONTAINED_TAC");;

let S2N_GUC_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_GUC_CONTAINED_TAC ORELSE
     (MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC
      [`word_sub stackpointer (word(sk + 208)):int64`; `sk + 208`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_GUC_WB_INSIDE THEN
        UNDISCH_TAC `(sk + 208) + 736 <= 2 EXP 64` THEN ARITH_TAC;
        S2N_GUC_CONTAINED_TAC])) in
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

let S2N_GUC_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_GUC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_GUC_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_GUC_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml.          *)
(* ------------------------------------------------------------------------- *)

let S2N_GUC_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

let S2N_GUC_FRAME_SPLIT_CONV =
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

let S2N_GUC_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_GUC_FRAME_SPLIT_CONV tm in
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

let S2N_GUC_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_GUC_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_GUC_STACK_BOUND = prove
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

let S2N_GUC_STACK_NORM_CONV =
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

let S2N_GUC_SNAPSHOT_TAC sv =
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

let S2N_GUC_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   (CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

let S2N_GUC_SUB_TAC (execth,subth) =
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
    S2N_GUC_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_GUC_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_GUC_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_GUC_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_GUC_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Facts proved from the assumptions, the values of components, and the      *)
(* callees' theorems instantiated in full (by the names of their variables)  *)
(* and reduced with the facts about ha and HL ha.                            *)
(* ------------------------------------------------------------------------- *)

(* A fact proved from the assumptions of the goal (its hypotheses are among  *)
(* them)                                                                     *)

let s2n_guc_fact (asl,w) tm tac = TAC_PROOF((asl,tm),tac);;

(* The value v of a component c in the state s, from an assumption read c s  *)
(* = v                                                                       *)

let s2n_guc_value c s (asl,w) =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                         asl)))
  with Failure _ -> failwith("s2n_guc_value: no value of "^string_of_term l);;

let S2N_GUC_REDUCE_CONV =
  let val_word tm =
    match tm with
      Comb(Const("val",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Const("word_zx",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Comb(Const("=",_),Comb(Const("word",_),m)),Comb(Const("word",_),n))
        when is_numeral m && is_numeral n -> WORD_REDUCE_CONV tm
    | _ -> failwith "val_word" in
  let el tm =
    match tm with
      Comb(Comb(Const("EL",_),k),l) when is_numeral k && can dest_list l ->
        EL_CONV tm
    | _ -> failwith "el" in
  DEPTH_CONV(val_word ORELSEC el ORELSEC NUM_EQ_CONV ORELSEC
             NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_SUB_CONV ORELSEC
             NUM_MULT_CONV ORELSEC NUM_ADD_CONV);;

let S2N_GUC_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* A callee's theorem with some variables instantiated and the arithmetic on *)
(* numerals reduced (for the keys contracts)                                 *)

let S2N_GUC_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[s2n_hash_digest_sizes_gcc13_O2] th1 in
  let th3 = REWRITE_RULE[] (CONV_RULE S2N_GUC_REDUCE_CONV th2) in
  GENL rest (S2N_GUC_ADDR_RULE th3);;

(* A callee's theorem with its variables instantiated by name                *)

let S2N_GUC_INST_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = mapfilter (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  rest,INST inst (SPEC_ALL th);;

(* ... reduced with val(word ha) = ha, val(word(HL ha)) = HL ha and the      *)
(* cases of ha and HL ha that the conditions of the callee test              *)

let S2N_GUC_PREP_RULE g ilist ths th =
  let rest,th1 = S2N_GUC_INST_RULE ilist th in
  let vth = s2n_guc_fact g `val(word ha:int32) = ha`
   (REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `ha <= 7` THEN ARITH_TAC) in
  let vth' = s2n_guc_fact g `val(word((HL:num->num) ha):int32) = HL ha`
   (REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `HL(ha:num) <= 64` THEN ARITH_TAC) in
  let nth = s2n_guc_fact g
   `(ha = 0 <=> F) /\ (ha = 8 <=> F) /\ (7 < ha <=> F) /\ (1 <= ha <=> T) /\
    (ha <= 7 <=> T) /\ (ha <= 8 <=> T) /\
    (word(HL ha):int32 = word 0 <=> F) /\ (HL ha < HL ha <=> F)`
   (REWRITE_TAC[LT_REFL] THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN
    REWRITE_TAC[vth'] THEN
    MAP_EVERY UNDISCH_TAC [`1 <= ha`; `ha <= 7`; `16 <= HL(ha:num)`] THEN
    ARITH_TAC)
  and eth = snd(find (fun (_,t) -> concl t =
              `EL ha s2n_hash_digest_sizes_gcc13_O2 = HL ha`) (fst g)) in
  if rest <> [] then
    failwith("S2N_GUC_PREP_RULE: no value for "^fst(dest_var(hd rest))) else
  let th2 = REWRITE_RULE([vth; vth'; nth; eth] @ ths) th1 in
  S2N_GUC_ADDR_RULE th2;;

(* The values of the variables of a callee in the state before the call      *)

let s2n_guc_alist k' l =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  map (fun (n,t) -> n,vsubst [sv,`s:armstate`] t) l;;

(* Zero extensions of a byte that is a numeral below 256                     *)

let S2N_GUC_ZX_BYTE = prove
 (`!n. n < 256
       ==> word_zx(word n:byte):int32 = word n /\
           word_zx(word n:byte):int64 = word n /\
           word_zx(word n:int64):int32 = word n /\
           word_zx(word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* The value of Wn in the current state from that of Xn, with the zero       *)
(* extensions of the digest length (a byte of the keys) removed              *)

let S2N_GUC_WREG_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let hlb = s2n_guc_fact (asl,w) `HL(ha:num) + 98 < 256`
               (UNDISCH_TAC `HL(ha:num) <= 64` THEN ARITH_TAC) in
    let hlb' = s2n_guc_fact (asl,w) `HL(ha:num) < 256`
               (UNDISCH_TAC `HL(ha:num) <= 64` THEN ARITH_TAC) in
    let zths = [MATCH_MP S2N_GUC_ZX_BYTE hlb; MATCH_MP S2N_GUC_ZX_BYTE hlb'] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    let wth' = CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64] THENC
                 REWRITE_CONV zths THENC
                 REWRITE_CONV[GSYM WORD_ADD; GSYM WORD_ADD_ASSOC] THENC
                 REWRITE_CONV[ARITH_RULE `HL(ha:num) + 98 = 98 + HL ha`] THENC
                 REWRITE_CONV zths THENC
                 TRY_CONV WORD_REDUCE_CONV)) wth in
    ASSUME_TAC wth');;

(* ------------------------------------------------------------------------- *)
(* Small facts: addresses that are not NULL, the bounds of HL ha, the        *)
(* workspace's context, the new block does not wrap around.                  *)
(* ------------------------------------------------------------------------- *)

(* Offsets into the handshake hashes are not NULL                            *)

let S2N_GUC_NZ = prove
 (`!(hs:int64) n k. ~(hs = word 0) /\ val hs + n <= 2 EXP 64 /\ k < n
                    ==> ~(word_add hs (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(hs:int64) + k) MOD 2 EXP 64 = val hs + k`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* Slots of the frame are not NULL                                           *)

let S2N_GUC_SLOT_NZ = prove
 (`!(sp:int64) i k.
     i < k /\ nonoverlapping (sp,k) (word 0,1)
     ==> ~(word_add sp (word i) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word_add sp (word i):int64,1) (word 0,1)`
   MP_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(sp:int64,k:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word i)) sp:int64 =
                             word i`] THEN
      MP_TAC(REWRITE_RULE[LE_REFL]
       (ISPECL [`i:num`; `i:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
      ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ONCE_REWRITE_TAC[TAUT `(p ==> ~q) <=> (q ==> ~p)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo;
                VAL_WORD_0; NOT_FORALL_THM; NOT_IMP] THEN
    MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
    REWRITE_TAC[ADD_CLAUSES; CONG_REFL] THEN ARITH_TAC]);;

(* Addresses in the image are not NULL                                       *)

let S2N_GUC_IMAGE_NZ = prove
 (`!pc n. pc + 846976 <= 2 EXP 64 /\ 0 < n /\ n < 846976
          ==> ~(word_add (word pc) (word n):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `pc MOD 2 EXP 64 = pc /\ n MOD 2 EXP 64 = n`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(pc + n) MOD 2 EXP 64 = pc + n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* The digest lengths of the algorithms 1 to 7                               *)

let S2N_GUC_HL_BOUNDS = prove
 (`!a. 1 <= a /\ a <= 7
       ==> 16 <= EL a s2n_hash_digest_sizes_gcc13_O2 /\
           EL a s2n_hash_digest_sizes_gcc13_O2 <= 64`,
  REWRITE_TAC[S2N_GUC_SEVEN; s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* The context of a hash state and its initial relation                      *)

let S2N_GUC_WS_CTX = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st c a r bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st c a r bs s
     ==> read (memory :> bytes64(word_add st (word 32))) s = c /\
         ~(c = word 0) /\ mdr m c 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN SIMP_TAC[]);;

(* A range apart from NULL does not wrap around the end of memory            *)

let S2N_GUC_NOWRAP = prove
 (`!(p:int64) n. nonoverlapping_modulo (2 EXP 64) (val p,n) (0,1)
                 ==> val p + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonoverlapping_modulo; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`2 EXP 64 - val(p:int64)`; `0`]) THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `val(p:int64) + n <= 2 EXP 64` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; ADD_CLAUSES] THEN
  SUBGOAL_THEN `val(p:int64) + (2 EXP 64 - val p) = 2 EXP 64` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NUMBER_RULE `(n == 0) (mod n)`] THEN ASM_ARITH_TAC);;

(* val p + n <= 2 EXP 64 for the new block of the stuffer                    *)

let S2N_GUC_NOWRAP_TAC =
  FIRST_ASSUM(fun th -> match strip_comb(concl th) with
      Const("nonoverlapping_modulo",_),[_;a;b] ->
        if b = `0,1` && fst(dest_pair a) = `val(p:int64)`
        then ASSUME_TAC(MATCH_MP S2N_GUC_NOWRAP th) else NO_TAC
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The strings of the image (the 64 spaces and the context strings with      *)
(* their zero byte), the content from the three writes, the flags of the     *)
(* stuffer while it is 40 zero bytes.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_GUC_REPLICATE_CONV =
  let r0,r1 = CONJ_PAIR REPLICATE in
  let rec conv tm =
    match tm with
      Comb(Comb(Const("REPLICATE",_),n),_) when is_numeral n ->
        if dest_small_numeral n = 0 then GEN_REWRITE_CONV I [r0] tm else
        (RATOR_CONV(RAND_CONV num_CONV) THENC GEN_REWRITE_CONV I [r1] THENC
         RAND_CONV conv) tm
    | _ -> failwith "S2N_GUC_REPLICATE_CONV" in
  conv;;

let S2N_GUC_DATA_RULE chunk n tm =
  let th0 = REWRITE_RULE[s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let ant = lhand(concl th0) in
  let th1 = DISCH ant (SPECL [`0`; mk_small_numeral n]
             (MATCH_MP BYTES_LOADED_SUB_LIST (UNDISCH th0))) in
  let th2 = CONV_RULE(RAND_CONV(RAND_CONV SUB_LIST_CONV)) th1 in
  let th3 = REWRITE_RULE[bytes_loaded; READ_BYTELIST_EQ_BYTES; WORD_ADD_0]
             th2 in
  let th4 = CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV) th3 in
  let l = rand(rand(rand(concl th4))) in
  let eth = prove(mk_eq(tm,l),
    REWRITE_TAC[tls_certificate_verify_context] THEN
    CONV_TAC(TOP_DEPTH_CONV(S2N_GUC_REPLICATE_CONV ORELSEC
                            TLS_ASCII_CONV)) THEN
    REWRITE_TAC[APPEND] THEN CONV_TAC WORD_REDUCE_CONV) in
  GEN_ALL(REWRITE_RULE[SYM eth] th4);;

let S2N_GUC_PREFIX =
  S2N_GUC_DATA_RULE "rodata_S2N_CERT_VERIFY_PREFIX" 64
   `REPLICATE 64 (word 32:byte)`;;

let S2N_GUC_SERVER_CONTEXT =
  S2N_GUC_DATA_RULE "rodata_S2N_SERVER_CERT_VERIFY_CONTEXT" 34
   `APPEND (tls_certificate_verify_context T) [word 0:byte]`;;

let S2N_GUC_CLIENT_CONTEXT =
  S2N_GUC_DATA_RULE "rodata_S2N_CLIENT_CERT_VERIFY_CONTEXT" 34
   `APPEND (tls_certificate_verify_context F) [word 0:byte]`;;

(* The strings by their addresses                                            *)

let s2n_guc_strings =
  [layout "rodata_S2N_CERT_VERIFY_PREFIX", S2N_GUC_PREFIX;
   layout "rodata_S2N_SERVER_CERT_VERIFY_CONTEXT", S2N_GUC_SERVER_CONTEXT;
   layout "rodata_S2N_CLIENT_CERT_VERIFY_CONTEXT", S2N_GUC_CLIENT_CONTEXT];;

let S2N_GUC_ZERO_BYTES = prove
 (`!(a:int64) n s.
      (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_GUC_APPEND = prove
 (`!m (a:int64) n s.
     read (memory :> bytelist(a,m + n)) s =
     APPEND (read (memory :> bytelist(a,m)) s)
            (read (memory :> bytelist(word_add a (word m),n)) s)`,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
              APPEND; WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1; ADD_SYM]);;

let S2N_GUC_CONTENT = prove
 (`!(p:int64) s server th.
     read (memory :> bytes(p,64)) s =
     num_of_bytelist(REPLICATE 64 (word 32)) /\
     read (memory :> bytes(word_add p (word 64),34)) s =
     num_of_bytelist(APPEND (tls_certificate_verify_context server)
                            [word 0]) /\
     read (memory :> bytes(word_add p (word 98),LENGTH th)) s =
     num_of_bytelist th
     ==> read (memory :> bytelist(p,98 + LENGTH th)) s =
         tls_certificate_verify_content server th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `98 + n = 64 + 34 + n`] THEN
  REWRITE_TAC[S2N_GUC_APPEND] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(p,64)) s = REPLICATE 64 (word 32) /\
    read (memory :> bytelist(word_add p (word 64),34)) s =
    APPEND (tls_certificate_verify_context server) [word 0] /\
    read (memory :> bytelist(word_add p (word 98),LENGTH th)) s = th`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_REPLICATE;
                    LENGTH_APPEND; LENGTH_TLS_CERTIFICATE_VERIFY_CONTEXT;
                    LENGTH] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[tls_certificate_verify_content; GSYM APPEND_ASSOC;
                    APPEND]]);;

(* The content from the three writes, for the digest of length n             *)

let S2N_GUC_CONTENT_N = prove
 (`!(p:int64) s server th n.
     LENGTH th = n /\
     read (memory :> bytes(p,64)) s =
     num_of_bytelist(REPLICATE 64 (word 32)) /\
     read (memory :> bytes(word_add p (word 64),34)) s =
     num_of_bytelist(APPEND (tls_certificate_verify_context server)
                            [word 0]) /\
     read (memory :> bytes(word_add p (word 98),n)) s = num_of_bytelist th
     ==> read (memory :> bytelist(p,98 + n)) s =
         tls_certificate_verify_content server th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    fst(strip_comb(lhs(concl th))) = `LENGTH:byte list->num`)) THEN
  MATCH_MP_TAC S2N_GUC_CONTENT THEN ASM_REWRITE_TAC[]);;

(* The test of the mode                                                      *)

let S2N_GUC_EQ1 = prove
 (`!x:int32. x = word 1 <=> val x = 1`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The flags of the stuffer while it is still 40 zero bytes                  *)

let S2N_GUC_ZERO40_FLAGS = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,40)) s = 0
     ==> read (memory :> bytes8(word_add a (word 36))) s = word 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; GSYM READ_MEMORY_BYTES_BYTES8] THEN
  MP_TAC(ISPECL [`a:int64`; `40`; `36`; `read memory s`] READ_BYTES_DIV) THEN
  MP_TAC(ISPECL [`word_add a (word 36):int64`; `4`; `1`; `read memory s`]
                READ_BYTES_MOD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Writes inside a live block (the content in the block of the stuffer):     *)
(* the snapshot frame tactic of utils/alloc_call.ml with that case, as in    *)
(* s2n_quic_write_handshake_message_proof.ml; it needs EX (contained r)      *)
(* (live h) and ALL (nonoverlapping r) blocks for the range r of a frame.    *)
(* The final state of a path with that tactic.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_GUC_ASSIGNS_IN_BLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks
     ==> !a k. EX (contained (a,k)) (live h) /\
               ALL (nonoverlapping (a,k)) blocks
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  ASM_MESON_TAC[EX_CONTAINED_NONOVERLAPPING; NONOVERLAPPING_SYM]);;

let S2N_GUC_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_GUC_ASSIGNS_IN_BLOCK
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let inst = term_match [] pat snap in
    let th1 = INSTANTIATE inst th0 and th1' = INSTANTIATE inst th0' in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_th' = MATCH_MP th1' (CONJ model_th blocks_th) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_side_tac' =
      CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[EX] THEN NO_TAC) ORELSE
       ALL_NONOVERLAPPING_TAC) in
    let mem_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      (MATCH_MP_TAC mem_th' THEN mem_side_tac') in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_GUC_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_GUC_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_GUC_FINAL_STATE_TAC sv =
  S2N_GUC_IDEMPOT_TAC THEN
  S2N_GUC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_GUC_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* A range inside a block contained in an owned region                       *)

let S2N_GUC_EX_CONTAINED = prove
 (`!(a:int64) m b n l. contained (a,m) (b,n) /\ EX (contained (b,n)) l
                       ==> EX (contained (a,m)) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`] THEN ASM_REWRITE_TAC[]);;

(* The facts about the ranges of the writes in the block that the snapshot   *)
(* frame tactic needs                                                        *)

let S2N_GUC_IN_BLOCK_TAC =
  W(fun (asl,w as g) ->
    if not(exists (fun (_,th) -> concl th = `~(p:int64 = word 0)`) asl)
    then ALL_TAC else
    let one (a,k) =
      let r = mk_pair(a,k) in
      let cth = s2n_guc_fact g
        (list_mk_icomb "contained" [r; `p:int64,98 + HL(ha:num)`])
        (MATCH_MP_TAC CONTAINED_VAL_SUB THEN
         REWRITE_TAC[WORD_RULE `word_sub (word_add p (word i)) p:int64 =
                                word i`; WORD_SUB_REFL; VAL_WORD_0] THEN
         REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
         UNDISCH_TAC `HL(ha:num) <= 64` THEN
         SIMP_TAC[MOD_LT; ARITH_RULE `n <= 64 ==> 98 < 2 EXP 64 /\
                                      64 < 2 EXP 64`] THEN
         ARITH_TAC) in
      let eth = snd(find (fun (_,th) -> concl th =
                  `EX (contained (p:int64,98 + HL(ha:num)))
                      (regions:(int64#num)list)`) asl) in
      ASSUME_TAC cth THEN
      ASSUME_TAC(MATCH_MP S2N_GUC_EX_CONTAINED (CONJ cth eth)) in
    MAP_EVERY one
     [`p:int64`,`64`; `word_add p (word 64):int64`,`34`;
      `word_add p (word 98):int64`,`(HL:num->num) ha`]);;

(* ------------------------------------------------------------------------- *)
(* Calls of functions of the image (S2N_SUBROUTINE_SIM_TAC with the          *)
(* conditions of the callee discharged by NONOVERLAPPING_TAC), the outcomes  *)
(* of a call, and the relations that the contexts keep along the frames.     *)
(* ------------------------------------------------------------------------- *)

(* S2N_SUBROUTINE_SIM_TAC for a callee's theorem whose variables are given   *)
(* by name                                                                   *)

let S2N_GUC_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_GUC_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_GUC_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_GUC_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_GUC_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (REWRITE_TAC[WORD_ADD] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_GUC_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_GUC_SIM_TAC: a precondition left")));;

(* A split on the outcomes of a call (and the existentials of each)          *)

let S2N_GUC_OUTCOMES_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let about th = vfree_in sv (concl th) in
    (* the conditions decided by the facts that are not about states (cases *)
    (* and pointers that are not NULL) and by comparisons of numerals       *)
    let facts = mapfilter (fun (_,th) ->
      let c = concl th in
      if not(can (find_term (fun t -> type_of t = `:armstate`)) c) &&
         ((is_neg c && is_eq(dest_neg c)) ||
          (is_eq c && type_of(lhs c) = `:int64` && is_var(lhs c)))
      then th else fail()) asl in
    RULE_ASSUM_TAC(fun th ->
      if about th && can (find_term is_cond) (concl th) then
        REWRITE_RULE[] (CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC
          NUM_LE_CONV ORELSEC NUM_EQ_CONV ORELSEC WORD_RED_CONV))
          (REWRITE_RULE facts th))
      else th) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
             check (fun th -> is_conj(concl th) && about th))) THEN
    REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC o
             check (fun th -> is_exists(concl th) && about th))) THEN
    TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
          check (fun th -> is_disj(concl th) && about th))) THEN
    REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC o
             check (fun th -> is_exists(concl th) && about th))));;

(* The relations that the contexts other than the one a call works on keep   *)

let S2N_GUC_RELS_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_frame th =
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false
    and is_rel th =
      match strip_comb(concl th) with
        (Var("mdr",_),[_;_;_;_]) -> true | _ -> false in
    let frames = filter is_frame ths and rels = filter is_rel ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let ne q p =
      try find (fun th -> dest_neg(concl th) = mk_eq(q,p)) neqs
      with Failure _ ->
        let th = find (fun th -> dest_neg(concl th) = mk_eq(p,q)) neqs in
        CONV_RULE(RAND_CONV SYM_CONV) th in
    let one fr r =
      match snd(strip_comb(concl fr)), snd(strip_comb(concl r)) with
        [_;_;m;p;_], [mm;q;_;_] when mm = m ->
          MATCH_MP EVP_MD_CTX_FRAME_OTHER (CONJ fr (CONJ (ne q p) r))
      | _ -> failwith "one" in
    let news = List.concat
      (map (fun fr -> mapfilter (fun r -> one fr r) rels) frames) in
    let news' = filter (fun th ->
      not(exists (fun t -> concl t = concl th) ths)) news in
    MAP_EVERY ASSUME_TAC news');;

(* ------------------------------------------------------------------------- *)
(* The contracts of the keys functions for the keys at stackpointer + 144,   *)
(* and the contexts of the keys along the frames of the calls in between.    *)
(* ------------------------------------------------------------------------- *)

let S2N_GUC_KEYS_RULE def th =
  S2N_GUC_SPEC_RULE ["keys",`word_add stackpointer (word 144):int64`]
   (REWRITE_RULE[def; s2n_tls13_keys_hash_gcc13_O2;
                 s2n_tls13_keys_state_gcc13_O2; ALL] th);;

(* The contracts as theorems, labelled keys_new and keys_free, with the      *)
(* digest length HL ha                                                       *)

let S2N_GUC_KEYS2_TAC =
  W(fun (asl,w) ->
    let eth = snd(find (fun (_,t) -> concl t =
                `EL ha s2n_hash_digest_sizes_gcc13_O2 = HL ha`) asl) in
    FIRST_X_ASSUM(fun th ->
      match strip_comb(concl th) with
        Const("s2n_tls13_keys_from_conn_contract_gcc13_O2",_),_ ->
          LABEL_TAC "keys_new"
           (S2N_GUC_KEYS_RULE s2n_tls13_keys_from_conn_contract_gcc13_O2
             (REWRITE_RULE[s2n_tls13_keys_from_conn_contract_gcc13_O2; eth]
               th))
      | _ -> NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      match strip_comb(concl th) with
        Const("s2n_tls13_keys_free_contract_gcc13_O2",_),_ ->
          LABEL_TAC "keys_free"
           (S2N_GUC_KEYS_RULE s2n_tls13_keys_free_contract_gcc13_O2 th)
      | _ -> NO_TAC));;

let S2N_GUC_CTXS_FRAME = prove
 (`(!(mdr:num->int64->num->byte list->bool) (ko:num->K) m ma mb q l.
      s2n_tls13_keys_ctxs_gcc13_O2 mdr ma l /\
      s2n_tls13_keys_fresh_gcc13_O2 mdr m l /\
      (q = word 0 \/ mdr m q 0 []) /\ evp_md_ctx_frame mdr ko ma q mb
      ==> s2n_tls13_keys_ctxs_gcc13_O2 mdr mb l) /\
   (!(mdr:num->int64->num->byte list->bool) (ko:num->K) m ma mb q l.
      s2n_tls13_keys_ctxs_gcc13_O2 mdr ma l /\
      s2n_tls13_keys_fresh_gcc13_O2 mdr m l /\ mdr m q 0 [] /\
      s2n_handshake_hashes_frame_gcc13_O2 mdr ko ma [word 0; q] mb
      ==> s2n_tls13_keys_ctxs_gcc13_O2 mdr mb l)`,
  REWRITE_TAC[s2n_tls13_keys_ctxs_gcc13_O2; s2n_tls13_keys_fresh_gcc13_O2;
              evp_md_ctx_frame; s2n_handshake_hashes_frame_gcc13_O2;
              GSYM ALL_MEM; MEM] THEN
  MESON_TAC[]);;

(* The contexts of the keys before s2n_tls13_keys_free                       *)

let S2N_GUC_KEYS_CTXS_TAC =
  let r1,r2 = CONJ_PAIR S2N_GUC_CTXS_FRAME in
  let is_c t = match strip_comb t with
      Const("s2n_tls13_keys_ctxs_gcc13_O2",_),[_;_;_] -> true | _ -> false in
  let rec step (asl,w as g) =
    if exists (fun (_,th) -> concl th = w) asl
    then FIRST_ASSUM ACCEPT_TAC g else
    let cs = filter (fun (_,th) -> is_c(concl th)) asl in
    let fresh = snd(find (fun (_,th) -> match strip_comb(concl th) with
        Const("s2n_tls13_keys_fresh_gcc13_O2",_),_ -> true
      | _ -> false) asl) in
    let m0 = el 1 (snd(strip_comb(concl fresh))) in
    let try_one (_,cth) =
      let ma = el 1 (snd(strip_comb(concl cth))) in
      let fr = snd(find (fun (_,th) -> match strip_comb(concl th) with
          Const("evp_md_ctx_frame",_),[_;_;ma';_;mb] -> ma' = ma &&
            not(exists (fun (_,c) -> is_c(concl c) &&
                          el 1 (snd(strip_comb(concl c))) = mb) asl)
        | Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;ma';_;mb] ->
            ma' = ma &&
            not(exists (fun (_,c) -> is_c(concl c) &&
                          el 1 (snd(strip_comb(concl c))) = mb) asl)
        | _ -> false) asl) in
      let args = snd(strip_comb(concl fr)) in
      if fst(dest_const(fst(strip_comb(concl fr)))) = "evp_md_ctx_frame" then
        let q = el 3 args in
        let rel = list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                               [m0;q;`0`;`[]:byte list`]) in
        let qth =
          if q = `word 0:int64` then DISJ1 (REFL q) rel
          else DISJ2 (mk_eq(q,`word 0:int64`))
                (snd(find (fun (_,th) -> concl th = rel) asl)) in
        MATCH_MP r1 (CONJ cth (CONJ fresh (CONJ qth fr)))
      else
        let q = hd(tl(dest_list(el 3 args))) in
        let qth = snd(find (fun (_,th) -> concl th =
                    list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                                 [m0;q;`0`;`[]:byte list`])) asl) in
        MATCH_MP r2 (CONJ cth (CONJ fresh (CONJ qth fr))) in
    (ASSUME_TAC(tryfind try_one cs) THEN step) g in
  step;;

(* ------------------------------------------------------------------------- *)
(* The handlers of the calls.                                                *)
(* ------------------------------------------------------------------------- *)

(* memset with 0 for a numeral length, its result as the bytes 0             *)

let S2N_GUC_MEMSET_ZERO = prove
 (`!f ea el ev.
     memset_contract f ea el ev
     ==> !dst n returnaddress.
           n < 2 EXP 64 /\ nonoverlapping (dst,n) (ea,el)
           ==> ensures arm
                (\s. read PC s = f /\
                     read X30 s = returnaddress /\
                     C_ARGUMENTS [dst; word 0; word n] s /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = returnaddress /\
                     read X0 s = dst /\
                     read (memory :> bytes(dst,n)) s = 0)
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X30] ,,
                 MAYCHANGE [memory :> bytes(dst,n)])`,
  REWRITE_TAC[memset_contract] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`dst:int64`; `word 0:int64`; `word n:int64`; `returnaddress:int64`]) THEN
  SUBGOAL_THEN `val(word n:int64) = n` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_GUC_ZERO_BYTES THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_0]) THEN ASM_REWRITE_TAC[]);;

let S2N_GUC_MEMSET_TAC ex k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  S2N_CALL_TAC "memset" ex [`read X0 s`; `592`; `read X30 s`] (k + 4);;

(* The variables of the callees that are those of the statement              *)

let s2n_guc_aws =
  ["sk",`sk:num`; "ka",`ka:int64`; "kl",`kl:num`;
   "mdr",`mdr:num->int64->num->byte list->bool`; "ko",`ko:num->K`;
   "mds",`mds:num->int64`; "m",`read (memory :> bytes(ka:int64,kl:num)) s`;
   "cpf",`cpf:int64`; "mdf",`mdf:int64`; "szf",`szf:int64`;
   "fnf",`fnf:int64`; "xff",`xff:int64`;
   "H",`H:num->byte list->byte list`; "HL",`HL:num->num`;
   "pc",`pc:num`; "returnaddress",`read X30 s`;
   "stackpointer",`read SP s`; "tga",`tga:int64`; "tlsb",`tlsb:int64`;
   "ea",`ea:int64`; "el",`el:num`; "ev",`ev:num`];;

(* After a call: the outcomes and the relations                              *)

let S2N_GUC_AFTER_TAC = S2N_GUC_OUTCOMES_TAC THEN S2N_GUC_RELS_TAC;;

(* s2n_tls13_keys_from_conn                                                  *)

let S2N_GUC_KEYS_NEW_TAC k' =
  let ex = S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC
  and lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  USE_THEN "keys_new" (fun th ->
    S2N_SUBROUTINE_SIM_TAC (lth, ex, th)
     [`read (memory :> bytes(ka:int64,kl:num)) s`; `read X30 s`;
      `read SP s`] k') THEN
  S2N_GUC_AFTER_TAC;;

let s2n_guc_st_ha = `word_add hs (word(56 * (ha - 1))):int64`;;

(* Duplicate assumptions removed                                             *)

let S2N_GUC_DEDUP_TAC (asl,w) =
  let rec dedup seen l =
    match l with
      [] -> []
    | (s,th)::t -> if exists (fun c -> aconv c (concl th)) seen
                   then dedup seen t
                   else (s,th)::dedup (concl th::seen) t in
  ALL_TAC (dedup [] asl,w);;

(* The fact for the memory of the transcript states                          *)

let s2n_guc_is_carry tm =
  match tm with
    Comb(Const("!",_),Abs(_,bod)) ->
      is_imp bod &&
      (try fst(dest_const(fst(strip_comb(rand bod)))) = "s2n_guc_states_mem"
       with Failure _ -> false)
  | _ -> false;;

(* s2n_handshake_copy_hash_state(conn, ha, workspace), with the transcript   *)
(* state of ha from the carried fact                                         *)

let S2N_GUC_COPY_TAC k' =
  let ex = S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC in
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  S2N_GUC_WREG_TAC 1 THEN
  (* the transcript state of ha in the current state *)
  W(fun (asl,w) ->
    let c0 = snd(find (s2n_guc_is_carry o concl o snd) asl) in
    let bth = snd(find (fun (_,th) -> concl th =
                vsubst [sv,`s:armstate`]
                  `read (memory :> bytes(hs:int64,440)) s = hsb`) asl) in
    let mth = REWRITE_RULE[s2n_guc_states_mem] (MP (SPEC sv c0) bth) in
    STRIP_ASSUME_TAC(MP (SPEC `ha:num` mth)
      (CONJ (ASSUME `1 <= ha`) (ASSUME `ha <= 7`)))) THEN
  W(fun g ->
    let th = S2N_GUC_PREP_RULE g
     (["alg",`word ha:int32`; "ready",`T`; "conn",`conn:int64`;
       "copy",`word_add hs (word 440):int64`; "hs",`hs:int64`;
       "fctx",`(ctx:num->int64) ha`; "bs",`(bss:num->byte list) ha`;
       "tctx",`(ctx:num->int64) 0`] @ s2n_guc_alist k' s2n_guc_aws) []
     (REWRITE_RULE[s2n_hash_state_gcc13_O2]
       S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    S2N_GUC_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) [] k') THEN
  S2N_GUC_AFTER_TAC THEN
  (* the transcript state of ha is not needed any more *)
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term (fun t -> t = s2n_guc_st_ha)) (concl th) &&
    can (find_term (fun t -> match t with
      Comb(Comb(Const("read",_),_),Var(sn,_)) -> sn.[0] = 's' | _ -> false))
      (concl th)))) THEN
  S2N_GUC_DEDUP_TAC;;

(* s2n_hash_digest of the workspace into the buffer of the frame             *)

let S2N_GUC_DIGEST_TAC k' =
  let ex = S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC in
  S2N_GUC_WREG_TAC 2 THEN
  W(fun g ->
    let th = S2N_GUC_PREP_RULE g
     (["size",`word((HL:num->num) ha):int32`; "alg",`ha:num`; "ready",`T`;
       "st",`word_add hs (word 440):int64`;
       "out",`word_add stackpointer (word 80):int64`;
       "ctx",`(ctx:num->int64) 0`; "bs",`(bss:num->byte list) ha`] @
      s2n_guc_alist k' s2n_guc_aws)
     (map snd (filter (fun (_,t) -> match concl t with
         Comb(Const("~",_),Comb(Comb(Const("=",_),
              Comb(Comb(Const("word_add",_),_),_)),
              Comb(Const("word",_),z))) -> z = `0`
       | _ -> false) (fst g)))
     (REWRITE_RULE[s2n_hash_state_gcc13_O2]
       S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    S2N_GUC_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) [] k') THEN
  S2N_GUC_AFTER_TAC THEN
  (* the digest as bytes, which the write of the digest reads *)
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
        check (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),_)),_)
            -> true
        | _ -> false)));;

let s2n_guc_heap =
  ["regions",`regions:(int64#num)list`; "align",`align:num`;
   "heap_repr",`heap_repr:H->armstate->bool`;
   "live",`live:H->(int64#num)list`; "alloc",`alloc:H->num->int64#H`;
   "free",`free:H->int64->H`; "fm",`fm:int64`; "ff",`ff:int64`;
   "msf",`msf:int64`; "mmf",`mmf:int64`; "cont",`cont:int64#num->num`];;

(* s2n_stuffer_alloc(us, 98 + HL ha) through the heap, split on the block p  *)
(* being NULL                                                                *)

let S2N_GUC_ALLOC_TAC k' =
  let ex = S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC in
  let atm = `(alloc:H->num->int64#H) h (98 + HL(ha:num)) = (p,h1)`
  and ctm = `EX (contained (p:int64,98 + HL(ha:num)))
                (regions:(int64#num)list)` in
  S2N_GUC_WREG_TAC 1 THEN
  ALLOC_RESULT_TAC atm THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN
  W(fun g ->
    let vth = s2n_guc_fact g
     `val(word(98 + (HL:num->num) ha):int32) = 98 + HL ha`
     (REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `HL(ha:num) <= 64` THEN ARITH_TAC) in
    let nth = s2n_guc_fact g
     `(word(98 + (HL:num->num) ha):int32 = word 0 <=> F)`
     (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; vth] THEN ARITH_TAC) in
    let rest,th1 = S2N_GUC_INST_RULE
     (["stuffer",`us:int64`; "n",`word(98 + (HL:num->num) ha):int32`;
       "h",`h:H`; "p",`p:int64`; "h1",`h1:H`] @
      s2n_guc_alist k' (s2n_guc_heap @ s2n_guc_aws))
     S2N_STUFFER_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    if rest <> [] then failwith "S2N_GUC_ALLOC_TAC: variables left" else
    let th = REWRITE_RULE[vth; nth] th1 in
    S2N_GUC_SUB_TAC (ex,th) [] k') THEN
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `~(p:int64 = word 0)`) asl then
      let nz = snd(find (fun (_,th) -> concl th = `~(p:int64 = word 0)`)
                        asl) in
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP nz o check (fun th ->
        is_imp(concl th) && lhand(concl th) = concl nz)) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_imp(concl th) && lhand(concl th) = `p:int64 = word 0`)) THEN
      ALLOC_BLOCK_NONOVERLAPPING_TAC ctm THEN S2N_GUC_NOWRAP_TAC
    else
      let z = snd(find (fun (_,th) -> concl th = `p:int64 = word 0`) asl) in
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP z o check (fun th ->
        is_imp(concl th) && lhand(concl th) = `p:int64 = word 0`)) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_imp(concl th) && lhand(concl th) = `~(p:int64 = word 0)`))) THEN
  S2N_GUC_OUTCOMES_TAC THEN
  W(fun (asl,w) -> TRY(S2N_GUC_SNAPSHOT_TAC (rand w)));;

(* s2n_stuffer_write_bytes of a string of the image or of the digest         *)

let S2N_GUC_WRITE_TAC k' =
  let ex = S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC in
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  let is_lbl th = match strip_comb(concl th) with
      Const("aligned_bytes_loaded",_),[s';_;_] -> s' = sv | _ -> false in
  let wth = INST_TYPE [`:64`,`:N`] WORD_ADD in
  S2N_GUC_WREG_TAC 2 THEN
  W(fun (asl,w as g) ->
    let data = s2n_guc_value `read X1` sv g in
    match data with
      Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n)) when is_numeral n ->
        let r = assoc (dest_small_numeral n) s2n_guc_strings in
        let lth = snd(find (is_lbl o snd) asl) in
        let th = MATCH_MP r lth in
        let nz = s2n_guc_fact g
         (mk_neg(mk_eq(data,`word 0:int64`)))
         (MATCH_MP_TAC S2N_GUC_IMAGE_NZ THEN
          UNDISCH_TAC `pc + 846976 <= 2 EXP 64` THEN ARITH_TAC) in
        ASSUME_TAC th THEN ASSUME_TAC nz
    | _ -> ALL_TAC) THEN
  W(fun (asl,w as g) ->
    let v c = s2n_guc_value c sv g in
    let data = v `read X1` and size = v `read W2` in
    let data' = rhs(concl(REWRITE_CONV[GSYM WORD_ADD] data)) in
    let x = rhs(concl(snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes",_),Comb(Comb(Const(",",_),a),_)))),s')),_)
          -> (a = data || a = data') && s' = sv
      | _ -> false) asl))) in
    let fld t = v (mk_icomb(`read:(armstate,A)component->armstate->A`,t)) in
    let rest,th1 = S2N_GUC_INST_RULE
     (["stuffer",`us:int64`; "data",data; "size",size;
       "bdata",fld `memory :> bytes64 us`;
       "bsize",fld `memory :> bytes32(word_add us (word 8))`;
       "wc",fld `memory :> bytes32(word_add us (word 28))`;
       "hwm",fld `memory :> bytes32(word_add us (word 32))`;
       "fl",fld `memory :> bytes8(word_add us (word 36))`; "x",x] @
      s2n_guc_alist k' (["mmf",`mmf:int64`] @ s2n_guc_aws))
     S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    if rest <> [] then failwith "S2N_GUC_WRITE_TAC: variables left" else
    let vth = s2n_guc_fact g `val(word((HL:num->num) ha):int32) = HL ha`
     (REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `HL(ha:num) <= 64` THEN ARITH_TAC) in
    let vth' = s2n_guc_fact g
     `val(word(98 + (HL:num->num) ha):int32) = 98 + HL ha`
     (REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `HL(ha:num) <= 64` THEN ARITH_TAC) in
    let ath = s2n_guc_fact g
     `(98 + (HL:num->num) ha < 64 <=> F) /\ (98 + HL ha < 98 <=> F) /\
      (98 + HL ha < 98 + HL ha <=> F) /\ (64 <= 98 + HL ha <=> T) /\
      (98 <= 98 + HL ha <=> T) /\ (0 <= 98 + HL ha <=> T) /\
      MAX 98 (98 + HL ha) = 98 + HL ha /\
      (word(HL ha):int32 = word 0 <=> F)`
     (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; vth] THEN
      UNDISCH_TAC `16 <= HL(ha:num)` THEN ARITH_TAC) in
    let facts = mapfilter (fun (_,th) -> match concl th with
        Comb(Const("~",_),Comb(Comb(Const("=",_),_),Comb(Const("word",_),z)))
          when z = `0` -> th
      | Comb(Comb(Const("<=",_),Comb(Comb(Const("+",_),
          Comb(Const("val",_),Var("p",_))),_)),_) -> th
      | _ -> fail()) asl in
    let th2 = CONV_RULE(DEPTH_CONV WORD_RED_CONV) th1 in
    let th3 = REWRITE_RULE([vth; vth'; ath; WORD_ADD_0] @ facts) th2 in
    let th4 = CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MAX_CONV ORELSEC
                NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_EQ_CONV ORELSEC
                WORD_RED_CONV)) th3 in
    let th5 = REWRITE_RULE([ath; GSYM WORD_ADD] @ facts) th4 in
    S2N_GUC_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th5) [] k') THEN
  S2N_GUC_AFTER_TAC;;

(* s2n_tls13_keys_free                                                       *)

let S2N_GUC_KEYS_FREE_TAC k' =
  let ex = S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC
  and lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  W(fun g ->
    let v off = s2n_guc_value
      (subst [mk_small_numeral off,`i:num`]
         `read (memory :> bytes64(word_add stackpointer (word i)))`) sv g in
    let is = map (fun j -> v(320 + 56 * j)) [0;1;2;3]
    and cs = map (fun j -> v(352 + 56 * j)) [0;1;2;3] in
    let mc = s2n_guc_value `read (memory :> bytes(ka:int64,kl:num))` sv g in
    SUBGOAL_THEN
     (list_mk_icomb "s2n_tls13_keys_ctxs_gcc13_O2"
       [`mdr:num->int64->num->byte list->bool`; mc; mk_list(cs,`:int64`)])
     ASSUME_TAC THENL [S2N_GUC_KEYS_CTXS_TAC; ALL_TAC] THEN
    USE_THEN "keys_free" (fun th ->
      S2N_SUBROUTINE_SIM_TAC (lth, ex, th)
       (is @ cs @
        [`read (memory :> bytes(ka:int64,kl:num)) s`; `read X30 s`;
         `read SP s`]) k')) THEN
  S2N_GUC_AFTER_TAC;;

(* The handlers by the entry addresses of the callees                        *)

let S2N_GUC_HANDLERS =
  let ex = S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC in
  [layout "plt_memset", S2N_GUC_MEMSET_TAC ex;
   layout "s2n_tls13_keys_from_conn", S2N_GUC_KEYS_NEW_TAC;
   layout "s2n_handshake_copy_hash_state", S2N_GUC_COPY_TAC;
   layout "s2n_hash_digest", S2N_GUC_DIGEST_TAC;
   layout "s2n_stuffer_alloc", S2N_GUC_ALLOC_TAC;
   layout "s2n_stuffer_write_bytes", S2N_GUC_WRITE_TAC;
   layout "s2n_tls13_keys_free", S2N_GUC_KEYS_FREE_TAC];;

let s2n_guc_pcv (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhand(concl th) = pct) asl)));;

(* The simulation from the current state: runs, resolving the branches with  *)
(* the assumptions or splitting on a condition that they do not decide       *)

let S2N_GUC_GO_TAC handlers =
  let ex = S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_EXEC in
  let pths = [VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] in
  let is_pc_cond g = try is_cond(s2n_guc_pcv g) with Failure _ -> false in
  let rec go g =
    (S2N_RUN_TAC (ex, handlers) THEN
     W(fun g ->
       if is_pc_cond g then
         S2N_PC_TAC pths THEN
         W(fun g ->
           if is_pc_cond g then
             let c = fst(dest_cond(s2n_guc_pcv g)) in
             ASM_CASES_TAC c THEN S2N_PC_TAC pths THEN
             W(fun g -> if is_pc_cond g
                        then failwith "S2N_GUC_GO_TAC: unresolved branch"
                        else go)
           else go)
       else ALL_TAC)) g in
  go;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame, the composed change of AWS-LC's region,     *)
(* the relation of the workspace's context, the transcript states and the    *)
(* content, or the state of the allocator on failure.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_guc_is_frame name tm =
  match strip_comb tm with
    Const(n,_),args when n = name -> true
  | _ -> false;;

(* The composed frame of AWS-LC's region, back from the final contents       *)

let rec S2N_GUC_HFRAME_TAC (asl,w as g) =
  let args = snd(strip_comb w) in
  let m0 = el 2 args and mn = el 4 args in
  if mn = m0 then MATCH_ACCEPT_TAC S2N_HANDSHAKE_HASHES_FRAME_REFL g else
  let frames = filter (fun (_,th) ->
    (s2n_guc_is_frame "evp_md_ctx_frame" (concl th) ||
     s2n_guc_is_frame "s2n_handshake_hashes_frame_gcc13_O2" (concl th)) &&
    rand(concl th) = mn && concl th <> w) asl in
  let fth = snd(hd frames) in
  let fargs = snd(strip_comb(concl fth)) in
  let ma = el 2 fargs and q = el 3 fargs in
  if s2n_guc_is_frame "evp_md_ctx_frame" (concl fth) then
    (MATCH_MP_TAC S2N_GUC_HFRAME_EVP THEN MAP_EVERY EXISTS_TAC [ma; q] THEN
     CONJ_TAC THENL
      [S2N_GUC_HFRAME_TAC;
       CONJ_TAC THENL [ACCEPT_TAC fth; REWRITE_TAC[MEM]]]) g
  else
    (MATCH_MP_TAC S2N_GUC_HFRAME_KEYS THEN MAP_EVERY EXISTS_TAC [ma; q] THEN
     CONJ_TAC THENL
      [S2N_GUC_HFRAME_TAC;
       CONJ_TAC THENL
        [ACCEPT_TAC fth;
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[MEM]]]]) g;;

(* The relation of the workspace's context at the end                        *)

let S2N_GUC_CTX0_TAC (asl,w as g) =
  let mn = el 0 (snd(strip_comb w)) in
  let hf = snd(find (fun (_,th) ->
    s2n_guc_is_frame "s2n_handshake_hashes_frame_gcc13_O2" (concl th) &&
    rand(concl th) = mn &&
    el 3 (snd(strip_comb(concl th))) <> `[word 0; (ctx:num->int64) 0]`)
    asl) in
  let mk = el 2 (snd(strip_comb(concl hf))) in
  let fr = snd(find (fun (_,th) ->
    s2n_guc_is_frame "s2n_tls13_keys_fresh_gcc13_O2" (concl th)) asl) in
  let m0 = el 1 (snd(strip_comb(concl fr))) in
  let rel mm = snd(find (fun (_,th) -> concl th =
    list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                 [mm; `(ctx:num->int64) 0`; `0`; `[]:byte list`])) asl) in
  let nz = snd(find (fun (_,th) -> concl th = `~((ctx:num->int64) 0 = word 0)`)
                    asl) in
  ACCEPT_TAC(MATCH_MP S2N_GUC_CTX0_KEYS
    (CONJ hf (CONJ fr (CONJ (rel m0) (CONJ nz (rel mk)))))) g;;

(* The relations of the transcript states at the end                         *)

let S2N_GUC_STATES_REL_TAC (asl,w as g) =
  let mn = el 2 (snd(strip_comb w)) in
  let rel = snd(find (fun (_,th) ->
    s2n_guc_is_frame "s2n_guc_states_rel" (concl th)) asl) in
  let pw = snd(find (fun (_,th) -> concl th =
    `PAIRWISE (\x y. ~(x = y))
       (s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64))`) asl)
  and hf = snd(find (fun (_,th) ->
    s2n_guc_is_frame "s2n_handshake_hashes_frame_gcc13_O2" (concl th) &&
    rand(concl th) = mn &&
    el 3 (snd(strip_comb(concl th))) = `[word 0; (ctx:num->int64) 0]`) asl) in
  ACCEPT_TAC(MATCH_MP S2N_GUC_STATES_REL_FRAME (CONJ rel (CONJ pw hf))) g;;

(* The memory of the transcript states at the end                            *)

let S2N_GUC_STATES_MEM_TAC (asl,w as g) =
  let sv = rand w in
  let c0 = snd(find (s2n_guc_is_carry o concl o snd) asl) in
  let bth = snd(find (fun (_,th) -> concl th =
              vsubst [sv,`s:armstate`]
                `read (memory :> bytes(hs:int64,440)) s = hsb`) asl) in
  ACCEPT_TAC(MP (SPEC sv c0) bth) g;;

(* The end of a path                                                         *)

let S2N_GUC_POST_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let zth = mapfilter (fun (_,th) ->
      if concl th = vsubst [sv,`s:armstate`]
                     `read (memory :> bytes(us:int64,40)) s = 0`
      then MATCH_MP S2N_GUC_ZERO40_FLAGS th else fail()) asl in
    S2N_GUC_IN_BLOCK_TAC THEN MAP_EVERY ASSUME_TAC zth THEN
    S2N_GUC_FINAL_STATE_TAC sv THEN
    W(fun (asl,w) ->
      let mf = s2n_guc_value `read (memory :> bytes(ka:int64,kl:num))` sv
                (asl,w) in
      let hv = hd(mapfilter (fun (_,th) -> match concl th with
                 Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),
                                _),_),_) -> hh
               | _ -> fail()) asl) in
      let success = exists (fun (_,th) -> concl th =
        vsubst [sv,`s:armstate`] `read X0 s = word 0`) asl in
      SUBGOAL_THEN
       (list_mk_icomb "s2n_handshake_hashes_frame_gcc13_O2"
         [`mdr:num->int64->num->byte list->bool`; `ko:num->K`; `m:num`;
          `[word 0; (ctx:num->int64) 0]`; mf])
       ASSUME_TAC THENL [S2N_GUC_HFRAME_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       (list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                     [mf; `(ctx:num->int64) 0`; `0`; `[]:byte list`]))
       ASSUME_TAC THENL [S2N_GUC_CTX0_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      EXISTS_TAC mf THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      if success then
        DISJ1_TAC THEN
        SUBGOAL_THEN (list_mk_icomb "s2n_guc_states_rel"
          [`mds:num->int64`; `mdr:num->int64->num->byte list->bool`; mf;
           `ctx:num->int64`; `bss:num->byte list`]) ASSUME_TAC THENL
         [S2N_GUC_STATES_REL_TAC; ALL_TAC] THEN
        SUBGOAL_THEN (vsubst [sv,`s:armstate`]
          `s2n_guc_states_mem pc hs ctx bss s`) ASSUME_TAC THENL
         [S2N_GUC_STATES_MEM_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        TRY(MATCH_MP_TAC S2N_GUC_HH_REBUILD THEN ASM_REWRITE_TAC[] THEN
            REWRITE_TAC[s2n_hash_state_gcc13_O2; GSYM WORD_ADD_ASSOC;
                        GSYM WORD_ADD] THEN
            CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
            ASM_REWRITE_TAC[LENGTH] THEN
            MAP_EVERY UNDISCH_TAC [`ha <= 7`] THEN ARITH_TAC) THEN
        TRY(REWRITE_TAC[tls_transcript_hash] THEN ASM_REWRITE_TAC[] THEN
            REWRITE_TAC[GSYM S2N_GUC_EQ1] THEN ASM_REWRITE_TAC[] THEN
            CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
            MATCH_MP_TAC S2N_GUC_CONTENT_N THEN ASM_REWRITE_TAC[] THEN
            NO_TAC) THEN
        ALL_TAC
      else
        TRY DISJ2_TAC THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        EXISTS_TAC hv THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The preparation of the goal and of the initial state.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_guc_bigstack =
  `word_sub stackpointer (word(sk + 208)):int64,(sk + 208) + 736`
and s2n_guc_tailstack =
  `word_sub (word_add stackpointer (word 736)) (word(sk + 208)):int64`;;

(* The statement as assumptions: the contracts, the separations (the stack   *)
(* region split into the frame and the window of the callees), small facts,  *)
(* the keys contracts, the preserved registers                               *)

let S2N_GUC_PRE_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `us:int64`; `mode:int32`; `hs:int64`; `sec:int64`;
    `cs:int64`; `prf:int32`; `ha:num`; `ms:(byte list)list`;
    `ctx:num->int64`; `bss:num->byte list`; `wa:num`; `wr:bool`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `h:H`; `cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 736 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `msf:int64`; `mmf:int64`; `tga:int64`; `cpf:int64`; `mdf:int64`;
    `szf:int64`; `fnf:int64`; `xff:int64`; `nwf:int64`; `fcf:int64`;
    `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 944 = (sk + 208) + 736`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 7 th [] in
    let msc,rest = CONJ_PAIR rest in
    MAP_EVERY ASSUME_TAC fs THEN
    S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN
    ASSUME_TAC msc THEN
    LABEL_TAC "memset" (MATCH_MP S2N_GUC_MEMSET_ZERO msc) THEN
    STRIP_ASSUME_TAC rest) THEN
  RULE_ASSUM_TAC(fun th -> match concl th with
      Comb(Comb(Const("nonoverlapping",_),_),r) when S2N_GUC_IS_STACK r ->
        ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
    | _ -> th) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 736):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 208) + 736 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_GUC_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> can (find_term (fun t ->
     t = s2n_guc_bigstack || t = s2n_guc_tailstack)) (concl th)))) THEN
  MAP_EVERY (fun i ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral i; `736`]
                 S2N_GUC_SLOT_NZ) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC];
                    DISCH_TAC])
   [80; 144] THEN
  MP_TAC(SPECL [`hs:int64`; `s2n_handshake_hashes_size:num`; `440`]
               S2N_GUC_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  DISCH_TAC] THEN
  MP_TAC(SPECL [`hs:int64`; `s2n_handshake_hashes_size:num`;
                `56 * (ha - 1)`] S2N_GUC_NZ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `ha <= 7` THEN ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `~bit 1 (word 1:byte)` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `HL(ha:num):num`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(bss:num->byte list) ha`)) THEN
  SUBGOAL_THEN `16 <= HL(ha:num) /\ HL ha <= 64` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `HL(ha:num):num`)) THEN
    MATCH_MP_TAC S2N_GUC_HL_BOUNDS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  S2N_GUC_KEYS2_TAC THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
  ALLOC_PRESERVED_TAC "x25_init" `X25` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  ENSURES_INIT_TAC "s0";;

(* The initial state: the snapshot of the heap, the mode as word_zx x2, the  *)
(* handshake hashes split (the memory of the transcript states as a fact for *)
(* any state with the same 440 bytes at hs, as hsb at s0), the pure facts of *)
(* the state of ha and the workspace's context                               *)

let S2N_GUC_S0_TAC =
  FIRST_ASSUM(fun th ->
    if is_comb(concl th) &&
       fst(strip_comb(concl th)) = `aligned_bytes_loaded:armstate->int64->
                                     byte list->bool`
    then MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
          [S2N_GUC_PREFIX; S2N_GUC_SERVER_CONTEXT; S2N_GUC_CLIENT_CONTEXT]
    else NO_TAC) THEN
  S2N_GUC_SNAPSHOT_TAC `s0:armstate` THEN
  (* the GOT entry of memset in the form of the load of the PLT stub *)
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes64(word(pc + got_memset))) s0 = msf`
    then ASSUME_TAC(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV(REWR_CONV
           (INST_TYPE [`:64`,`:N`] WORD_ADD)))) th)
    else NO_TAC) THEN
  S2N_WARG_TAC `mode:int32` `x2:int64` THEN
  ABBREV_TAC `hsb = read (memory :> bytes(hs,440)) s0` THEN
  FIRST_X_ASSUM(fun th0 -> match strip_comb(concl th0) with
      Const("s2n_handshake_hashes_gcc13_O2",_),_ ->
    let th = REWRITE_RULE[S2N_GUC_HH_SPLIT] th0 in
    let c1,r1 = CONJ_PAIR th in
    let c2,r2 = CONJ_PAIR r1 in
    let c3,c4 = CONJ_PAIR r2 in
    ASSUME_TAC c2 THEN ASSUME_TAC c4 THEN
    STRIP_ASSUME_TAC(S2N_GUC_ADDR_RULE (MATCH_MP S2N_GUC_WS_CTX c3)) THEN
    ASSUME_TAC c1
    | _ -> NO_TAC) THEN
  SUBGOAL_THEN
   `!s. read (memory :> bytes(hs,440)) s = hsb
        ==> s2n_guc_states_mem pc hs ctx bss s`
   ASSUME_TAC THENL
   [X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_GUC_STATES_MEM_FRAME THEN
    EXISTS_TAC `s0:armstate` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> match strip_comb(concl th) with
      Const("s2n_guc_states_mem",_),_ -> true | _ -> false)) THEN
  FIRST_ASSUM(fun th -> match strip_comb(concl th) with
      Const("s2n_guc_states_rel",_),_ ->
        STRIP_ASSUME_TAC(MP (SPEC `ha:num`
            (REWRITE_RULE[s2n_guc_states_rel] th))
          (CONJ (ASSUME `1 <= ha`) (ASSUME `ha <= 7`)))
    | _ -> NO_TAC) THEN
  FIRST_ASSUM(fun pw -> match strip_comb(concl pw) with
      Const("PAIRWISE",_),_ ->
        STRIP_ASSUME_TAC(MP (SPECL [`ctx:num->int64`; `ha:num`]
          S2N_GUC_CTX_NE) (CONJ pw (CONJ (ASSUME `1 <= ha`)
                                         (ASSUME `ha <= 7`))))
    | _ -> NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
                 REWRITE_RULE[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_GUC_PRE_TAC THEN S2N_GUC_S0_TAC THEN
  S2N_GUC_GO_TAC S2N_GUC_HANDLERS THEN S2N_GUC_POST_TAC);;
