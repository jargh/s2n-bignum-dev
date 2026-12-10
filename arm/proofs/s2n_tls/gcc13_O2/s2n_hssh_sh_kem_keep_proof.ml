(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lemma of s2n_hssh_sh_kem_keep_spec.ml:                       *)
(* S2N_HSSH_SH_KEM_KEEP, the lemma of the callbacks of the list of the TLS   *)
(* 1.3 ServerHello with the key-carrying contracts and the relation          *)
(* s2n_shkx_JK_gcc13_O2 (the committed relation, and the clause that the     *)
(* regions of the KEM parameters are as before). The proved theorem is       *)
(* S2N_HSSH_SH_KEM_KEEP_PROVED (the name of the assumed spec is not          *)
(* rebound).                                                                 *)
(*                                                                           *)
(* The proof is that of the committed lemma                                  *)
(* (S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2 of                                   *)
(* s2n_hssh_server_hello_send_kx_callbacks_proof.ml), whose helpers it uses: *)
(*                                                                           *)
(*  - supported_versions (type 0) and pre_shared_key (type 2): the relation  *)
(*    with the clause is that of the unchanged kex_params (the clause holds  *)
(*    for kx' = kx), S2N_HSKK_J_OTHER, so the lifting lemma applies as it    *)
(*    does there.                                                            *)
(*  - key_share (type 1, an ECDHE curve): S2N_HSKK_KEYSHARE, the jcontract   *)
(*    of s2n_server_key_share_send for the relation with the clause. It is   *)
(*    the proof of S2N_SHKX_KEYSHARE with the theorem of the function with   *)
(*    the kept regions (S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_    *)
(*    SUBROUTINE_CORRECT of s2n_server_key_share_send_kept_spec.ml: the      *)
(*    ECDHE branch keeps the slot at conn + 760 and the 24 bytes at conn +   *)
(*    832, which are the ghost ss0 there), and these changes:                *)
(*    * the invariant of the frame (S2N_SHKX_ENSURES_KEEP) has also the 72   *)
(*      bytes at conn + 680, the 48 bytes at conn + 784 and the slot at      *)
(*      conn + 864, which are outside the frame of the function (the keep    *)
(*      tactic of the committed proof reads 8 bytes: S2N_HSKK_KEEPS_TAC has  *)
(*      the reads of bytes(a,k) as well), and the slot at conn + 760, which  *)
(*      is zero by the precondition;                                         *)
(*    * the clause is proved from those facts and the postcondition of the   *)
(*      function (S2N_HSKK_KEPT_TAC), with the regions as numbers            *)
(*      (s2n_hssh_range of kx: S2N_HSKK_RANGE, S2N_HSKK_RANGE_SPLIT).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_kem_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_kept_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_server_hello_send_kx_callbacks_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The regions of the kex_params as numbers: from the bytes of a             *)
(* state, and split in two.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSKK_RANGE = prove
 (`!(conn:int64) (kx:num) off n (s:armstate).
     read (memory :> bytes(word_add conn (word 592),440)) s = kx /\
     592 <= off /\ off + n <= 592 + 440
     ==> s2n_hssh_range kx off n =
         read (memory :> bytes (word_add conn (word off),n)) s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `kx:num`)) THEN
  REWRITE_TAC[s2n_hssh_range; READ_COMPONENT_COMPOSE; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `word_add (word_add conn (word 592)) (word(off - 592)):int64 =
                word_add conn (word off)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MIN (440 - (off - 592)) n = n` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_HSKK_MOD_SPLIT = prove
 (`!y N M. ~(N = 0) /\ ~(M = 0)
           ==> y MOD (N * M) = y MOD N + N * ((y DIV N) MOD M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y:num`; `N:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`y DIV N`; `M:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = y DIV N` THEN ABBREV_TAC `r = y MOD N` THEN
  ABBREV_TAC `q2 = q DIV M` THEN ABBREV_TAC `r2 = q MOD M` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q2:num` THEN
  SUBGOAL_THEN `N * (r2 + 1) <= N * M` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_HSKK_RANGE_SPLIT = prove
 (`!kx off n m.
     592 <= off
     ==> s2n_hssh_range kx off (n + m) =
         s2n_hssh_range kx off n +
         2 EXP (8 * n) * s2n_hssh_range kx (off + n) m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_hssh_range] THEN
  SUBGOAL_THEN `(off + n) - s2n_connection__kex_params =
                (off - s2n_connection__kex_params) + n`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * (a + n) = 8 * a + 8 * n`; EXP_ADD;
              GSYM DIV_DIV; ARITH_RULE `8 * (n + m) = 8 * n + 8 * m`] THEN
  ABBREV_TAC `y = kx DIV 2 EXP (8 * (off - s2n_connection__kex_params))` THEN
  MATCH_MP_TAC S2N_HSKK_MOD_SPLIT THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Frames that keep the reads of bytes(a,k) of the connection: those of the  *)
(* regions of the allocator are apart from the connection, as for the reads  *)
(* of 8 bytes of the committed proof; S2N_HSKK_KEEPS_TAC is its keep tactic  *)
(* with these reads.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HSKK_REGIONS_BYTES = CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES);;

let S2N_HSKK_REGIONS_KEEP_TAC : tactic =
  fun (asl,w) ->
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),
              Comb(Comb(Const("MAP",_),_),_)),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let rl = rand(rand(rator(rator(concl mth)))) in
    let a,k = dest_pair(rand(rand c)) in
    let pth = SPECL [a; k; rl; s; s'] S2N_HSKK_REGIONS_BYTES in
    (MP_TAC pth THEN ANTS_TAC THENL
      [CONJ_TAC THENL
        [MATCH_MP_TAC(ISPEC `conn:int64` S2N_SHKX_ALL_PIECE) THEN
         CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
         ACCEPT_TAC mth];
       DISCH_THEN ACCEPT_TAC]) (asl,w);;

let rec S2N_HSKK_KEEPS_TAC g =
  ((MATCH_MP_TAC S2N_SHKX_SEQ_KEEPS THEN CONJ_TAC THEN
    S2N_HSKK_KEEPS_TAC) ORELSE
   (REPEAT GEN_TAC THEN DISCH_TAC THEN
    (S2N_SHKX_REGIONS_KEEP_TAC ORELSE S2N_HSKK_REGIONS_KEEP_TAC ORELSE
     S2N_SHKX_MAYCHANGE_KEEP_TAC))) g;;

(* ------------------------------------------------------------------------- *)
(* The invariant tactic of the committed proof, for the conjuncts that are   *)
(* reads of a component (a conjunct that does not depend on the state is     *)
(* kept by any frame), with the keep tactic above.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HSKK_INVARIANT_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    let s,w1 = dest_forall w in
    let s',w2 = dest_forall w1 in
    let ant = lhand w2 in
    let jt = lhand ant and ct = rand ant in
    let frame = rator(rator ct) in
    let keep c =
      let g = list_mk_forall([s; s'],
        mk_imp(list_mk_comb(frame,[s; s']),
               mk_eq(mk_comb(c,s'),mk_comb(c,s)))) in
      TAC_PROOF((asl,g),S2N_HSKK_KEEPS_TAC) in
    let kths = mapfilter (fun t -> keep(rator(lhs t))) (conjuncts jt) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun cth ->
      REWRITE_TAC(map (fun k -> MP (SPECL [s; s'] k) cth) kths)) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The jcontract of the key_share callback for an ECDHE curve, as that of    *)
(* the committed S2N_SHKX_KEYSHARE_STMT, with the relation that has the      *)
(* clause on the regions of the KEM parameters.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HSKK_KEYSHARE_STMT =
  let stmt = subst [`s2n_shkx_JK_gcc13_O2`, `s2n_shkx_J_gcc13_O2`]
               S2N_SHKX_KEYSHARE_STMT in
  if frees stmt <> [] || stmt = S2N_SHKX_KEYSHARE_STMT
  then failwith "S2N_HSKK_KEYSHARE_STMT" else stmt;;

(* ------------------------------------------------------------------------- *)
(* Facts of the proof of S2N_HSKK_KEYSHARE: the ranges and the slots of the  *)
(* kex_params at a state s, whose bytes are kx, as the reads of s.           *)
(* ------------------------------------------------------------------------- *)

let S2N_HSKK_RANGE_FACT_TAC (off,n) =
  MP_TAC(SPECL [`conn:int64`; `kx:num`; mk_small_numeral off;
                mk_small_numeral n; `s:armstate`] S2N_HSKK_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC; ARITH_TAC];
    DISCH_TAC];;

let S2N_HSKK_SLOT_FACT_TAC k =
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `kx:num`; mk_small_numeral k]
               S2N_SHKX_SLOT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; DISCH_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

(* The goal left of J s after the slots: the slot of the hybrid key is zero, *)
(* from the kex_params of the precondition                                   *)

let S2N_HSKK_J_TAC =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_kssg_kex_gcc13_O2")) (concl th)
    then MP_TAC(SPEC `s:armstate` (REWRITE_RULE[s2n_kssg_kex_gcc13_O2] th))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

(* The clause of the regions of the KEM parameters, at the final state s:    *)
(* from the invariant (the ranges at 680 and 784 (48 bytes), the slot at     *)
(* 864), the 24 bytes at 832 of the callee's postcondition (the ghost) and   *)
(* the slot at 760 (zero)                                                    *)

let S2N_HSKK_KEPT_TAC =
  REWRITE_TAC[s2n_hssh_kem_kept] THEN
  ABBREV_TAC
   `kx' = read (memory :> bytes(word_add conn (word 592),440)) s` THEN
  MAP_EVERY (fun (off,n) ->
    MP_TAC(SPECL [`conn:int64`; `kx':num`; mk_small_numeral off;
                  mk_small_numeral n; `s:armstate`] S2N_HSKK_RANGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC; ARITH_TAC];
      DISCH_TAC])
   [680,72; 784,48; 832,24] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `kx':num`; mk_small_numeral k]
                 S2N_SHKX_SLOT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; DISCH_TAC] THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)))
   [168; 272] THEN
  MP_TAC(SPECL [`kx':num`; `784`; `48`; `24`] S2N_HSKK_RANGE_SPLIT) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`kx:num`; `784`; `48`; `24`] S2N_HSKK_RANGE_SPLIT) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `word 0:int64` THEN CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `read (memory :> bytes64 (word_add conn (word 760))) s` THEN
      CONJ_TAC THENL
       [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes64 (word_add conn (word 864))) s` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]];;

(* ------------------------------------------------------------------------- *)
(* The proof: that of S2N_SHKX_KEYSHARE (the contents of the live            *)
(* blocks and the state of the allocator are chosen at each state,           *)
(* the theorem of s2n_server_key_share_send is applied to them, its          *)
(* frame lies in that of the contract), with the theorem that has            *)
(* the kept regions, the invariant of the regions and slots that             *)
(* its frame leaves, and the clause of the relation at the end.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HSKK_KEYSHARE = prove
 (S2N_HSKK_KEYSHARE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_jcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `kx:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `m:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  (* The ghosts of the theorem: the contents of the live blocks at the     *)
  (* state                                                                  *)
  MATCH_MP_TAC(INST_TYPE [`:int64#num->num`,`:B`] S2N_SHKX_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(c:int64#num->num) (s:armstate).
      ALL (\blk. read (memory :> bytes blk) s = c blk)
          ((live:H->(int64#num)list) (h:H))` THEN
  EXISTS_TAC `\(c:int64#num->num). !bb. MEM bb blocks ==> c bb = cont bb` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `\blk:int64#num. read (memory :> bytes blk) s` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks`)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `cont':int64#num->num` THEN BETA_TAC THEN DISCH_TAC THEN
  (* The two bytes at ckem + 14 of the state: the ghost pklen of the       *)
  (* theorem (the statement has them under ~(ckem = word 0) only)          *)
  MATCH_MP_TAC(INST_TYPE [`:int16`,`:B`] S2N_SHKX_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(x:int16) (s:armstate).
      read (memory :> bytes16(word_add ckem
             (word s2n_kem__public_key_length))) s = x` THEN
  EXISTS_TAC `\(x:int16). T` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `read (memory :> bytes16(word_add ckem
                  (word s2n_kem__public_key_length))) s` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `pk2:int16` THEN BETA_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  (* The theorem of the function for those contents                        *)
  ABBREV_TAC `kp:int64#H = (alloc:H->num->int64#H) (h:H) 0` THEN
  MP_TAC(SPECL
   [`conn:int64`; `out:int64`; `curve:int64`; `word 0:int64`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `eprefs:int64`; `ccurve:int64`;
    `cpkey:int64`; `ciana:int16`; `cnid:int32`; `ccs:byte`; `cgk:int64`;
    `skem:int64`; `kprefs:int64`; `cnt:byte`; `groups:int64`;
    `g:num->int64`; `ids:num->int16`; `word 0:int16`; `word 0:int64`;
    `ckg:int64`; `ckem:int64`; `pk2:int16`; `cpkdata:int64`;
    `cpksz:int32`; `word 0:int64`; `word 0:byte`; `word 0:int64`;
    `word 0:int32`; `word 0:int16`; `word 0:int16`; `[]:byte list`;
    `hcurve:int64`; `hnid:int32`; `hcs:byte`; `hgk:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `m:num`; `h:H`; `cont':int64#num->num`;
    `FST(kp:int64#H)`; `SND(kp:int64#H)`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`;
    `msf:int64`; `mmf:int64`; `cnf:int64`; `pif:int64`; `scf:int64`;
    `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`; `pff:int64`;
    `cff:int64`; `gef:int64`; `osf:int64`; `nrf:int64`; `enf:int64`;
    `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pub:num->num->byte list`; `kct:num->byte list->num->byte list`;
    `kss:num->byte list->num->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `s2n_hssh_range kx 832 24`]
   S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [(* The hypotheses of the theorem *)
    SUBGOAL_THEN
     `nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
        NONOVERLAPPING_TAC;
        NONOVERLAPPING_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> match t with
                Const("MEM",_) -> true | _ -> false)) (concl th) &&
         can (find_term (fun t -> match t with
                Const("contained",_) -> true | _ -> false)) (concl th)
      then
        ASSUME_TAC(REWRITE_RULE[MEM] (SPEC `curve:int64,32` th)) THEN
        ASSUME_TAC S2N_KSSG_FIRST_PAGE
      else NO_TAC) THEN
    MP_TAC(SPEC `conn:int64` S2N_KSSG_CONN_NULL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[ALL; ALLPAIRS; PAIR; VAL_WORD_0] THEN
    REPEAT(CONJ_TAC ORELSE DISCH_TAC) THEN S2N_KSSG_MP_TAC THEN
    S2N_KSSG_SIDE_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  (* The separation of the stuffer from the kex_params, and the theorem    *)
  (* with the invariant of the slots of the curve of the server and of the *)
  (* curve and the key of the client, which its frame leaves               *)
  SUBGOAL_THEN
   `nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      NONOVERLAPPING_TAC;
      NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP S2N_SHKX_ENSURES_KEEP o
     check (fun th -> match concl th with
       Comb(Comb(Comb(Comb(Const("ensures",_),_),_),_),_) -> true
     | _ -> false)) THEN
  EXISTS_TAC
   `\s:armstate.
      read (memory :> bytes64(word_add conn (word 600))) s =
      s2n_hssh_slot kx 600 /\
      read (memory :> bytes64(word_add conn (word 616))) s =
      s2n_hssh_slot kx 616 /\
      read (memory :> bytes64(word_add conn (word 624))) s =
      s2n_hssh_slot kx 624 /\
      read (memory :> bytes64(word_add conn (word 632))) s =
      s2n_hssh_slot kx 632 /\
      read (memory :> bytes64(word_add conn (word 640))) s =
      s2n_hssh_slot kx 640 /\
      read (memory :> bytes64(word_add conn (word 648))) s =
      s2n_hssh_slot kx 648 /\
      read (memory :> bytes64(word_add conn (word 656))) s =
      s2n_hssh_slot kx 656 /\
      read (memory :> bytes64(word_add conn (word 664))) s =
      s2n_hssh_slot kx 664 /\
      read (memory :> bytes64(word_add conn (word 672))) s =
      s2n_hssh_slot kx 672 /\
      read (memory :> bytes64(word_add conn (word 752))) s =
      s2n_hssh_slot kx 752 /\
      read (memory :> bytes64(word_add conn (word 768))) s =
      s2n_hssh_slot kx 768 /\
      read (memory :> bytes64(word_add conn (word 776))) s =
      s2n_hssh_slot kx 776 /\
      read (memory :> bytes64(word_add conn (word 856))) s =
      s2n_hssh_slot kx 856 /\
      read (memory :> bytes(word_add conn (word 680),72)) s =
      s2n_hssh_range kx 680 72 /\
      read (memory :> bytes(word_add conn (word 784),48)) s =
      s2n_hssh_range kx 784 48 /\
      read (memory :> bytes64(word_add conn (word 864))) s =
      s2n_hssh_slot kx 864 /\
      s2n_hssh_slot kx 760 = word 0` THEN
  REPEAT CONJ_TAC THENL
   [(* The frame *)
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_KSSG_FRAME_TAC;
    (* The invariant *)
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN S2N_HSKK_INVARIANT_TAC;
    (* The precondition: the slots from the kex_params *)
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                  `hwm:int32`; `fl:byte`; `s:armstate`] S2N_KSSG_KEX_READ) THEN
    ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC THEN
    MAP_EVERY S2N_HSKK_RANGE_FACT_TAC [680,72; 784,48; 832,24] THEN
    MAP_EVERY S2N_HSKK_SLOT_FACT_TAC [272; 168] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(SPECL [`conn:int64`; `s:armstate`; `kx:num`] S2N_SHKX_SLOTS) THEN
      ASM_REWRITE_TAC[] THEN S2N_HSKK_J_TAC] THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "s2n_kssg_kex_gcc13_O2")) (concl th)
      then MP_TAC(SPEC `s:armstate`
             (REWRITE_RULE[s2n_kssg_kex_gcc13_O2] th))
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "aligned_bytes_loaded")) (concl th)
      then MP_TAC(SPEC `s:armstate` th) else NO_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__state_machine))) s = sm /\
      read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__handshake_type))) s = htype /\
      read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__message_number))) s = mn /\
      read (memory :> bytes64(word_add conn
        (word s2n_connection__config))) s = config /\
      read (memory :> bytes64(word_add conn
        (word s2n_connection__security_policy_override))) s = override`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN S2N_KSSG_FIELD_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `ckem:int64 = word 0` then SUBST_ALL_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    (* The postcondition: the key pair, the keeping of ko, the relation J *)
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `ALL (\blk. read (memory :> bytes blk) s = c blk) l`) (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `!bb. MEM bb blocks ==> c bb = d bb`) (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `!b. MEM b blocks ==> MEM b l`) (concl th))) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
      EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `read (memory :> bytes(word_add conn (word 592),440)) s` THEN
      REWRITE_TAC[];
      EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o REWRITE_RULE[evp_kex_frame] o
        check (fun th -> can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "evp_kex_frame")) (concl th))) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      (* The outcome: the slots of the kex_params after the call, and the  *)
      (* pointer of the new key *)
      MP_TAC(SPECL [`conn:int64`; `s:armstate`;
                    `read (memory :> bytes(word_add conn (word 592),440)) s`]
                   S2N_SHKX_SLOTS) THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`;
                    `read (memory :> bytes(word_add conn (word 592),440)) s`;
                    `16`] S2N_SHKX_SLOT) THEN
      REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_CASES_TAC `read X0 s = word 0` THEN ASM_REWRITE_TAC[] THENL
       [STRIP_TAC THEN REWRITE_TAC[S2N_KSSG_W0] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
        EXISTS_TAC `tls_key_share_server
                     (ciana,(pub:num->num->byte list) (val(cnid:int32))
                            (k:num))` THEN
        REPEAT CONJ_TAC THENL
         [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[S2N_KSSG_LENGTH_ENTRY];
          REWRITE_TAC[];
          REWRITE_TAC[s2n_shkx_JK_gcc13_O2; s2n_shkx_J_gcc13_O2;
                      s2n_hssh_jks; LET_DEF; LET_END_DEF] THEN
          CONJ_TAC THENL
           [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
            CONJ_TAC THENL
           [(* the signing keys of the other pointers, from the tie *)
            FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[evp_kex_frame] o
              check (fun th -> can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "evp_kex_frame")) (concl th))) THEN
            FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `m':num`; `pk:int64`] o
              REWRITE_RULE[s2n_hssh_pkv_tie] o
              check (fun th -> can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "s2n_hssh_pkv_tie")) (concl th))) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
            X_GEN_TAC `q:int64` THEN STRIP_TAC THEN
            CONJ_TAC THEN
            FIRST_ASSUM(fun th -> MP_TAC(SPEC `q:int64` th) THEN
              ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                              DISCH_THEN ACCEPT_TAC]);
            (* the slots that the frame leaves *)
            REPEAT CONJ_TAC THENL
             (map (fun off -> MATCH_MP_TAC S2N_SHKX_EQ_TRANS THEN
               EXISTS_TAC (vsubst [mk_small_numeral off,`off:num`]
                 `read (memory :> bytes64(word_add conn (word off))) s`) THEN
               CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
               [600; 648; 656; 616; 624; 632; 640;
                664; 672; 752; 768; 776; 856])];
            S2N_HSKK_KEPT_TAC]];
        STRIP_TAC THEN REWRITE_TAC[S2N_KSSG_W0] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The relation of the types other than key_share (0 and 2): the clause on   *)
(* the regions of the KEM parameters is true for kx' = kx.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HSKK_J_OTHER = prove
 (`!(kv:num->int64->kex_obj option) (pkv:num->int64->num option)
    (pub:num->num->byte list) (ciana:int16) (cnid:int32) (ccs:byte).
     s2n_shkx_JK_gcc13_O2 kv pkv pub ciana cnid ccs 0 =
     (\d kx kx' m m'. kx' = kx /\ m' = m) /\
     s2n_shkx_JK_gcc13_O2 kv pkv pub ciana cnid ccs 2 =
     (\d kx kx' m m'. kx' = kx /\ m' = m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; s2n_shkx_JK_gcc13_O2; s2n_shkx_J_gcc13_O2;
              s2n_hssh_kem_kept; ARITH_EQ] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lemma.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HSSH_SH_KEM_KEEP_PROVED = prove
 (S2N_HSSH_SH_KEM_KEEP_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`r:byte list`; `v:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  let cc' = `s2n_esg_conn_gcc13_O2 T
              (s2n_extension_send_put_gcc13_O2
                (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v)
              kx wc hwm fl` in
  let base = [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let should th extra =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
    MP_TAC(SPECL (base @ [`conn:int64`; cc'] @ extra) th) THEN
    S2N_SHSC_FIELDS_TAC
  and send th extra =
    MATCH_MP_TAC S2N_EXTENSION_SEND_SEND_JLIFT THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`;
                          `free:H->int64->H`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(SPECL (base @ [`xa:int64`; `xl:num`; `xv:num`; `T`;
                          `conn:int64`; cc'] @ extra) th) THEN
    S2N_SHSC_FIELDS_TAC in
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_shsc_should_gcc13_O2; s2n_shsc_send_gcc13_O2;
              s2n_shsc_ps_gcc13_O2; s2n_shsc_b_gcc13_O2;
              s2n_shsc_l_gcc13_O2; s2n_shsc_d_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[ARITH_RULE `(0 < 2 <=> T) /\ (1 < 2 <=> T) /\
                          (2 < 2 <=> F) /\ (SUC 0 < 2 <=> T) /\
                          (SUC 1 < 2 <=> F) /\ (SUC 2 < 2 <=> F)`] THEN
  REWRITE_TAC[ETA_AX; S2N_HSKK_J_OTHER] THEN
  REPEAT CONJ_TAC THENL
   [(* supported_versions *)
    should S2N_SV_SHOULD_SEND
     [`word(cc DIV 2 EXP (8 * 163)):byte`; `word(cc DIV 2 EXP (8 * 92)):int32`;
      `word(cc DIV 2 EXP (8 * 161)):byte`;
      `word(cc DIV 2 EXP (8 * 162)):byte`];
    send S2N_SV_SEND [`word(cc DIV 2 EXP (8 * 162)):byte`];
    (* key_share *)
    should S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT [];
    MP_TAC(INST [`T`,`ins:bool`;
                 `s2n_extension_send_put_gcc13_O2
                   (s2n_server_hello_send_conn_gcc13_O2 cc r) 80 3 v`,
                 `cc:num`]
            (SPEC_ALL S2N_HSKK_KEYSHARE)) THEN
    CONV_TAC(DEPTH_CONV(S2N_SHSC_COND_CONV S2N_SHSC_BASE_BYTES)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[s2n_server_hello_send_conn_gcc13_O2] THEN
      REPEAT(MATCH_MP_TAC S2N_SHSC_PUT_BOUND THEN
             CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    (* pre_shared_key *)
    should S2N_CD1_SERVER_PSK_SHOULD_SEND [];
    send S2N_CD1_SERVER_PSK_SEND []]);;
