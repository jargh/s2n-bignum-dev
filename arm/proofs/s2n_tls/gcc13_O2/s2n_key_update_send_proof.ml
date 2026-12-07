(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_key_update_send_spec.ml. The paths are        *)
(* split by the flag after s2n_check_record_limit (c1: it is 0): then only   *)
(* the calls of s2n_connection_get_sequence_number, s2n_check_record_limit   *)
(* and s2n_atomic_flag_test are made and 0 is returned. Otherwise            *)
(* s2n_flush, s2n_blob_init, s2n_key_update_write, s2n_record_write, the     *)
(* contract of s2n_update_application_traffic_keys, s2n_atomic_flag_clear    *)
(* and a second s2n_flush follow, and each callee that fails gives a path    *)
(* of its own (the result -1 and a prefix of the bytes of the output; the    *)
(* failures of the two s2n_flush calls have the prefix m that the flush      *)
(* gives). The record layer after the key update is a new context (cv1',     *)
(* ivb', k', rcd', nxt') that the contract gives, which the second           *)
(* s2n_flush needs as its hypothesis. The helpers with the prefix S2N_KUS_   *)
(* are those of s2n_post_handshake_write_records_proof.ml (the stack         *)
(* bound, hiding the nonoverlapping facts that a step does not need, the     *)
(* facts about the fields of the crypto parameters); the frame at the end    *)
(* of a path is shown inside the window of sk + 128 bytes with sk symbolic   *)
(* (as in s2n_derive_secret_proof.ml, with offsets below the stack           *)
(* pointer); the bytes that s2n_record_write wrote are kept across the       *)
(* next calls as a guard on the whole buffer of out.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_update_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_helpers.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_KEY_UPDATE_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_key_update_send"];;

let s2n_kus_ex = S2N_KEY_UPDATE_SEND_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the stack pointer of the callees does not wrap around if that of  *)
(* the function does not; the flag after s2n_check_record_limit is 0 only if *)
(* it was and the limit was not reached; the conditions of the hypotheses.   *)
(* ------------------------------------------------------------------------- *)


let S2N_KUS_STACK_BOUND = prove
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

let S2N_KUS_NOWRAP = prove
 (`!N v m. v < N /\ m < N /\ m <= (v + m) MOD N ==> v + m < N`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `v + m < N` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`v:num`; `m:num`; `N:num`] MOD_ADD_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_ARITH_TAC);;

let S2N_KUS_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_KUS_CONTAINED_ALL = prove
 (`!(x:int64#num) (c:int64#num) (l:(int64#num)list).
     contained x c /\ ALL (nonoverlapping c) l
     ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `c:int64#num` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_KUS_NOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_KUS_RECORDS_APPEND = prove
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

let S2N_KUS_SUB_LIST_APPEND_RIGHT = prove
 (`!(l:A list) r m.
     SUB_LIST(0,LENGTH l + m) (APPEND l r) = APPEND l (SUB_LIST(0,m) r)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_KUS_FLUSH_ALERTS0 = prove
 (`!q. s2n_flush_alerts_gcc13_O2 q (word 0) = []`,
  REWRITE_TAC[s2n_flush_alerts_gcc13_O2]);;

let s2n_kus_hide = new_definition `s2n_kus_hide (p:bool) <=> p`;;

let s2n_kus_contains str sub =
  let n = String.length sub and m = String.length str in
  let rec go i = i + n <= m && (String.sub str i n = sub || go (i + 1)) in
  go 0;;

let s2n_kus_has_const names th =
  can (find_term (fun t -> is_const t && mem (fst(dest_const t)) names))
      (concl th);;

let s2n_kus_is_nov th =
  s2n_kus_has_const ["nonoverlapping"; "nonoverlapping_modulo"] th &&
  not (s2n_kus_has_const ["read"; "ensures"] th);;

let s2n_kus_is_stack_image th =
  s2n_kus_contains (string_of_term (concl th)) "stackpointer";;

let S2N_KUS_HIDE =
  W(fun (asl,w) ->
    let ths = filter (fun th -> s2n_kus_is_nov th &&
                                not (s2n_kus_is_stack_image th))
                     (map snd asl) in
    if ths = [] then ALL_TAC else
    let conj = end_itlist CONJ ths in
    MAP_EVERY (fun th -> let c = concl th in
      FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = c))) ths THEN
    ASSUME_TAC (EQ_MP (SYM (SPEC (concl conj) s2n_kus_hide)) conj));;

let S2N_KUS_UNHIDE =
  W(fun (asl,w) ->
    let hs = filter (fun (_,th) -> match concl th with
       Comb(Const("s2n_kus_hide",_),_) -> true | _ -> false) asl in
    MAP_EVERY (fun (_,th) -> let c = concl th in
      FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = c)) THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_kus_hide] th))) hs);;

let S2N_KUS_KEEP keeps =
  W(fun (asl,w) ->
    let drops = filter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),
              (Comb(Comb(Const("read",_),
                         Comb(Comb(Const(":>",_),Const("memory",_)),_)),
                    Var("s0",_)) as l)),_) ->
          let s = string_of_term l in
          not (exists (s2n_kus_contains s) keeps)
      | _ -> false) asl in
    MAP_EVERY (fun (_,th) -> let c = concl th in
      FIRST_X_ASSUM(K ALL_TAC o check (fun th' -> concl th' = c))) drops);;

let S2N_KUS_FIELDS_TAC =
  MAP_EVERY (fun x -> MAP_EVERY (s2n_rwh_field_fact_gen `cpar:int64` x)
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`; `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`; `(cfg:int64),s2n_config_size`;
    `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    `(word_sub (stackpointer:int64) (word sk):int64),sk + 128`;
    `(word 0:int64),1`])
   [`(sa:int64),8`; `(ivp:int64),12`;
    `(word_add (keyp:int64) (word 8):int64),8`];;

let s2n_kus_sim th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_kus_ex, th);;

let s2n_kus_flush_args =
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

(* The value v of a fact read c s = v about the state s *)

let s2n_kus_value asl t =
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = t) asl)));;

let S2N_KUS_SP_LEMMA = prove
 (`!sp:int64 k n. k <= n /\ n <= val(word_add sp (word k))
                  ==> n - k <= val sp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  SPEC_TAC(`val(sp:int64)`,`v:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LET_TRANS THEN
    EXISTS_TAC `(v + k MOD 2 EXP 64) MOD 2 EXP 64` THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k <= (v + k) MOD 2 EXP 64` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `n <= (v + k MOD 2 EXP 64) MOD 2 EXP 64`
      then MP_TAC(REWRITE_RULE[ASSUME `k MOD 2 EXP 64 = k`] th)
      else NO_TAC) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `v + k < 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KUS_NOWRAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;

let S2N_KUS_SP_LEMMA2 = prove
 (`!sp:int64 k n. k <= n /\ n <= val(word_add sp (word k))
                  ==> val sp + k < 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  SPEC_TAC(`val(sp:int64)`,`v:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LET_TRANS THEN
    EXISTS_TAC `(v + k MOD 2 EXP 64) MOD 2 EXP 64` THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k <= (v + k) MOD 2 EXP 64` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `n <= (v + k MOD 2 EXP 64) MOD 2 EXP 64`
      then MP_TAC(REWRITE_RULE[ASSUME `k MOD 2 EXP 64 = k`] th)
      else NO_TAC) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC S2N_KUS_NOWRAP THEN ASM_REWRITE_TAC[]);;

let S2N_KUS_VAL_ADD = prove
 (`!sp:int64 k. val sp + k < 2 EXP 64
                ==> val(word_add sp (word k)) = val sp + k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_KUS_LOCAL = prove
 (`!sp:int64 k m. val sp + 128 < 2 EXP 64 /\ k + m <= 128
                  ==> val(word_add sp (word k)) + m <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(sp:int64) + k < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_KUS_VAL_ADD] THEN ASM_ARITH_TAC);;

let S2N_KUS_ODATA5 = prove
 (`!odata:int64 osize:int32 c n:int64.
     5 + (if c = n then 5 else 22) <= val osize /\
     val odata + val osize <= 2 EXP 64
     ==> val odata + 5 < 2 EXP 64`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The start of the proof: the variables, the stack pointer as the bottom of *)
(* the frame of the function (128 bytes) and the hypotheses as assumptions,  *)
(* with the contract of s2n_record_writev for the content types TLS_ALERT    *)
(* and TLS_HANDSHAKE, which s2n_flush and s2n_record_write need.             *)
(* ------------------------------------------------------------------------- *)

let s2n_kus_ne ct =
  let tm = mk_comb(`(~):bool->bool`,
             mk_eq(mk_comb(`word:num->byte`,mk_small_numeral ct),
                   `word 20:byte`)) in
  EQT_ELIM((WORD_REDUCE_CONV THENC REWRITE_CONV[]) tm);;

let S2N_KUS_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `blocked:int64`; `cfl:int32`; `cfg:int64`;
    `fflags:byte`; `w:byte`; `sendf:int64`; `ctx:int64`; `cv1:num`;
    `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`;
    `p:byte list`; `wbo:int64`; `kup:int32`; `c0:byte`; `rv:byte`;
    `lim:int64`; `mx:num`; `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `sv:num`;
    `io:int64`; `iol:num`; `st:num`; `outp:num->byte list`;
    `intr:num->num`; `ovr:int32`; `mfl:int16`; `htype:int32`;
    `mode:int32`; `spv:byte`; `ip:int64`; `cp:int64`; `spp:int64`;
    `cpar:int64`; `cs:int64`; `ra:int64`; `c:int64`; `flg:int32`;
    `cty:int32`; `fiv:byte`; `riv:byte`; `tag:byte`; `ivp:int64`;
    `ivb:byte list`; `keyp:int64`; `actx:int64`; `encf:int64`; `a:num`;
    `k:byte list`; `mst:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 128 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `sk:num`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbig,rest = CONJ_PAIR rest in
    let skbig,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let wvall,rest = CONJ_PAIR rest in
    let uc,rest = CONJ_PAIR rest in
    let wva = MP (SPEC `word 21:byte` wvall) (s2n_kus_ne 21)
    and wvh = MP (SPEC `word 22:byte` wvall) (s2n_kus_ne 22) in
    let facts,sl8,_ = s2n_rwh_assume_all wva in
    let ctxp,_,_ = s2n_rwh_parts wva in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbig THEN ASSUME_TAC skbig THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC mmc THEN ASSUME_TAC sc THEN
    ASSUME_TAC wvall THEN ASSUME_TAC wva THEN ASSUME_TAC wvh THEN
    ASSUME_TAC uc THEN facts THEN
    MAP_EVERY ASSUME_TAC
     [el 3 ctxp; el 4 ctxp; el 5 ctxp; el 6 ctxp; el 7 ctxp; el 8 ctxp;
      el 9 ctxp; el 10 ctxp; el 11 ctxp; el 12 ctxp] THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest) THEN sl8);;


(* ------------------------------------------------------------------------- *)
(* The calls of the small callees: the argument of s2n_connection_get_       *)
(* sequence_number in w1 as a 32-bit value, the pointer to the sequence      *)
(* number, and the value 8 of the size of the blob that it sets up.          *)
(* ------------------------------------------------------------------------- *)

let S2N_KUS_VAL8 = prove
 (`val(word 8:int32) = 8 /\ val(word 8:int64) = 8`,
  CONJ_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

let S2N_KUS_SEQ_PTR = prove
 (`!mode:int32 p:int64 cl sr sa.
     word_add p (word(if mode = word 1 then cl else sr)) = sa
     ==> (if val mode = 1 then word_add p (word cl) else word_add p (word sr))
         = sa`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(val(mode:int32) = 1) <=> (mode = word 1)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_1]; ALL_TAC] THEN
  ASM_CASES_TAC `mode:int32 = word 1` THEN ASM_REWRITE_TAC[]);;

(* The value of a 32-bit register as the 32-bit value that was loaded *)

let s2n_kus_w_tac reg v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN
     (mk_eq(mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
                            reg),s),v))
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
      TRY(CONV_TAC WORD_REDUCE_CONV);
      ALL_TAC]);;

let S2N_KUS_MODE01 = prove
 (`!mode:int32. val mode <= 1 ==> val mode = 0 \/ val mode = 1`,
  REPEAT GEN_TAC THEN ARITH_TAC);;

let S2N_KUS_C1 = prove
 (`!(b:bool) (k:int32). (if b then word 1 else k) = word 0
                        ==> (if b then word 1 else k) = k`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THEN
  TRY(CONV_TAC WORD_REDUCE_CONV));;

let S2N_KUS_C1K = prove
 (`!(b:bool) (k:int32). (if b then word 1 else k) = word 0 ==> k = word 0`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* The addresses of the locals of the frame (the sequence number blob at     *)
(* 80, the 5-byte buffer at 72 and its blob at 104) are not NULL             *)

let s2n_kus_nz a =
  SUBGOAL_THEN
   (subst [a,`a:int64`] `nonoverlapping (a:int64,1) (word 0:int64,1)`)
   ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (subst [a,`a:int64`] `~(a:int64 = word 0)`) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RWH_NONZERO THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[ARITH]; ALL_TAC];;

let S2N_KUS_NZ_TAC =
  MAP_EVERY (s2n_kus_nz o (fun n -> subst [mk_small_numeral n,`n:num`]
                             `word_add stackpointer (word n):int64`))
    [72; 80; 104];;

(* The fact that the pointer that the blob over the sequence number gets is  *)
(* that of the record layer, from the context                                *)

let s2n_kus_seq_fact =
  W(fun (asl,w) ->
    let own = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),l),Var("sa",_)) ->
          (match strip_comb l with
             Const("s2n_record_writev_own_gcc13_O2",_),_ -> true
           | _ -> false)
      | _ -> false) asl) in
    ASSUME_TAC(MATCH_MP S2N_KUS_SEQ_PTR
      (REWRITE_RULE[s2n_record_writev_own_gcc13_O2] own)));;


(* ------------------------------------------------------------------------- *)
(* The preparation: the facts about the stack window, those about the fields *)
(* of the crypto parameters, the preserved registers, the initial state.     *)
(* ------------------------------------------------------------------------- *)

let s2n_kus_c1 =
  `(if val(lim:int64) <= tls_num(bytelist_of_num 8 sv)
    then word 1 else kup:int32) = word 0`;;

let S2N_KUS_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 128):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 128 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KUS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ASSUME_TAC(CONV_RULE(LAND_CONV NUM_REDUCE_CONV)
    (MATCH_MP (SPECL [`stackpointer:int64`; `128`; `4400`] S2N_KUS_SP_LEMMA)
      (CONJ (ARITH_RULE `128 <= 4400`)
            (ASSUME `4400 <=
                     val(word_add stackpointer (word 128):int64)`)))) THEN
  ASSUME_TAC(MATCH_MP (SPECL [`stackpointer:int64`; `128`; `4400`]
                             S2N_KUS_SP_LEMMA2)
    (CONJ (ARITH_RULE `128 <= 4400`)
          (ASSUME `4400 <=
                     val(word_add stackpointer (word 128):int64)`))) THEN
  ASSUME_TAC(MATCH_MP (SPECL [`stackpointer:int64`; `72`; `5`]
                             S2N_KUS_LOCAL)
    (CONJ (MATCH_MP (SPECL [`stackpointer:int64`; `128`; `4400`]
                           S2N_KUS_SP_LEMMA2)
            (CONJ (ARITH_RULE `128 <= 4400`)
                  (ASSUME `4400 <=
                     val(word_add stackpointer (word 128):int64)`)))
          (ARITH_RULE `72 + 5 <= 128`))) THEN
  ASSUME_TAC(MATCH_MP S2N_KUS_ODATA5
    (CONJ (ASSUME `5 + (if (c:int64) = word(pc + data_s2n_null_cipher)
                        then 5 else 22) <= val(osize:int32)`)
          (ASSUME `val(odata:int64) + val(osize:int32) <= 2 EXP 64`))) THEN
  S2N_KUS_FIELDS_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ASSUME_TAC S2N_KUS_VAL8 THEN
  FIRST_ASSUM(fun th ->
    if concl th = `val(mode:int32) <= 1`
    then ASSUME_TAC(MATCH_MP S2N_KUS_MODE01 th) else NO_TAC) THEN
  s2n_kus_seq_fact THEN S2N_KUS_NZ_TAC;;

let S2N_KUS_START_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  s2n_rwh_view_ghost_tac;;


(* ------------------------------------------------------------------------- *)
(* The calls of s2n_connection_get_sequence_number, s2n_check_record_limit   *)
(* and s2n_atomic_flag_test.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_kus_gs_call k =
  S2N_KUS_UNHIDE THEN
  s2n_kus_w_tac `W1` `mode:int32` THEN
  s2n_kus_sim S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`; `mode:int32`; `word_add stackpointer (word 80):int64`;
    `cpar:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_KUS_HIDE;;


(* Run to the first branch that the assumptions leave open, resolve it with  *)
(* them, and go on, at most n times                                          *)

let s2n_kus_go run =
  let rec go n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else if is_cond v
      then S2N_PC_TAC [VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
           go (n - 1)
      else go (n - 1)) in
  go;;




let s2n_kus_chk_call k =
  S2N_KUS_UNHIDE THEN
  W(fun (asl,w) ->
    let s = rand w in
    let bth = snd(find (fun (_,th) -> concl th =
      subst [s,`s:armstate`] `read (memory :> bytes(sa,8)) s = sv`) asl) in
    ASSUME_TAC(CONJUNCT2(REWRITE_RULE[READ_BYTES_EQ_BYTELIST] bth))) THEN
  s2n_kus_sim S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`; `word_add stackpointer (word 80):int64`; `cpar:int64`;
    `cs:int64`; `ra:int64`; `lim:int64`; `sa:int64`; `word 8:int32`;
    `bytelist_of_num 8 sv`; `kup:int32`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k THEN
  S2N_KUS_HIDE;;

let s2n_kus_ft_call k =
  S2N_KUS_UNHIDE THEN
  s2n_kus_sim S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word 4208):int64`;
    `(if val(lim:int64) <= tls_num(bytelist_of_num 8 sv)
      then word 1 else kup:int32)`; `pc:num`; `read X30 s`] k THEN
  S2N_KUS_HIDE;;


(* ------------------------------------------------------------------------- *)
(* The bytes that s2n_record_write wrote in the output stuffer, kept across  *)
(* the calls that follow through the whole buffer: a ghost for its contents  *)
(* and the guard form of the fact about the bytes of the record.             *)
(* ------------------------------------------------------------------------- *)

let S2N_KUS_BYTES_LOW = prove
 (`!(a:int64) n m buf (t:armstate).
     m <= n /\ read (memory :> bytes(a,n)) t = buf
     ==> read (memory :> bytes(a,m)) t = buf MOD 2 EXP (8 * m)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN n m = m`]);;

let S2N_KUS_BYTELIST_GUARD = prove
 (`!(a:int64) n m l buf (s:armstate).
     m <= n /\ read (memory :> bytes(a,n)) s = buf /\
     read (memory :> bytelist(a,m)) s = l
     ==> !s'. read (memory :> bytes(a,n)) s' = buf
              ==> read (memory :> bytelist(a,m)) s' = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s':armstate` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(a,m)) (s:armstate) =
                buf MOD 2 EXP (8 * m)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KUS_BYTES_LOW THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(a,m)) (s':armstate) =
                buf MOD 2 EXP (8 * m)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KUS_BYTES_LOW THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `read (memory :> bytelist(a,m)) (s:armstate) = l` THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* After s2n_record_write: the contents rkbuf of the whole buffer of out,    *)
(* and the guard that the bytes of the record are those of rk whenever the   *)
(* buffer has the contents rkbuf (the buffer is apart from what the later    *)
(* calls change; the bytes of the record alone would not be kept).           *)

let s2n_kus_freeze_tac =
  W(fun (asl,w) ->
    let s = rand w in
    let rd t = s2n_kus_value asl (subst [s,`s:armstate`] t) in
    let owc2 = rd `read (memory :> bytes32(word_add conn (word 1780))) s` in
    let rk = rand (rand owc2) in
    let lrk = mk_comb(`LENGTH:(byte list)->num`,rk) in
    let le = snd(find (fun (_,th) -> concl th =
               mk_binop `(<=):num->num->bool` lrk `val(osize:int32)`) asl) in
    let blt = vsubst [lrk,`n:num`; s,`s:armstate`; rk,`r:byte list`]
      `read (memory :> bytelist(odata,n)) s = (r:byte list)` in
    let bl = snd(find (fun (_,th) -> concl th = blt) asl) in
    let buf_tm = subst [s,`s:armstate`]
      `read (memory :> bytes(odata,val(osize:int32))) s` in
    let buf = `rkbuf:num` in
    SUBGOAL_THEN (mk_exists(buf,mk_eq(buf_tm,buf))) (X_CHOOSE_TAC buf) THENL
     [EXISTS_TAC buf_tm THEN REFL_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun eq ->
      if concl eq = mk_eq(buf_tm,buf)
      then ASSUME_TAC(MATCH_MP S2N_KUS_BYTELIST_GUARD
                        (end_itlist CONJ [le; eq; bl]))
      else NO_TAC));;

let s2n_kus_thaw_tac =
  W(fun (asl,w) ->
    let s = rand w in
    let g = snd(find (fun (_,th) -> is_forall(concl th) &&
                mem `rkbuf:num` (frees(concl th))) asl) in
    let th = SPEC s g in
    let x = snd(find (fun (_,x) -> concl x = lhand(concl th)) asl) in
    ASSUME_TAC(MP th x));;


(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC for a callee theorem simplified by simps (the      *)
(* values of closed terms such as val (word 0) in the instance).             *)
(* ------------------------------------------------------------------------- *)

let s2n_kus_sims simps (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try REWRITE_RULE simps (SPECL ilist subth) with Failure _ ->
        failwith "s2n_kus_sims: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
       (DISJ2_TAC THEN NONOVERLAPPING_TAC));
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "s2n_kus_sims: could not discharge the precondition"));;

let s2n_kus_simps =
  [VAL_WORD_0; ADD_CLAUSES; LE_0; LE_REFL; WORD_ADD_0; SUB_0; S2N_KUS_VAL8];;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_flush at the step k.                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_kus_flush_call k =
  S2N_KUS_UNHIDE THEN
  s2n_kus_sim S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   s2n_kus_flush_args k THEN
  TRY s2n_rwh_view_back_tac;;

(* ------------------------------------------------------------------------- *)
(* The message [24; 0; 0; 1; rv] and its record.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_KUS_VAL5 = prove
 (`val(word 5:int32) = 5 /\ val(word 5:int64) = 5`,
  CONJ_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

let S2N_KUS_LEN_MSG = prove
 (`!rv:byte. LENGTH(tls_handshake(word 24,[rv])) = 5`,
  GEN_TAC THEN
  REWRITE_TAC[tls_handshake; tls_vector; tls_uint; LENGTH; LENGTH_APPEND;
              LENGTH_REVERSE; LENGTH_BYTELIST_OF_NUM] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_KUS_MIN5 = prove
 (`!mx. 5 <= mx ==> MIN 5 mx = 5`,
  GEN_TAC THEN REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_KUS_SUBLIST5 = prove
 (`!rv:byte. SUB_LIST(0,5) (tls_handshake(word 24,[rv])) =
             tls_handshake(word 24,[rv])`,
  GEN_TAC THEN
  MP_TAC(ISPEC `tls_handshake(word 24,[rv:byte])` SUB_LIST_LENGTH) THEN
  REWRITE_TAC[S2N_KUS_LEN_MSG]);;

let s2n_kus_bi_call k =
  S2N_KUS_UNHIDE THEN
  s2n_kus_w_tac `W2` `word 5:int32` THEN
  s2n_kus_sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add stackpointer (word 104):int64`;
    `word_add stackpointer (word 72):int64`; `word 5:int32`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] k THEN
  S2N_KUS_HIDE;;

let s2n_kus_kuw_call k =
  S2N_KUS_UNHIDE THEN
  s2n_kus_sims [S2N_KUS_VAL5] (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_kus_ex,
    S2N_KEY_UPDATE_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add stackpointer (word 104):int64`;
    `word_add stackpointer (word 72):int64`; `word 5:int32`;
    `word 0:int32`;
    `read (memory :> bytes64(word_add (word_add stackpointer (word 104))
                                      (word 16))) s`;
    `rv:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_KUS_HIDE;;


let s2n_kus_rw_call k =
  S2N_KUS_UNHIDE THEN
  W(fun (asl,w) ->
    let s = rand w in
    let sv1 = s2n_kus_value asl
      (subst [s,`s:armstate`] `read (memory :> bytes(sa,8)) s`)
    and m1 = s2n_kus_value asl
      (subst [s,`s:armstate`] `read (memory :> bytes(ka,kl)) s`) in
    let ct_tac =
      SUBGOAL_THEN
       (subst [s,`s:armstate`]
         `read (W1 :> bottom_16 :> bottom_8) s = word 22`) ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                    READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC] in
    let min5 = MATCH_MP S2N_KUS_MIN5 (ASSUME `5 <= mx`) in
    ct_tac THEN
    s2n_kus_sims (s2n_kus_simps @
                  [S2N_KUS_VAL5; S2N_KUS_LEN_MSG; min5; S2N_KUS_SUBLIST5])
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_kus_ex,
      S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`conn:int64`; `word 22:byte`; `word_add stackpointer (word 104):int64`;
      `word_add stackpointer (word 72):int64`;
      `tls_handshake(word 24,[rv:byte])`; `odata:int64`; `osize:int32`;
      `word 0:int32`; `word 0:int32`; sv1; `cv1:num`; `mx:num`;
      `rcd:num->byte->byte list->byte list`;
      `nxt:num->byte->byte list->num`; `sa:int64`; `8`; `cfl:int32`;
      `cfg:int64`; `ovr:int32`; `mfl:int16`; `htype:int32`; `mode:int32`;
      `spv:byte`; `ip:int64`; `cp:int64`; `spp:int64`; `cpar:int64`;
      `cs:int64`; `ra:int64`; `c:int64`; `flg:int32`; `cty:int32`;
      `fiv:byte`; `riv:byte`; `tag:byte`; `ivp:int64`; `ivb:byte list`;
      `keyp:int64`; `actx:int64`; `encf:int64`; `a:num`; `k:byte list`;
      m1; `ka:int64`; `kl:num`;
      `aeadv:num->int64->(num#byte list)option`;
      `blkv:num->int64->num option`; `cipv:num->int64->C option`;
      `ko:num->K`;
      `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
      `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) THEN
  TRY s2n_rwh_view_back_tac THEN
  TRY s2n_kus_freeze_tac;;


(* ------------------------------------------------------------------------- *)
(* The call of s2n_update_application_traffic_keys through its contract,     *)
(* s2n_atomic_flag_clear and the second s2n_flush (for the new context).     *)
(* ------------------------------------------------------------------------- *)

let S2N_KUS_BIT31_ZX = prove
 (`!x:int64. bit 31 x ==> bit 31 (word_zx x:int32)`,
  REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* A failure result bit 31 (read X0 s) of a callee decides the tbnz of the   *)
(* 32-bit result only in the form that the step computes (word_zx).          *)

let s2n_kus_bit31_tac =
  W(fun (asl,w) ->
    let s = rand w in
    let t = subst [s,`s:armstate`] `bit 31 (read X0 s)` in
    match (try Some(snd(find (fun (_,th) -> concl th = t) asl))
           with Failure _ -> None) with
      Some th -> ASSUME_TAC(MATCH_MP S2N_KUS_BIT31_ZX th)
    | None -> ALL_TAC);;

let s2n_kus_is_uatk th =
  match fst(strip_comb(concl th)) with
    Const("s2n_uatk_contract_gcc13_O2",_) -> true
  | _ -> false;;

let s2n_kus_uatk_call k =
  S2N_KUS_UNHIDE THEN
  s2n_kus_w_tac `W1` `mode:int32` THEN
  s2n_kus_w_tac `W2` `word 0:int32` THEN
  W(fun (asl,w) ->
    let s = rand w in
    let uc = snd(find (fun (_,th) -> s2n_kus_is_uatk th) asl) in
    let m1 = s2n_kus_value asl
      (subst [s,`s:armstate`] `read (memory :> bytes(ka,kl)) s`)
    and sv1 = s2n_kus_value asl
      (subst [s,`s:armstate`] `read (memory :> bytes(sa,8)) s`) in
    s2n_kus_sim (REWRITE_RULE[s2n_uatk_contract_gcc13_O2] uc)
     [`cv1:num`; `ivb:byte list`; `k:byte list`; m1; sv1; `c0:byte`;
      `read X30 s`; `read SP s`] k) THEN
  s2n_kus_bit31_tac THEN
  S2N_KUS_HIDE;;

let s2n_kus_clear_call k =
  S2N_KUS_UNHIDE THEN
  s2n_kus_sim S2N_ATOMIC_FLAG_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word 4208):int64`; `pc:num`; `read X30 s`] k THEN
  S2N_KUS_HIDE;;

(* ------------------------------------------------------------------------- *)
(* The second s2n_flush, for the new record layer of the contract of         *)
(* s2n_update_application_traffic_keys: the pending bytes are the record rk  *)
(* of the handshake message, written by s2n_record_write.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KUS_VAL_WORD32 = prove
 (`!n (x:int32). n <= val x ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ASM_ARITH_TAC);;

let s2n_kus_is_wv cv1' th =
  let t = concl th in
  is_forall t &&
  (let b = snd(dest_forall t) in
   is_imp b &&
   (let c = rand b in
    let h,args = strip_comb c in
    is_const h &&
    fst(dest_const h) = "s2n_record_write_writev_contract2_gcc13_O2" &&
    length args = 49 && el 43 args = cv1'));;

let s2n_kus_replace l upd =
  mapi (fun i x -> try assoc i upd with Failure _ -> x) l;;

let s2n_kus_flush2_call k =
  S2N_KUS_UNHIDE THEN
  s2n_kus_thaw_tac THEN
  W(fun (asl,w) ->
    let s = rand w in
    let rd t = s2n_kus_value asl (subst [s,`s:armstate`] t) in
    let m1 = rd `read (memory :> bytes(ka,kl)) s`
    and cv1' = rd `read (memory :> bytes(word_add conn (word 4),1748)) s`
    and ivb' = rd `read (memory :> bytelist(ivp,12)) s`
    and wbo2 = rd `read (memory :> bytes64(word_add conn (word 2104))) s`
    and owc2 = rd `read (memory :> bytes32(word_add conn (word 1780))) s` in
    let rk = rand (rand owc2) in
    let wv = snd(find (fun (_,th) -> s2n_kus_is_wv cv1' th) asl) in
    let args = snd(strip_comb(rand(snd(dest_forall(concl wv))))) in
    let k' = el 42 args and rcd' = el 45 args and nxt' = el 46 args in
    let wva = MP (SPEC `word 21:byte` wv) (s2n_kus_ne 21) in
    let st_tm = subst [s,`s:armstate`]
                 `read (memory :> bytes(io,iol)) s` in
    let oth = snd(find (fun (_,th) -> is_eq(concl th) &&
                  lhand(concl th) =
                  mk_comb(`outp:num->byte list`,st_tm)) asl) in
    let le = snd(find (fun (_,th) -> concl th =
                  mk_binop `(<=):num->num->bool`
                    (mk_comb(`LENGTH:(byte list)->num`,rk))
                    `val(osize:int32)`) asl) in
    let vw = MATCH_MP S2N_KUS_VAL_WORD32 le in
    let st2 = `st2:num` in
    let args2 = s2n_kus_replace s2n_kus_flush_args
      [5,`word 0:byte`; 8,`word 0:int32`; 9,owc2; 10,rk; 11,wbo2;
       14,cv1'; 16,rcd'; 17,nxt'; 20,`0`; 21,st2; 40,ivb'; 45,k'; 46,m1] in
    SUBGOAL_THEN (mk_exists(st2,mk_eq(st_tm,st2))) (X_CHOOSE_TAC st2) THENL
     [EXISTS_TAC st_tm THEN REFL_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun eq ->
      if concl eq = mk_eq(st_tm,st2)
      then FIRST_X_ASSUM(fun th ->
             if th == oth then ASSUME_TAC(REWRITE_RULE[eq] th) else NO_TAC)
      else NO_TAC) THEN
    ASSUME_TAC wva THEN
    s2n_kus_sims (s2n_kus_simps @ [vw; S2N_KUS_FLUSH_ALERTS0])
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_kus_ex,
      S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) args2 k);;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: the callees' windows below the stack      *)
(* pointer and the locals of the function lie inside the window of sk + 128  *)
(* bytes of the statement (4272 <= sk, sk + 128 <= 2 EXP 64 are facts). As  *)
(* in s2n_derive_secret_proof.ml, with the offsets below the base allowed.   *)
(* ------------------------------------------------------------------------- *)

let S2N_KUS_VAL_SUB_WORD = prove
 (`!x y. y <= x /\ x < 2 EXP 64
         ==> val(word_sub (word x:int64) (word y)) = x - y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `x MOD 2 EXP 64 = x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `y MOD 2 EXP 64 = y` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KUS_CONTAINED_TAC sk_ge sk_bd =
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
        if ba <> bb then failwith "S2N_KUS_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c >= 0 && (e = 0 || e = 1) then
          let t = if e = 0 then mk_small_numeral c
                  else mk_binop `(+):num->num->num` skv (mk_small_numeral c) in
          let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                                mk_comb(`word:num->int64`,t)),
                          REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
          MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
          MP_TAC(REWRITE_RULE[LE_REFL]
            (ISPECL [t; t] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
          MP_TAC sk_ge THEN MP_TAC sk_bd THEN ARITH_TAC
        else if c < 0 && e = 1 then
          let k = mk_small_numeral (-c) in
          let wk = mk_comb(`word:num->int64`,k) in
          let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                                list_mk_icomb "word_sub"
                                  [`word sk:int64`; wk]),
                          CONV_TAC WORD_RULE) in
          let le = MATCH_MP
            (ARITH_RULE(mk_imp(`4272 <= sk`,
                               mk_binop `(<=):num->num->bool` k skv))) sk_ge
          and lt = MATCH_MP
            (ARITH_RULE `sk + 128 <= 2 EXP 64 ==> sk < 2 EXP 64`) sk_bd in
          MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
          REWRITE_TAC[MATCH_MP S2N_KUS_VAL_SUB_WORD (CONJ le lt)] THEN
          MP_TAC sk_ge THEN MP_TAC sk_bd THEN ARITH_TAC
        else failwith "S2N_KUS_CONTAINED_TAC: offsets"
    | _ -> failwith "S2N_KUS_CONTAINED_TAC");;

let S2N_KUS_LEAF_TAC sk_ge sk_bd =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_KUS_CONTAINED_TAC sk_ge sk_bd in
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

let S2N_KUS_SUBSUMED_TAC sk_ge sk_bd =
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
      | _ -> S2N_KUS_LEAF_TAC sk_ge sk_bd g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_KUS_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  W(fun (asl,w) ->
    let sk_ge = snd(find (fun (_,th) -> concl th = `4272 <= sk`) asl)
    and sk_bd = snd(find (fun (_,th) -> concl th = `sk + 128 <= 2 EXP 64`)
                         asl) in
    FIRST_ASSUM
     (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
    REWRITE_TAC[ETA_AX] THEN S2N_KUS_SUBSUMED_TAC sk_ge sk_bd);;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths: the state facts and the frame at the return (the   *)
(* frame by S2N_KUS_FRAME_TAC), the failures with the bytes that the         *)
(* callbacks sent as a prefix of the output, and the success.                *)
(* ------------------------------------------------------------------------- *)

let S2N_KUS_SUB_LIST_PREFIX = prove
 (`!(l:A list) r. SUB_LIST(0,LENGTH l) (APPEND l r) = l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; SUB_LIST_CLAUSES]);;

let S2N_KUS_SUB_LIST_LEFT = prove
 (`!(l:A list) r m. m <= LENGTH l
     ==> SUB_LIST(0,m) (APPEND l r) = SUB_LIST(0,m) l`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; SUB_LIST_CLAUSES; LE_SUC; LE; NOT_SUC] THEN
  ASM_SIMP_TAC[]);;

let s2n_kus_goal_state w =
  hd (filter (fun v -> type_of v = `:armstate`) (frees w));;

let s2n_kus_outp_fact asl s =
  let l = subst [s,`s:armstate`]
    `(outp:num->byte list) (read (memory :> bytes(io,iol)) s)` in
  snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l) asl);;

(* The result -1 and the output a prefix of the full output (the callees up  *)
(* to the failure sent all bytes of the list l1 that the fact gives)         *)
let s2n_kus_fail_prefix_tac =
  DISJ2_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    W(fun (asl,w) ->
      let s = s2n_kus_goal_state w in
      let th = s2n_kus_outp_fact asl s in
      let l1 = rand(rhs(concl th)) in
      EXISTS_TAC (mk_comb(`LENGTH:(byte list)->num`,l1)) THEN
      FIRST_ASSUM(fun th' ->
        if th' == th then SUBST1_TAC th' else NO_TAC) THEN
      REWRITE_TAC[APPEND_ASSOC; S2N_KUS_SUB_LIST_PREFIX])];;

let t_final =
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
    GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
    CONJ_TAC);;

let s2n_kus_end post_tac =
  ENSURES_FINAL_STATE_TAC THEN
  (t_final THENL
    [REPEAT CONJ_TAC THEN
     FIRST [(ASM_REWRITE_TAC[] THEN NO_TAC); post_tac];
     S2N_KUS_FRAME_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The failures of s2n_flush: the bytes that the callback sent are a prefix  *)
(* of length m of what the flush was to send (m <= its length, and the       *)
(* output is the old one with that prefix appended), which is a prefix of    *)
(* the output of the whole function.                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_kus_fail_flush1_tac =
  DISJ2_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    W(fun (asl,w) ->
      let s = s2n_kus_goal_state w in
      let th = s2n_kus_outp_fact asl s in
      let sub = rand(rhs(concl th)) in
      let m = rand(rand(rator sub)) in
      let l1 = rand sub in
      let le = snd(find (fun (_,th') ->
                 is_binary "<=" (concl th') && lhand(concl th') = m) asl) in
      let rk = rand(rand(rand(rand(rhs(snd(dest_exists w)))))) in
      let inst = MP (ISPECL [l1; rk; m] S2N_KUS_SUB_LIST_LEFT)
                    (REWRITE_RULE[GSYM LENGTH_APPEND] le) in
      EXISTS_TAC m THEN
      FIRST_ASSUM(fun th' ->
        if th' == th then SUBST1_TAC th' else NO_TAC) THEN
      REWRITE_TAC[APPEND_ASSOC; inst])];;

let s2n_kus_fail_flush2_tac =
  DISJ2_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    W(fun (asl,w) ->
      let s = s2n_kus_goal_state w in
      let th = s2n_kus_outp_fact asl s in
      let st2eq = snd(find (fun (_,th') ->
                    is_eq(concl th') &&
                    lhand(concl th') = `(outp:num->byte list) st2`) asl) in
      let sub = rand(rhs(concl th)) in
      let m2 = rand(rand(rator sub)) in
      let l1 = rand(rhs(concl st2eq)) in
      EXISTS_TAC (mk_binop `(+):num->num->num`
                   (mk_comb(`LENGTH:(byte list)->num`,l1)) m2) THEN
      FIRST_ASSUM(fun th' ->
        if th' == th then SUBST1_TAC th' else NO_TAC) THEN
      REWRITE_TAC[st2eq; s2n_records_gcc13_O2; APPEND_NIL; APPEND_ASSOC;
                  S2N_KUS_SUB_LIST_APPEND_RIGHT])];;

(* ------------------------------------------------------------------------- *)
(* The success: the facts of the second s2n_flush, with the bytes of the     *)
(* first one and of the record of the message before them, and the new       *)
(* context of the record layer (its variables from the contract of           *)
(* s2n_update_application_traffic_keys, the state of AWS-LC from the flush). *)
(* ------------------------------------------------------------------------- *)

let s2n_kus_ok_gen_tac =
  ASM_REWRITE_TAC[s2n_records_gcc13_O2; s2n_record_state_gcc13_O2; APPEND_NIL;
                  APPEND_ASSOC; LENGTH_APPEND; LENGTH; ADD_CLAUSES;
                  ADD_ASSOC];;

let s2n_kus_ok_ex_tac =
  W(fun (asl,w) ->
    let s = s2n_kus_goal_state w in
    let rd t = s2n_kus_value asl (subst [s,`s:armstate`] t) in
    let m1 = rd `read (memory :> bytes(ka,kl)) s`
    and cv1' = rd `read (memory :> bytes(word_add conn (word 4),1748)) s`
    and ivb' = rd `read (memory :> bytelist(ivp,12)) s` in
    let wv = snd(find (fun (_,th) -> s2n_kus_is_wv cv1' th) asl) in
    let args = snd(strip_comb(rand(snd(dest_forall(concl wv))))) in
    MAP_EVERY EXISTS_TAC
     [cv1'; ivb'; el 42 args; m1; el 45 args; el 46 args] THEN
    REPEAT CONJ_TAC THEN
    FIRST [(ASM_REWRITE_TAC[] THEN NO_TAC); FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let s2n_kus_ok_post_tac =
  DISJ1_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [(s2n_kus_ok_gen_tac THEN NO_TAC); (s2n_kus_ok_ex_tac THEN NO_TAC)];;

(* ------------------------------------------------------------------------- *)
(* The paths. The two cases of the flag after s2n_check_record_limit (c1 is  *)
(* that it is 0): nothing else is done, or the key update is sent. In the    *)
(* second the same s2n_flush is called twice, told apart by the return       *)
(* address, and each failing call gives a path of its own.                   *)
(* ------------------------------------------------------------------------- *)

let s2n_kus_flush_dispatch k =
  W(fun (asl,w) ->
    let s = rand w in
    let ra = s2n_kus_value asl (subst [s,`s:armstate`] `read X30 s`) in
    if ra = `word(pc + 455016):int64` then s2n_kus_flush_call k
    else s2n_kus_flush2_call k);;

let s2n_kus_run_a = s2n_kus_go (S2N_RUN_TAC (s2n_kus_ex,
  [layout "s2n_connection_get_sequence_number", s2n_kus_gs_call;
   layout "s2n_check_record_limit", s2n_kus_chk_call;
   layout "s2n_atomic_flag_test", s2n_kus_ft_call]));;

let s2n_kus_run_b = s2n_kus_go (S2N_RUN_TAC (s2n_kus_ex,
  [layout "s2n_connection_get_sequence_number", s2n_kus_gs_call;
   layout "s2n_check_record_limit", s2n_kus_chk_call;
   layout "s2n_atomic_flag_test", s2n_kus_ft_call;
   layout "s2n_flush", s2n_kus_flush_dispatch;
   layout "s2n_blob_init", s2n_kus_bi_call;
   layout "s2n_key_update_write", s2n_kus_kuw_call;
   layout "s2n_record_write", s2n_kus_rw_call;
   layout "s2n_update_application_traffic_keys", s2n_kus_uatk_call;
   layout "s2n_atomic_flag_clear", s2n_kus_clear_call]));;

let s2n_kus_post_tac =
  FIRST [(s2n_kus_ok_post_tac THEN NO_TAC);
         (s2n_kus_fail_prefix_tac THEN NO_TAC);
         (s2n_kus_fail_flush1_tac THEN NO_TAC);
         (s2n_kus_fail_flush2_tac THEN NO_TAC)];;

let S2N_KUS_CASE_A_TAC =
  REWRITE_TAC[EQT_INTRO (ASSUME s2n_kus_c1)] THEN
  S2N_KUS_START_TAC THEN
  s2n_kus_run_a 8 THEN
  FIRST_ASSUM(fun th ->
    if concl th = s2n_kus_c1 then ASSUME_TAC(MATCH_MP S2N_KUS_C1 th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = s2n_kus_c1 then ASSUME_TAC(MATCH_MP S2N_KUS_C1K th)
    else NO_TAC) THEN
  s2n_kus_end NO_TAC;;

let S2N_KUS_CASE_B_TAC =
  REWRITE_TAC[EQF_INTRO (ASSUME (mk_neg s2n_kus_c1))] THEN
  S2N_KUS_START_TAC THEN
  s2n_kus_run_b 16 THEN
  s2n_kus_end s2n_kus_post_tac;;

let S2N_KEY_UPDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEY_UPDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KUS_INTRO_TAC THEN S2N_KUS_PREP_TAC THEN
  ASM_CASES_TAC s2n_kus_c1 THENL
   [S2N_KUS_CASE_A_TAC; S2N_KUS_CASE_B_TAC]);;
