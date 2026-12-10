(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 3 of 10 of the tactics and the lemmas for the proofs of the paths of *)
(* the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_02.ml";;

(* ------------------------------------------------------------------------- *)
(* Facts about the entries of the table of TLS 1.3 (21 entries)              *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T13_SM_FACTS = prove
 (`!i. i < 21
       ==> (tls13_sm_message_type_gcc13_O2 i = 13
            ==> tls13_sm_writer_gcc13_O2 i = 83) /\
           (tls13_sm_record_type_gcc13_O2 i = 22
            ==> tls13_sm_writer_gcc13_O2 i = 67 \/
                tls13_sm_writer_gcc13_O2 i = 83)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC TLS13_TABLES_CONV_GCC13_O2);;

(* the other fields of the entry of the state machine of TLS 1.3 at the      *)
(* addresses that the code forms (entry + 1, +2, +8) *)

let S2N_MP_T13_FLD = prove
 (`!pc st (s:armstate).
     read (memory :> bytes(word(pc + 1140240),504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\ st < 21
     ==> read (memory :> bytes8
           (word_add (word_add (word(pc + 1140240))
              (word_shl (word_add (word_zx (word st:int32):int64)
                                  (word_shl (word_zx (word st:int32):int64) 1))
                                    3))
            (word 1))) s = word(tls13_sm_message_type_gcc13_O2 st) /\
         read (memory :> bytes8
           (word_add (word_add (word(pc + 1140240))
              (word_shl (word_add (word_zx (word st:int32):int64)
                                  (word_shl (word_zx (word st:int32):int64) 1))
                                    3))
            (word 2))) s = word(tls13_sm_writer_gcc13_O2 st) /\
         read (memory :> bytes64
           (word_add (word_add (word(pc + 1140240))
              (word_shl (word_add (word_zx (word st:int32):int64)
                                  (word_shl (word_zx (word st:int32):int64) 1))
                                    3))
            (word 8))) s = tls13_sm_handler_gcc13_O2 pc st 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `st < 2 EXP 32` (fun th -> REWRITE_TAC[MATCH_MP S2N_MP_SMADDR
    th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `s:armstate`;
                 `word(pc + 1140240):int64`; `pc:num`; `st:num`]
         TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN REWRITE_TAC[ADD_ASSOC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN ASM_REWRITE_TAC[]);;

(* the facts about the entry of the table of TLS 1.3 at the position of the  *)
(* connection: its record type, message type, writer and handler (state s)   *)

let S2N_MP_T13_FLD_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`pc:num`;
                  `EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
                      (val(ht32:int32)))`; s] S2N_MP_T13_FLD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_MP_ROW_BOUND THEN
        FIRST_ASSUM(fun th ->
          if concl th = `val (mn32:int32) < 30` then MP_TAC th else NO_TAC)
            THEN
        ARITH_TAC];
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))]);;

(* ------------------------------------------------------------------------- *)
(* The facts at the entry of the path of a complete message (offset 428):    *)
(* the numbers (4 + the length of the body bytes are in handshake.io), the   *)
(* content of handshake.io (hb ++ d) and the completeness of the message.    *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_M6_FACTS_TAC =
  W(fun (asl,w) ->
    SUBGOAL_THEN `4 <= val(iowc:int32)` ASSUME_TAC THENL
     [S2N_MP_ARITH_WITH [`~(val(iowc:int32) < val(iorc:int32) + 4)`;
                         `val(iorc:int32) = 0`]; ALL_TAC] THEN
    SUBGOAL_THEN `val(iowc:int32) + val(word_sub (iwc:int32) (irc:int32)) < 2
      EXP 32`
      ASSUME_TAC THENL
     [MP_TAC(ISPEC `iosz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_MP_ARITH_WITH
        [`val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`;
         `val(iowc:int32) + val(iwc:int32) <= val(iosz:int32)`;
         `val(irc:int32) = 0`];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(iowc:int32) + (val(iwc:int32) - val(irc:int32)) =
                  4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`iowc:int32`; `word_sub (iwc:int32) (irc:int32)`;
                     `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`]
                    S2N_MP_COMPLETE_NUM) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if concl th = `val(word_sub (iwc:int32) (irc:int32)) = val iwc - val
          irc`
        then REWRITE_TAC[th] else NO_TAC);
      ALL_TAC]);;
let S2N_MP_M6_FACTS2_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    SUBGOAL_THEN `LENGTH(d:byte list) = val(iwc:int32) - 0` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`
        then REWRITE_TAC[th] else NO_TAC) THEN
      FIRST_ASSUM(fun th ->
        if concl th = `val(irc:int32) = 0` then REWRITE_TAC[th] else NO_TAC);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`iodata:int64`; `iowc:int32`; `hb:byte list`;
                   `d:byte list`; s; `num_of_bytelist (d:byte list)`]
                  S2N_MP_HIO_CONTENT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REFL_TAC;
        FIRST_ASSUM(fun th ->
          if concl th = `LENGTH (d:byte list) = val(iwc:int32) - 0`
          then REWRITE_TAC[th] else NO_TAC) THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_TAC]) THEN
  SUBGOAL_THEN `LENGTH(APPEND (hb:byte list) d) =
                4 + tls_num [EL 1 hb; EL 2 hb; EL 3 hb]` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN
    S2N_MP_ARITH_WITH
      [`LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`;
       `val(iorc:int32) = 0`;
       `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`;
       `val(iowc:int32) + val(iwc:int32) - val(irc:int32) =
        4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_hs_complete (APPEND (hb:byte list) d)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`hb:byte list`; `d:byte list`] S2N_MP_EL_APPEND4) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[tls_hs_complete] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d) =
                     4 + tls_num [EL 1 hb; EL 2 hb; EL 3 hb]`
      then REWRITE_TAC[th] else NO_TAC) THEN
    ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The call of the handler of the message *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_hd c = try fst(dest_const(fst(strip_comb c))) with Failure _ -> "";;

let s2n_mp_asm asl tm =
  try snd(find (fun (_,th) -> concl th = tm) asl)
  with Failure _ -> failwith ("s2n_mp_asm: missing " ^ string_of_term tm);;

let s2n_mp_asm_p asl p =
  try snd(find (fun (_,th) -> p (concl th)) asl)
  with Failure _ -> failwith "s2n_mp_asm_p: no such assumption";;

let s2n_mp_prims = `s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`;;

(* The bytes that start the message of the pass (they have its header): hb   *)
(* when the header is complete in handshake.io at the entry of the pass, and *)
(* hb ++ d1 when the header is completed by the copy of the bytes d1 of `in` *)
(* (T2b). The facts of the type byte and of the length of the message are    *)
(* about these bytes. *)

let s2n_mp_hh = ref `hb:byte list`;;

let s2n_mp_hd_hh () = mk_comb(`HD:byte list->byte`,!s2n_mp_hh);;

let s2n_mp_tn_hh () =
  vsubst [!s2n_mp_hh,`hb:byte list`]
    `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`;;

let s2n_mp_len4_hh () =
  mk_binop `(<=):num->num->bool` `4`
           (mk_comb(`LENGTH:byte list->num`,!s2n_mp_hh));;

(* ------------------------------------------------------------------------- *)
(* The checks of a complete message (TLS 1.3 tables): the case split of the *)
(* branches on the fields of the entry of the position. *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_e =
  `EL (val (mn32:int32)) (tls13_handshake_row_gcc13_O2 (val (ht32:int32)))`;;

let s2n_mp_fld_rt = `tls13_sm_record_type_gcc13_O2`
and s2n_mp_fld_mt = `tls13_sm_message_type_gcc13_O2`
and s2n_mp_fld_wr = `tls13_sm_writer_gcc13_O2`;;

let s2n_mp_lt256 k =
  EQT_ELIM(NUM_REDUCE_CONV
    (mk_comb(mk_comb(`(<):num->num->bool`,mk_small_numeral k),`256`)));;

(* resolve the branch on the comparison of a field of the entry with k *)

let s2n_mp_field_pc_tac fld k =
  let tm = mk_comb(fld,s2n_mp_e) in
  let bnds = SPEC s2n_mp_e TLS13_SM_BOUNDS_GCC13_O2 in
  let b = if fld = s2n_mp_fld_rt then CONJUNCT1 bnds
          else if fld = s2n_mp_fld_mt then CONJUNCT1(CONJUNCT2 bnds)
          else CONJUNCT2(CONJUNCT2 bnds) in
  S2N_PC_TAC[MP (SPECL [tm; mk_small_numeral k] S2N_MP_CMP_BYTE)
                (CONJ b (s2n_mp_lt256 k))];;

(* the wire type of the message (the byte at sp + 87, HD hb) against a       *)
(* constant *)

let S2N_MP_CMP_BYTEW = prove
 (`!b:byte k. k < 256
              ==> (val(word_sub (word_zx (word_zx (word_zx b:int32):int64)
                                         :int32) (word k:int32)) = 0 <=>
                   b = word k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`val(b:byte)`; `k:num`] S2N_MP_CMP_BYTE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[WORD_VAL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `val(word k:byte) = k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[]);;

let s2n_mp_wire_pc_tac k =
  S2N_PC_TAC[MP (SPECL [s2n_mp_hd_hh (); mk_small_numeral k] S2N_MP_CMP_BYTEW)
                (s2n_mp_lt256 k)];;

let S2N_MP_M6_LEAF =
  S2N_MP_RUN0 THEN S2N_MP_FINAL2_TAC THEN S2N_MP_FAIL_FINAL_TAC s2n_mp_hr_w;;

(* two bytes (the type of the entry against the type of the message)        *)

let S2N_MP_CMP_BYTE2 = prove
 (`!a b:byte. val(word_sub (word_zx (word_zx (word_zx a:int32):int64):int32)
                           (word_zx (word_zx (word_zx b:int32):int64):int32))
              = 0 <=> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  BITBLAST_TAC);;

(* the entry is below the number of entries, and the writer of an entry with *)
(* the message type 13 is the server *)

let S2N_MP_E21_TAC =
  SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,s2n_mp_e),`21`))
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_ROW_BOUND THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val (mn32:int32) < 30` then MP_TAC th else NO_TAC) THEN
    ARITH_TAC;
    ALL_TAC];;

let S2N_MP_WR83_TAC =
  FIRST_ASSUM(fun e21 ->
    if concl e21 = mk_comb(mk_comb(`(<):num->num->bool`,s2n_mp_e),`21`)
    then MP_TAC(MP (SPEC s2n_mp_e S2N_MP_T13_SM_FACTS) e21) else NO_TAC) THEN
  DISCH_THEN(fun f -> FIRST_ASSUM(fun m13 ->
    if concl m13 = mk_eq(mk_comb(s2n_mp_fld_mt,s2n_mp_e),`13`)
    then ASSUME_TAC(MP (CONJUNCT1 f) m13) else NO_TAC));;

(* the checks of the message: the entry of the table of TLS 1.3 against the  *)
(* message (offsets 428 to 580); the failures are the leaves, the success is *)
(* left to the tactic of the call of the handler *)

let s2n_mp_mt_byte =
  mk_comb(`word:num->byte`,mk_comb(s2n_mp_fld_mt,s2n_mp_e));;

let s2n_mp_mt_eq_wire () = mk_eq(s2n_mp_mt_byte,s2n_mp_hd_hh ());;

let s2n_mp_mt_wire_pc_tac () =
  S2N_PC_TAC[ISPECL [s2n_mp_mt_byte; s2n_mp_hd_hh ()] S2N_MP_CMP_BYTE2];;

let S2N_MP_M6A_GEN (leaf:tactic) (success:tactic) =
  S2N_MP_E21_TAC THEN
  ASM_CASES_TAC (mk_eq(mk_comb(s2n_mp_fld_mt,s2n_mp_e),`13`)) THENL
   [S2N_MP_WR83_TAC THEN
    s2n_mp_field_pc_tac s2n_mp_fld_mt 13 THEN S2N_MP_RUN0 THEN
    ASM_CASES_TAC (mk_eq(s2n_mp_hd_hh (),`word 13:byte`)) THENL
     [s2n_mp_wire_pc_tac 13 THEN S2N_MP_RUN0 THEN
      ASM_CASES_TAC (mk_eq(mk_comb(s2n_mp_fld_rt,s2n_mp_e),`22`)) THENL
       [s2n_mp_field_pc_tac s2n_mp_fld_rt 22 THEN leaf;
        s2n_mp_field_pc_tac s2n_mp_fld_rt 22 THEN leaf];
      s2n_mp_wire_pc_tac 13 THEN leaf];
    s2n_mp_field_pc_tac s2n_mp_fld_mt 13 THEN S2N_MP_RUN0 THEN
    ASM_CASES_TAC (mk_eq(mk_comb(s2n_mp_fld_rt,s2n_mp_e),`22`)) THENL
     [s2n_mp_field_pc_tac s2n_mp_fld_rt 22 THEN S2N_MP_RUN0 THEN
      ASM_CASES_TAC (s2n_mp_mt_eq_wire ()) THENL
       [s2n_mp_mt_wire_pc_tac () THEN
        S2N_MP_RUN0 THEN
        ASM_CASES_TAC (mk_eq(mk_comb(s2n_mp_fld_wr,s2n_mp_e),`83`)) THENL
         [s2n_mp_field_pc_tac s2n_mp_fld_wr 83 THEN leaf;
          s2n_mp_field_pc_tac s2n_mp_fld_wr 83 THEN success];
        s2n_mp_mt_wire_pc_tac () THEN leaf];
      s2n_mp_field_pc_tac s2n_mp_fld_rt 22 THEN leaf]];;

let S2N_MP_M6A_TAC = S2N_MP_M6A_GEN S2N_MP_M6_LEAF;;

(* ------------------------------------------------------------------------- *)
(* The environment of a callee that is called with the stack pointer of the *)
(* function less its frame of 96 bytes: the window of the callee is a
   smaller *)
(* window with the same start. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_VAL_SUB64 = prove
 (`!(a:int64) k. k <= val a ==> val(word_sub a (word k)) = val a - k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64]
    THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_REWRITE_TAC[GSYM NOT_LT]);;

let S2N_MP_ALL_SHRINK = prove
 (`!(a:int64) m n (l:(int64#num)list).
     m <= n /\ ALL (nonoverlapping (a,n)) l ==> ALL (nonoverlapping (a,m)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `contained (a:int64,m) (a,n)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC `ALL (nonoverlapping (a:int64,n)) l` THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_HSL_NONOV_SYM]);;

let S2N_MP_ENV_SUB = prove
 (`!pc imp sk w cbw (stackpointer:int64) tlsb ea el ev ka kl conn blocked io
    iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
    (heap_repr:H->armstate->bool) live alloc free mdr (mo:num->K) mds H HL
    aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads SEAL OPEN kv
    (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz (sko:num->N) SIGN dps
    xv (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q) tl tt.
     96 <= w /\ cbw <= w - 96 /\ 96 <= val stackpointer /\
     s2n_srv_env_hyp pc imp sk w cbw stackpointer tlsb ea el ev ka kl conn
      blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
      regions align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv
      ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
      dps xv xo dhv dho rko ro tl tt
     ==> s2n_srv_env_hyp pc imp sk (w - 96) cbw
      (word_sub stackpointer (word 96))
      tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
      rctx sctx inpf outpf intr regions align heap_repr live alloc free mdr mo
      mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
      pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_srv_env_stack;
              s2n_srv_apart_stack] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* aligned *)
    ALIGNED_WORD_TAC;
    (* the window fits *)
    MP_TAC(SPECL [`stackpointer:int64`; `96`] S2N_MP_VAL_SUB64) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ASM_ARITH_TAC;
    (* apart *)
    SUBGOAL_THEN `word_sub (word_sub stackpointer (word 96))
                    (word (sk + w - 96)) =
                  word_sub stackpointer (word (sk + w)):int64` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_SUB; WORD_ADD] THEN
      SUBGOAL_THEN `96 <= sk + w` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[ARITH_RULE `96 <= n ==> (n - 96) + 96 = n`] THEN
      CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC S2N_MP_ALL_SHRINK THEN EXISTS_TAC `sk + w` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* the message of a complete message in handshake.io: u = tls_handshake of   *)
(* its type byte and its body *)

let S2N_MP_HS_OF_COMPLETE = prove
 (`!u:byte list. tls_hs_complete u ==> tls_handshake (HD u,TL(TL(TL(TL u)))) =
   u`,
  GEN_TAC THEN REWRITE_TAC[tls_hs_complete] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:byte` (X_CHOOSE_THEN `b:byte`
    (X_CHOOSE_THEN `c:byte` (X_CHOOSE_THEN `e:byte`
      (X_CHOOSE_THEN `r:byte list` SUBST_ALL_TAC)))) o
    MATCH_MP S2N_MP_LIST4) THEN
  REWRITE_TAC[HD; TL; tls_handshake; tls_vector; APPEND; CONS_11] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[LENGTH; S2N_MP_EL123] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(r:byte list) = tls_num [b;c;e]` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_MP_TLS_UINT3; APPEND]);;

(* ~tls_exit_msg of the message of the handler from ~tls_srv_exit *)

let S2N_MP_NOEXIT = prove
 (`!P cfg g (hb:byte list) (d:byte list).
     ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g) /\ tls_srv_reads P cfg g /\
     tls_g_S g = tls_g_wire P g /\ tls_g_fl g = [] /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F) /\
     ~(APPEND hb d = [])
     ==> ~tls_exit_msg P cfg (tls_ev_msgs (tls_g_tr g)) (APPEND hb d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC o
    check (fun th -> is_exists(concl th))) THEN
  SUBGOAL_THEN `tls_srv_waits (st:tls_server_state)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "tls_srv_reads"
      with Failure _ -> false)) THEN
    REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `st1:tls_server_state` STRIP_ASSUME_TAC) (K ALL_TAC)))
        THEN
    SUBGOAL_THEN `st:tls_server_state = st1` SUBST1_TAC THENL
     [MATCH_MP_TAC TLS_SRV_TRACE_DET THEN
      MAP_EVERY EXISTS_TAC [`P:tls_prims`; `cfg:tls_cfg`;
                            `tls_g_ss g`; `tls_g_tr g`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g)
        (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
        (APPEND hb d) st F` THEN
      REWRITE_TAC[tls_view_mid] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_g_S g = tls_srv_wire P (tls_g_tr g) (tls_g_ss g)
                  (tls_g_ro g)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `tls_g_S g = tls_g_wire P g` then
        GEN_REWRITE_TAC LAND_CONV [th] else NO_TAC) THEN
    REWRITE_TAC[tls_g_wire] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `tls_g_fl g = ([]:tls_ev list)` then
        REWRITE_TAC[th; APPEND_NIL] else NO_TAC);
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `tls_g_ri g`; `tls_g_ro g`; `tls_g_R g`; `tls_g_rest g`;
                `tls_g_S g`; `APPEND hb d:byte list`; `st:tls_server_state`]
               TLS_NO_EXIT_MSG_OF_MID) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The facts of the entry state that the lemmas about the end of a path
   need, *)
(* kept through the simulation: the equations of the ghost values with the *)
(* fields of the stuffers at the entry state, as an atom (the simulation *)
(* rewrites the reads of the entry state inside a conjunction; a defined *)
(* predicate of the state is kept), and the environment as the atom of the *)
(* statement (it is unfolded for the simulation). *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_ghp = new_definition
 `s2n_mp_ghp (conn:int64) (idata:int64) (isize:int32) (irc:int32)
    (iwc:int32) (ihwm:int32) (ifl:byte) (iodata:int64) (iosz:int32)
    (iorc:int32) (iowc:int32) (iohwm:int32) (iofl:byte) (sm32:int32)
    (ht32:int32) (mn32:int32) (ioall:int32) (iogrow:byte) (hdata:int64)
    (hhwm:int32) (hsz:int32) (hfl:byte) (brc:int32) (bwc:int32) (bfl:byte)
    (bdata:int64) (bsz:int32) (s:armstate) <=>
    read (memory :> bytes64 (word_add conn (word 1712))) s = idata /\
    read (memory :> bytes32 (word_add conn (word 1720))) s = isize /\
    read (memory :> bytes32 (word_add conn (word 1736))) s = irc /\
    read (memory :> bytes32 (word_add conn (word 1740))) s = iwc /\
    read (memory :> bytes32 (word_add conn (word 1744))) s = ihwm /\
    read (memory :> bytes8 (word_add conn (word 1748))) s = ifl /\
    read (memory :> bytes64 (word_add conn (word 1872))) s = iodata /\
    read (memory :> bytes32 (word_add conn (word 1880))) s = iosz /\
    read (memory :> bytes32 (word_add conn (word 1896))) s = iorc /\
    read (memory :> bytes32 (word_add conn (word 1900))) s = iowc /\
    read (memory :> bytes32 (word_add conn (word 1904))) s = iohwm /\
    read (memory :> bytes8 (word_add conn (word 1908))) s = iofl /\
    read (memory :> bytes32 (word_add conn (word 2060))) s = sm32 /\
    read (memory :> bytes32 (word_add conn (word 2028))) s = ht32 /\
    read (memory :> bytes32 (word_add conn (word 2032))) s = mn32 /\
    read (memory :> bytes32 (word_add conn (word 1884))) s = ioall /\
    read (memory :> bytes8 (word_add conn (word 1888))) s = iogrow /\
    read (memory :> bytes64 (word_add conn (word 1632))) s = hdata /\
    read (memory :> bytes32 (word_add conn (word 1664))) s = hhwm /\
    read (memory :> bytes32 (word_add conn (word 1640))) s = hsz /\
    read (memory :> bytes8 (word_add conn (word 1668))) s = hfl /\
    read (memory :> bytes32 (word_add conn (word 1696))) s = brc /\
    read (memory :> bytes32 (word_add conn (word 1700))) s = bwc /\
    read (memory :> bytes8 (word_add conn (word 1708))) s = bfl /\
    read (memory :> bytes64 (word_add conn (word 1672))) s = bdata /\
    read (memory :> bytes32 (word_add conn (word 1680))) s = bsz`;;

let s2n_mp_env_atom_tm =
  let (_,body) = strip_forall S2N_MP_LOOP_X_STMT in
  let (ant,_) = dest_imp body in
  List.find (fun c -> has_const_named "s2n_srv_env_hyp" c) (conjuncts ant);;

(* the atom of the environment again, from the unfolded facts (the sum of    *)
(* the sizes of the image and of the data has been normalised) *)

let S2N_MP_ENV_ATOM_TAC =
  SUBGOAL_THEN s2n_mp_env_atom_tm ASSUME_TAC THENL
   [REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_srv_env_stack;
                s2n_srv_apart_stack; s2n_srv_apart_fixed;
                ALLPAIRS; ALL_APPEND; ALL] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

let s2n_mp_ghp_args =
 [`conn:int64`; `idata:int64`; `isize:int32`; `irc:int32`; `iwc:int32`;
  `ihwm:int32`; `ifl:byte`; `iodata:int64`; `iosz:int32`; `iorc:int32`;
  `iowc:int32`; `iohwm:int32`; `iofl:byte`; `sm32:int32`; `ht32:int32`;
  `mn32:int32`; `ioall:int32`; `iogrow:byte`; `hdata:int64`; `hhwm:int32`;
  `hsz:int32`; `hfl:byte`; `brc:int32`; `bwc:int32`; `bfl:byte`;
  `bdata:int64`; `bsz:int32`];;

let S2N_MP_KEEP_GH_TAC =
  W(fun (asl,w) ->
    let inst = REWRITE_CONV[s2n_mp_ghp]
      (list_mk_comb(mk_const("s2n_mp_ghp",[]),s2n_mp_ghp_args @
        [`s0:armstate`])) in
    let eqs = conjuncts(rhs(concl inst)) in
    let cth = end_itlist CONJ
      (map (fun e -> snd(find (fun (_,th) -> concl th = e) asl)) eqs) in
    ASSUME_TAC (EQ_MP (SYM inst) cth));;

(* the fact that the handshake is not complete (from tls_srv_reads) *)

let S2N_MP_NFIN_TAC =
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "tls_srv_reads"
        with Failure _ -> false)
    then ASSUME_TAC (MATCH_MP TLS_SRV_READS_NFIN th) else NO_TAC);;

let S2N_MP_FACTS3_TAC =
  S2N_MP_FACTS_TAC THEN S2N_MP_HIO_ALLOC_TAC THEN S2N_MP_INBUF_TAC THEN
  S2N_MP_HHWM_TAC THEN S2N_MP_KEEP_GH_TAC THEN S2N_MP_ENV_ATOM_TAC THEN
  S2N_MP_NFIN_TAC;;

(* ------------------------------------------------------------------------- *)
(* The handler of the message: arithmetic of the state at the call *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_CALL_ARITH = prove
 (`!(iowc:int32) (iwc:int32) (irc:int32) (iohwm:int32) (iorc:int32)
    (hb:byte list) (d:byte list).
     LENGTH hb = val iowc - val iorc /\ val iorc = 0 /\
     LENGTH d = val iwc - val irc /\ val irc = 0 /\
     val iohwm = val iowc /\
     val iowc + val (word_sub iwc irc) < 2 EXP 32
     ==> word_add iowc (word_sub iwc irc) = word(LENGTH (APPEND hb d)) /\
         (if val (word(LENGTH (APPEND hb d)):int32) <= val iowc
          then iohwm else word(LENGTH (APPEND hb d))) =
         word(LENGTH (APPEND hb d)) /\
         word_add irc (word_sub iwc irc) = iwc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `irc:int32 = word 0` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `iorc:int32 = word 0` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; VAL_WORD_0; SUB_0]) THEN
  REWRITE_TAC[WORD_SUB_0; WORD_ADD_0; LENGTH_APPEND] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val (iowc:int32) + val (iwc:int32) < 2 EXP 32` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val (word(val (iowc:int32) + val (iwc:int32)):int32) =
                val iowc + val iwc` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (iowc:int32) iwc = word(val iowc + val iwc)`
   ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `val (iwc:int32) = 0` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `iohwm:int32 = iowc` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; WORD_VAL];
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The state at the end of a path that leaves the unprocessed bytes u in *)
(* handshake.io and wipes the record: the fields of the stuffers that the *)
(* callees write (s: the state at the head of the pass, s': the state at the *)
(* end). *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_after = new_definition
 `s2n_mp_after (conn:int64) (u:byte list) (s:armstate) (s':armstate) <=>
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__read_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor))) s' =
    word(LENGTH u) /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__high_water_mark))) s' =
    word(LENGTH u) /\
    read (memory :> bytelist
      (read (memory :> bytes64 (word_add conn
         (word s2n_connection__handshake__io__blob__data))) s,
       LENGTH u)) s' = u /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__read_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__write_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__high_water_mark))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__header_in__alloced))) s' =
    word_and (read (memory :> bytes8 (word_add conn
      (word s2n_connection__header_in__alloced))) s) (word 0xfb) /\
    read (memory :> bytes64 (word_add conn (word s2n_connection__in))) s' =
    word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__blob__size))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__blob__allocated))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__in__blob__growable))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__read_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__write_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__high_water_mark))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__in__alloced))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__buffer_in__alloced))) s' =
    word_and (read (memory :> bytes8 (word_add conn
      (word s2n_connection__buffer_in__alloced))) s) (word 0xfb) /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__buffer_in__read_cursor))) s' =
    (if read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s =
        read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s
     then word 0
     else read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s) /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__buffer_in__write_cursor))) s' =
    (if read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s =
        read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s
     then word 0
     else read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s) /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in_status))) s' = word 0`;;

(* ------------------------------------------------------------------------- *)
(* The head invariant at the end of a pass that leaves the unprocessed bytes *)
(* of the record (an incomplete tail, or nothing) in handshake.io and wipes *)
(* the record: from the invariant inside the function at the head of the     *)
(* pass (s), what the callees wrote (s2n_mp_after), and that the memory *)
(* agrees outside the regions that they write (the stack window, the TLS *)
(* block and the stuffer area). *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_wcall = new_definition
 `s2n_mp_wcall (conn:int64) (stackpointer:int64) (sk:num) (w:num)
               (tlsb:int64) (s:armstate) : (int64#num)list =
    [word_sub stackpointer (word(sk + w)),sk + w;
     tlsb,libs2n_tls_size;
     word_add conn (word s2n_connection__in__read_cursor),4;
     word_add conn (word s2n_connection__handshake__io__read_cursor),12;
     read (memory :> bytes64
       (word_add conn (word s2n_connection__handshake__io__blob__data))) s,
       val(read (memory :> bytes32
         (word_add conn (word s2n_connection__handshake__io__blob__size)))
         s)]`;;

let s2n_mp_call = new_definition
 `s2n_mp_call (conn:int64) (u:byte list) (s:armstate) (s':armstate) <=>
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__read_cursor))) s' = word 4 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor))) s' =
    word(LENGTH u) /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__high_water_mark))) s' =
    word(LENGTH u) /\
    read (memory :> bytelist
      (read (memory :> bytes64 (word_add conn
         (word s2n_connection__handshake__io__blob__data))) s,
       LENGTH u)) s' = u /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__read_cursor))) s' =
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__write_cursor))) s`;;

(* ------------------------------------------------------------------------- *)

let S2N_MP_OK_HEAD_STMT =
 `!pc imp hs12 sm12 sk w cbw stackpointer tlsb ea el ev ka kl conn blocked io
   iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
   (heap_repr:H->armstate->bool) live alloc free (h:H) mdr (mo:num->K) mds H
   HL aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads SEAL OPEN kv
   (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz (sko:num->N) SIGN dps
   xv (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q) tl tt P cfg g
   (hb:byte list) (d:byte list) s s'.
    s2n_srv_env_hyp pc imp sk w cbw stackpointer tlsb ea el ev ka kl conn
      blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
      regions align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv
      ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
      dps xv xo dhv dho rko ro tl tt /\
    heap_repr h s /\ s2n_srv_pos_ok conn s /\
    tls_g_S g = tls_g_wire P g /\
    (~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) \/ APPEND hb d = []) /\
    s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
      cfg conn recvf sendf rctx sctx io iol inpf outpf live h g hb d s /\
    tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
    tls_hs_incomplete (APPEND hb d) /\ s2n_mp_room hb d /\
    val conn + s2n_connection_size <= 2 EXP 64 /\
    ALL (nonoverlapping (conn,s2n_connection_size))
        [word_sub stackpointer (word(sk + w)),sk + w;
         tlsb,libs2n_tls_size;
         read (memory :> bytes64
           (word_add conn (word s2n_connection__in__blob__data))) s,
         val(read (memory :> bytes32
           (word_add conn (word s2n_connection__in__high_water_mark))) s);
         read (memory :> bytes64
           (word_add conn (word s2n_connection__handshake__io__blob__data))) s,
         val(read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__io__blob__size)))
           s)] /\
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                SP] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       (APPEND (s2n_mp_wbuf conn s)
               [word_sub stackpointer (word(sk + w)),sk + w;
                tlsb,libs2n_tls_size]))) s s'
    /\ s2n_mp_after conn (APPEND hb d) s s'
    ==> s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
          cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s'`;;

(* ------------------------------------------------------------------------- *)
(* The state at the call of a receive handler: the message u is in           *)
(* handshake.io (its header parsed: the read cursor is 4), `in` is consumed  *)
(* (its read cursor is its write cursor). The bytes that the code wrote up   *)
(* to there are the stack window, the TLS block, the read cursor of `in`,    *)
(* the three cursors of handshake.io and its blob (s2n_mp_wcall): the rest   *)
(* of the memory is that of the state at the head of the pass.               *)
(* The invariant of a receive handler at its call, and the facts that the *)
(* contract of the handler asks of the stuffer handshake.io (the body from *)
(* the read cursor, the room), from the invariant inside the function at the *)
(* head of the pass (the message is complete: u = hb ++ d, and it is the *)
(* whole of the bytes: the class X9 is excluded) and the state at the call. *)

let S2N_MP_PEND_STMT =
 `!pc imp hs12 sm12 sk w cbw stackpointer tlsb ea el ev ka kl conn blocked io
   iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
   (heap_repr:H->armstate->bool) live alloc free (h:H) mdr (mo:num->K) mds H
   HL aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads SEAL OPEN kv
   (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz (sko:num->N) SIGN dps
   xv (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q) tl tt P cfg g
   (hb:byte list) (d:byte list) s s'.
    s2n_srv_env_hyp pc imp sk w cbw stackpointer tlsb ea el ev ka kl conn
      blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
      regions align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv
      ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
      dps xv xo dhv dho rko ro tl tt /\
    heap_repr h s /\
    s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
      cfg conn recvf sendf rctx sctx io iol inpf outpf live h g hb d s /\
    ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) /\
    tls_hs_complete (APPEND hb d) /\
    LENGTH (APPEND hb d) <= 17413 /\
    val conn + s2n_connection_size <= 2 EXP 64 /\
    ALL (nonoverlapping (conn,s2n_connection_size))
        [word_sub stackpointer (word(sk + w)),sk + w;
         tlsb,libs2n_tls_size;
         read (memory :> bytes64
           (word_add conn (word s2n_connection__handshake__io__blob__data))) s,
         val(read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__io__blob__size)))
           s)] /\
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                SP] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
                    (s2n_mp_wcall conn stackpointer sk w tlsb s))) s s'
    /\ s2n_mp_call conn (APPEND hb d) s s'
    ==> s2n_srv_inv_pend_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
          cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g
          (APPEND hb d) s' /\
        s2n_srv_io_body conn (TL(TL(TL(TL(APPEND hb d))))) s' /\
        s2n_hsl_hio_ok conn live h (tls_g_tr g) s' /\
        s2n_srv_io_sending conn (APPEND hb d) s' /\
        s2n_drv_in_rec conn (tls_g_ri g) [] s' /\
        s2n_drv_buf_in conn s'`;;

(* ------------------------------------------------------------------------- *)
(* Small lemmas of the glue lemmas *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_INCOMPLETE_NIL = prove
 (`tls_hs_incomplete ([]:byte list)`,
  REWRITE_TAC[tls_hs_incomplete; LENGTH] THEN ARITH_TAC);;

let S2N_MP_REC_INCOMPLETE_NIL = prove
 (`tls_rec_incomplete ([]:byte list)`,
  REWRITE_TAC[tls_rec_incomplete; LENGTH] THEN ARITH_TAC);;

(* the view of the unprocessed bytes u as the pending message u with nothing *)
(* after it *)

let S2N_MP_VIEW_OF_MID = prove
 (`!P cfg ss tr ri ro R rest S (u:byte list) st.
     tls_view_mid P cfg ss tr ri ro R rest S u st F
     ==> tls_srv_view P cfg ss tr ri ro R rest S u st F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid; tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `[]:byte list`] THEN
  ASM_REWRITE_TAC[APPEND_NIL; S2N_MP_INCOMPLETE_NIL]);;

let S2N_MP_BYTELIST_APPEND = prove
 (`!(a:int64) (l1:byte list) (l2:byte list) s.
     read (memory :> bytelist(a,LENGTH (APPEND l1 l2))) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; read_bytelist_append]);;

(* the body of a message in handshake.io: the bytes after its header *)

let S2N_MP_BYTELIST_TL4 = prove
 (`!(a:int64) (u:byte list) s.
     4 <= LENGTH u /\ read (memory :> bytelist(a,LENGTH u)) s = u
     ==> read (memory :> bytelist(word_add a (word 4),LENGTH u - 4)) s =
         TL(TL(TL(TL u)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a0:byte` (X_CHOOSE_THEN `b0:byte`
    (X_CHOOSE_THEN `c0:byte` (X_CHOOSE_THEN `e0:byte`
      (X_CHOOSE_THEN `r:byte list` SUBST_ALL_TAC)))) o
    MATCH_MP S2N_MP_LIST4) THEN
  MP_TAC(ISPECL [`a:int64`; `[a0;b0;c0;e0]:byte list`; `r:byte list`;
                 `s:armstate`] S2N_MP_BYTELIST_APPEND) THEN
  REWRITE_TAC[APPEND; LENGTH; TL] THEN
  SUBGOAL_THEN `SUC(SUC(SUC(SUC(LENGTH(r:byte list))))) - 4 = LENGTH r`
   SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `SUC(SUC(SUC(SUC 0))) = 4` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[]);;

(* the bytes that the call of the handler writes are among those of the *)
(* regions of the K lemma *)

let S2N_MP_CONT_IN = prove
 (`contained (word_add (conn:int64) (word 1736),4) (word_add conn (word
   1712),40)`,
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add (conn:int64) (word 1736))
                         (word_add conn (word 1712)) = word 24`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_MP_WK_WCALL = prove
 (`!(conn:int64) (stackpointer:int64) sk w (tlsb:int64) (s:armstate) (a:int64).
     ALL (nonoverlapping (a,1))
         (APPEND (s2n_mp_wbuf conn s)
                 [word_sub stackpointer (word(sk + w)),sk + w;
                  tlsb,libs2n_tls_size])
     ==> ALL (nonoverlapping (a,1)) (s2n_mp_wcall conn stackpointer sk w tlsb
       s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL; s2n_mp_wbuf; s2n_mp_wcall] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_add (conn:int64) (word 1712),40)` THEN
  ASM_REWRITE_TAC[S2N_MP_CONT_IN]);;

(* a field of the connection lies in the connection *)

let S2N_MP_CONT_CONN = prove
 (`!(conn:int64) k n. k + n <= 4280
                      ==> contained (word_add conn (word k),n) (conn,4280)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add (conn:int64) (word k)) conn = word k`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* nonoverlapping (conn + k, n) X (or the other way round), from            *)
(* nonoverlapping (conn,4280) X *)

let S2N_MP_APART_CONN1_TAC =
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_MP_CONT_CONN THEN ARITH_TAC;
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC]];;

let S2N_MP_APART_CONN_TAC =
  FIRST [S2N_MP_APART_CONN1_TAC;
         ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN S2N_MP_APART_CONN1_TAC];;

(* ------------------------------------------------------------------------- *)
(* The reads of the fields of the connection at the state after the call of *)
(* the handler, from those at the state before: a field that the call does *)
(* not write is kept (the frame of the regions written), the others are
   given *)
(* by the facts of the call (S2N_MP_PEND). *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_conn_read t =
  match t with
    Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),
            Comb(Const(bw,_),
              Comb(Comb(Const("word_add",_),Var("conn",_)),
                   Comb(Const("word",_),k))))),
         st)
    when is_numeral k && mem bw ["bytes8"; "bytes32"; "bytes64"] ->
      Some(bw,dest_small_numeral k,st)
  | _ -> None;;

let s2n_mp_conn_reads tm =
  let acc = ref [] in
  let rec walk t =
    (match s2n_mp_conn_read t with
       Some _ -> if not(mem t !acc) then acc := t :: !acc
     | None -> ());
    (match t with
       Comb(a,b) -> walk a; walk b
     | Abs(_,b) -> walk b
     | _ -> ()) in
  walk tm; rev !acc;;

(* the goal read (bytesW a) s' = read (bytesW a) s, by the frame fact among *)
(* the assumptions (a frame with a list of regions in MAP) *)

let S2N_MP_KEEP_TAC =
  W(fun (asl,w) ->
    let l = lhand w and r = rand w in
    let s' = rand l and s = rand r in
    let c = rand(rator l) in
    let d = rand c in
    let a = rand d and bw = fst(dest_const(rator d)) in
    let kth = match bw with
        "bytes64" -> CONJUNCT1 S2N_MP_FRAME_KEEP
      | "bytes32" -> CONJUNCT1(CONJUNCT2 S2N_MP_FRAME_KEEP)
      | _ -> CONJUNCT2(CONJUNCT2 S2N_MP_FRAME_KEEP) in
    let frame = snd(find (fun (_,th) ->
      let c = concl th in
      maychange_term c && rand c = s' && rand(rator c) = s &&
      can (find_term (fun t -> match t with
             Comb(Comb(Const("MAP",_),_),_) -> true | _ -> false)) c) asl) in
    let mapt = find_term (fun t -> match t with
             Comb(Comb(Const("MAP",_),_),_) -> true | _ -> false) (concl frame)
               in
    let wl = rand mapt in
    MP_TAC(ISPECL [wl; a; s; s'] kth) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL_APPEND; ALL; s2n_mp_wcall; s2n_mp_wbuf] THEN
        REPEAT CONJ_TAC THEN
        FIRST [S2N_MP_APART_CONN_TAC; NONOVERLAPPING_TAC];
        ACCEPT_TAC frame];
      DISCH_THEN ACCEPT_TAC]);;

(* the equations for all the reads of the connection at s' in a term that    *)
(* the call does not write (offsets outside the cursors written) *)

let s2n_mp_keep_eqs asl s s' tm written =
  let reads = filter (fun t -> match s2n_mp_conn_read t with
      Some(bw,k,st) -> st = s' && not(mem (bw,k) written)
    | None -> false) (s2n_mp_conn_reads tm) in
  map (fun t ->
    TAC_PROOF((asl,mk_eq(t,vsubst [s,s'] t)), S2N_MP_KEEP_TAC)) reads;;

let S2N_MP_LENGTH_TL4 = prove
 (`!u:byte list. 4 <= LENGTH u ==> LENGTH (TL(TL(TL(TL u)))) = LENGTH u - 4`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a0:byte` (X_CHOOSE_THEN `b0:byte`
    (X_CHOOSE_THEN `c0:byte` (X_CHOOSE_THEN `e0:byte`
      (X_CHOOSE_THEN `r:byte list` SUBST_ALL_TAC)))) o
    MATCH_MP S2N_MP_LIST4) THEN
  REWRITE_TAC[TL; LENGTH] THEN ARITH_TAC);;

let S2N_MP_COMPLETE_LEN4 = prove
 (`!u:byte list. tls_hs_complete u ==> 4 <= LENGTH u`,
  GEN_TAC THEN REWRITE_TAC[tls_hs_complete] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;
