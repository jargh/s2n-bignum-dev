(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_advance_message_spec.ml. The entries and the  *)
(* writers that the code reads are named first (e0, e1, e2 the entries at mn,*)
(* mn + 1 and mn + 2, w0, w1, w2 their writers, rt1 the record type of e1,   *)
(* ow the connection's own writer), and the message number and the corking   *)
(* call of the statement are put in terms of them. The frame is conditional, *)
(* so the preservation of the registers uses variants of                     *)
(* ENSURES_PRESERVED_TAC that split on its conditions; the only case split   *)
(* before the simulation is on bit 8 of the flags and a NULL receive context *)
(* (whether the byte of the context is read and must be kept by the stores). *)
(* The simulation then runs with S2N_AM_RUN_TAC, which does the calls of the *)
(* five callees by their statements, stops at the loads from the tables      *)
(* (whose addresses the simulation computes from the zero and sign           *)
(* extensions of the fields: the registers are put in the form               *)
(* word_add (word pc) (word n) first and the entries read by S2N_AM_HS_READ, *)
(* S2N_AM_WRITER_READ and S2N_AM_RT_READ), and splits on the comparisons of  *)
(* the branches that the facts do not decide (S2N_AM_SPLIT_PC_TAC), until    *)
(* every path returns.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_advance_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ADVANCE_MESSAGE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_advance_message"];;

let S2N_AM_EX = S2N_ADVANCE_MESSAGE_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic: sign and zero extensions of small values, the address         *)
(* offsets that SBFIZ, UMADDL and the shifts compute, and sums of offsets    *)
(* from pc.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_SX = prove
 (`!x:int32. val x < 2 EXP 31 ==> word_sx x:int64 = word(val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  MP_TAC(ISPEC `x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let S2N_AM_ZX = prove
 (`!n. n < 2 EXP 32 ==> word_zx (word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_AM_WADD_VAL = prove
 (`!(x:int32) k. word_add x (word k) = word(val x + k)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_AM_SX_ADD = prove
 (`!(mn:int32) k. val mn + k < 2 EXP 31
                  ==> word_sx (word_add mn (word k)):int64 = word(val mn + k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_AM_WADD_VAL] THEN
  SUBGOAL_THEN `val(word(val(mn:int32) + k):int32) = val mn + k`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `word(val(mn:int32) + k):int32` S2N_AM_SX) THEN
  ASM_REWRITE_TAC[]);;

let S2N_AM_SBFIZ = prove
 (`!mn:int32. val mn < 32
              ==> val(word_sxfrom 33
                       (word_shl (word_subword (word_zx mn:int64) (0,32)) 2)
                      :int64) = 4 * val mn`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~bit 31 (mn:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[BIT_VAL] THEN
    SUBGOAL_THEN `val(mn:int32) DIV 2 EXP 31 = 0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[DIV_EQ_0] THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sxfrom 33 (word_shl (word_subword (word_zx (mn:int32):int64) (0,32))
                    2):int64 = word_shl (word_zx mn) 2`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN BITBLAST_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 32 ==> x < 2 EXP 64 /\ 2 EXP 2 * x < 2 EXP 64`] THEN
  ARITH_TAC);;

let S2N_AM_TIMES24 = prove
 (`!e. e < 2 EXP 32
       ==> !b:int64.
             word_add b (word_shl (word_add (word_zx (word e:int32))
                                   (word_shl (word_zx (word e:int32)) 1)) 3) =
             word_add b (word(24 * e))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_AM_ZX] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_AM_TIMES24_SHL = prove
 (`!e. e < 2 EXP 32
       ==> word_shl (word_add (word_zx (word e:int32))
                     (word_shl (word_zx (word e:int32)) 1)) 3 =
           word(24 * e):int64`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_AM_ZX] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

let S2N_AM_PCADD = prove
 (`!p a n. word_add (word p) (word(a + n)):int64 =
           word_add (word_add (word p) (word a)) (word n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The tables: the bound of the entries of the TLS 1.3 rows, the entries of  *)
(* the TLS 1.2 tables from their bytes, and the reads of the code at         *)
(* word_add (word pc) (word n) from either table, by the state machine sm.   *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_ROW_BOUND = prove
 (`!t k. k < 32
         ==> EL k (tls13_handshake_row_gcc13_O2 t) <= APPLICATION_DATA`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
  REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]);;

let S2N_AM_TLS12_READ = prove
 (`!(m:(S,int64->byte)component) s b hs t k.
     read (m :> bytes(b,32768)) s = hs /\ t < 256 /\ k < 32
     ==> read (m :> bytes32(word_add b (word(128 * t + 4 * k)))) s =
         word(s2n_conn_tls12_handshake_entry_gcc13_O2 hs t k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BYTES32_WBYTES; s2n_conn_tls12_handshake_entry_gcc13_O2] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `32768`; `hs:num`;
                 `128 * t + 4 * k`; `s:S`]
          (INST_TYPE [`:32`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;

let S2N_AM_TLS12_BYTE_READ = prove
 (`!(m:(S,int64->byte)component) s b n x k.
     read (m :> bytes(b,n)) s = x /\ k < n
     ==> read (m :> bytes8(word_add b (word k))) s =
         word((x DIV 2 EXP (8 * k)) MOD 2 EXP 8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BYTES8_WBYTES] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `n:num`; `x:num`;
                 `k:num`; `s:S`]
          (INST_TYPE [`:8`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;

let S2N_AM_HS_READ = prove
 (`!pc sm hs12 htype s a k.
     read (memory :> bytes(word_add (word pc) (word data_tls13_handshakes),
                           32768)) s =
     num_of_wordlist tls13_handshakes_gcc13_O2 /\
     read (memory :> bytes(word_add (word pc) (word data_handshakes),32768))
          s = hs12 /\
     val(htype:int32) < 256 /\ k < 32 /\
     a = word_add (word pc)
          (word((if sm:int32 = word 2 then data_tls13_handshakes
                 else data_handshakes) + 128 * val htype + 4 * k))
     ==> read (memory :> bytes32 a) s =
         word(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) k)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[S2N_AM_PCADD] THEN
  REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THENL
   [MATCH_MP_TAC TLS13_HANDSHAKES_READ_GCC13_O2;
    MATCH_MP_TAC S2N_AM_TLS12_READ] THEN
  ASM_REWRITE_TAC[]);;

let S2N_AM_WRITER_READ = prove
 (`!pc sm sm12 s a i.
     read (memory :> bytes(word_add (word pc) (word data_tls13_state_machine),
                           504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
     read (memory :> bytes(word_add (word pc) (word data_state_machine),504))
          s = sm12 /\
     i <= APPLICATION_DATA /\
     a = word_add (word pc)
          (word((if sm:int32 = word 2 then data_tls13_state_machine
                 else data_state_machine) + 24 * i + 2))
     ==> read (memory :> bytes8 a) s =
         word(s2n_advance_message_writer_gcc13_O2 sm sm12 i)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[S2N_AM_PCADD] THEN
  REWRITE_TAC[s2n_advance_message_writer_gcc13_O2] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`memory`; `s:armstate`;
       `word_add (word pc) (word data_tls13_state_machine):int64`;
       `pc:num`; `i:num`] TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]];
    MATCH_MP_TAC S2N_AM_TLS12_BYTE_READ THEN EXISTS_TAC `504` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_AM_RT_READ = prove
 (`!pc sm sm12 s a i.
     read (memory :> bytes(word_add (word pc) (word data_tls13_state_machine),
                           504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
     read (memory :> bytes(word_add (word pc) (word data_state_machine),504))
          s = sm12 /\
     i <= APPLICATION_DATA /\
     a = word_add (word pc)
          (word((if sm:int32 = word 2 then data_tls13_state_machine
                 else data_state_machine) + 24 * i))
     ==> read (memory :> bytes8 a) s =
         word(if sm = word 2 then tls13_sm_record_type_gcc13_O2 i
              else (sm12 DIV 2 EXP (8 * (24 * i))) MOD 2 EXP 8)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[S2N_AM_PCADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`memory`; `s:armstate`;
       `word_add (word pc) (word data_tls13_state_machine):int64`;
       `pc:num`; `i:num`] TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]];
    MATCH_MP_TAC S2N_AM_TLS12_BYTE_READ THEN EXISTS_TAC `504` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_AM_ENTRY_BOUND = prove
 (`!sm hs12 t k.
     (~(sm:int32 = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 t k
          <= APPLICATION_DATA) /\ k < 32
     ==> s2n_conn_message_type_gcc13_O2 sm hs12 t k <= APPLICATION_DATA`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[S2N_AM_ROW_BOUND]);;

let S2N_AM_WRITER_BOUND = prove
 (`!sm sm12 i. s2n_advance_message_writer_gcc13_O2 sm sm12 i < 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_advance_message_writer_gcc13_O2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS13_SM_BOUNDS_GCC13_O2] THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; MOD_LT_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_AM_OWN_BOUND = prove
 (`!mode. s2n_advance_message_own_writer_gcc13_O2 mode < 256`,
  GEN_TAC THEN REWRITE_TAC[s2n_advance_message_own_writer_gcc13_O2] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The comparisons of the bytes that the code loads (zero-extended to 32     *)
(* bits) with constants, with each other and with the writer that CSEL       *)
(* chooses by the mode.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_BYTE_EQ = prove
 (`!w n. w < 256 /\ n < 256
         ==> (word_zx (word w:byte):int32 = word n <=> w = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_8; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;
    ARITH_RULE `x < 256 ==> x < 4294967296`]);;

let S2N_AM_BYTE_EQ2 = prove
 (`!a b. a < 256 /\ b < 256
         ==> (word_zx (word a:byte):int32 = word_zx (word b:byte) <=> a = b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_8; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;
    ARITH_RULE `x < 256 ==> x < 4294967296`]);;

let S2N_AM_OWN = prove
 (`!w mode.
     w < 256
     ==> (val (word_sub (word_zx (word w:byte):int32)
                (if ~(val (word_sub (mode:int32) (word 1)) = 0)
                 then word 83 else word 67)) = 0 <=>
          w = s2n_advance_message_own_writer_gcc13_O2 mode)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_advance_message_own_writer_gcc13_O2; VAL_EQ_0;
              WORD_SUB_EQ_0] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[S2N_AM_BYTE_EQ; ARITH] THEN
  ASM_MESON_TAC[]);;

(* The byte comparisons as comparisons of numbers, with the bounds x < 256   *)
(* from the assumptions asl.                                                 *)

let S2N_AM_BYTE_CONV0 asl =
  let bound a =
    let t = mk_comb(mk_comb(`(<):num->num->bool`,a),`256`) in
    if is_numeral a then EQT_ELIM(NUM_REDUCE_CONV t)
    else snd(find (fun (_,th) -> concl th = t) asl) in
  fun tm ->
    match tm with
      Comb(Comb(Const("=",_),Comb(Const("word_zx",_),Comb(Const("word",_),a))),
           Comb(Const("word",_),n))
        when is_numeral n ->
        MP (SPECL [a;n] S2N_AM_BYTE_EQ) (CONJ (bound a) (bound n))
    | Comb(Comb(Const("=",_),Comb(Const("word_zx",_),Comb(Const("word",_),a))),
           Comb(Const("word_zx",_),Comb(Const("word",_),b))) ->
        MP (SPECL [a;b] S2N_AM_BYTE_EQ2) (CONJ (bound a) (bound b))
    | Comb(Comb(Const("=",_),Comb(Const("val",_),Comb(Comb(Const("word_sub",_),
           Comb(Const("word_zx",_),Comb(Const("word",_),a))),_))),_) ->
        MP (SPECL [a; `mode:int32`] S2N_AM_OWN) (bound a)
    | _ -> failwith "S2N_AM_BYTE_CONV";;

let S2N_AM_BYTE_CONV asl tm =
  let th = S2N_AM_BYTE_CONV0 asl tm in
  if lhs(concl th) = tm then th else failwith "S2N_AM_BYTE_CONV";;

(* ------------------------------------------------------------------------- *)
(* The message number and the corking call of the statement in terms of the  *)
(* names of the entries and the writers.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_NEXT_THM = prove
 (`!sm hs12 sm12 mode htype mn e1 w1 rt1 ow.
     s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
       (val(mn:int32) + 1) = e1 /\
     s2n_advance_message_writer_gcc13_O2 sm sm12 e1 = w1 /\
     (if sm = word 2 then tls13_sm_record_type_gcc13_O2 e1
      else (sm12 DIV 2 EXP (8 * (24 * e1))) MOD 2 EXP 8) = rt1 /\
     s2n_advance_message_own_writer_gcc13_O2 mode = ow
     ==> s2n_advance_message_next_gcc13_O2 sm mode (val htype) (val mn) =
         if sm = word 2 /\ ~(w1 = ow) /\ rt1 = TLS_CHANGE_CIPHER_SPEC
         then val mn + 2 else val mn + 1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_conn_message_type_gcc13_O2;
              s2n_advance_message_writer_gcc13_O2;
              s2n_advance_message_next_gcc13_O2] THEN
  ASM_CASES_TAC `sm:int32 = word 2` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_AM_CORK_THM = prove
 (`!sm hs12 sm12 mode htype mn e0 e1 e2 w0 w1 w2 rt1 ow.
     s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
       (val(mn:int32)) = e0 /\
     s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn + 1) = e1 /\
     s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn + 2) = e2 /\
     s2n_advance_message_writer_gcc13_O2 sm sm12 e0 = w0 /\
     s2n_advance_message_writer_gcc13_O2 sm sm12 e1 = w1 /\
     s2n_advance_message_writer_gcc13_O2 sm sm12 e2 = w2 /\
     (if sm = word 2 then tls13_sm_record_type_gcc13_O2 e1
      else (sm12 DIV 2 EXP (8 * (24 * e1))) MOD 2 EXP 8) = rt1 /\
     s2n_advance_message_own_writer_gcc13_O2 mode = ow
     ==> s2n_advance_message_cork_call_gcc13_O2 sm hs12 sm12 mode
           (val htype) (val mn) =
         (let w = if sm = word 2 /\ ~(w1 = ow) /\ rt1 = TLS_CHANGE_CIPHER_SPEC
                  then w2 else w1 in
          if w = 65 \/ w = w0 then 0 else if w = ow then 1 else 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_advance_message_cork_call_gcc13_O2] THEN
  MP_TAC(SPECL [`sm:int32`; `hs12:num`; `sm12:num`; `mode:int32`;
                `htype:int32`; `mn:int32`; `e1:num`; `w1:num`; `rt1:num`;
                `ow:num`] S2N_AM_NEXT_THM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!c. s2n_advance_message_writer_gcc13_O2 sm sm12
          (s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
            (if c then val(mn:int32) + 2 else val mn + 1)) =
        if c then w2 else w1`
   (fun th -> REWRITE_TAC[th])
  THENL [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;

(* ------------------------------------------------------------------------- *)
(* ENSURES_PRESERVED_TAC and ENSURES_EXISTING_PRESERVED_TAC for a frame with *)
(* conditional parts: their side condition, that the frame keeps the         *)
(* register, is proved in each case of the conditions.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_FRAME_SIDE_TAC =
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV
   COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN
  REFL_TAC;;

let S2N_AM_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [S2N_AM_FRAME_SIDE_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC] THEN
    W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))))];;

let S2N_AM_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [S2N_AM_FRAME_SIDE_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC]];;

(* ------------------------------------------------------------------------- *)
(* S2N_RUN_TAC of common.ml with a list of PC offsets (stops) at which it    *)
(* stops before the instruction.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_AM_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_AM_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_AM_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_AM_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_AM_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* Small tactics on the current state s(k-1) of the goal: f s k for it, the  *)
(* rewriting of only its register facts, the memory fact of the load of the  *)
(* step k as the simulation computes its address (proved by MATCH_MP_TAC     *)
(* lth after the abbreviations names are expanded), steps, a tactic at a PC  *)
(* offset, and implications of the assumptions discharged.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_STATE_TAC (f:term->int->tactic) =
  W(fun (asl,w) ->
    let s = rand w in
    let sn = fst(dest_var s) in
    let n = int_of_string(String.sub sn 1 (String.length sn - 1)) in
    f s (n + 1));;

let S2N_AM_REG_RULE_TAC cs s ths =
  let lhss = map (fun c -> mk_comb(c,s)) cs in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && mem (lhand(concl th)) lhss then
      let th' = REWRITE_RULE ths th in
      if concl th' = concl th then NO_TAC else ASSUME_TAC th'
    else NO_TAC));;

let S2N_AM_LOAD_TAC lth names v k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`)
    and s' = mk_var("s"^string_of_int k,`:armstate`) in
    let ths = map snd (filter (fun (_,th) -> free_in s (concl th)) asl) in
    let th = ARM_CONV (snd S2N_AM_EX) ths (list_mk_comb(`arm`,[s;s'])) in
    let is_rd t =
      match t with
        Comb(Comb(Const("read",_),
                  Comb(Comb(Const(":>",_),Const("memory",_)),_)),s0) ->
          s0 = s
      | _ -> false in
    let rd = find_term is_rd (rand(concl th)) in
    SUBGOAL_THEN (mk_eq(rd,v)) ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC names THEN
      MATCH_MP_TAC lth THEN TRY(EXISTS_TAC `pc:num`) THEN
      ASM_REWRITE_TAC[] THEN
      TRY(AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC) THEN NO_TAC;
      ALL_TAC]);;

let S2N_AM_LOADN_TAC lth names v =
  S2N_AM_STATE_TAC (fun s k -> S2N_AM_LOAD_TAC lth names v k);;

let S2N_AM_STEPN_TAC n =
  S2N_AM_STATE_TAC (fun s k -> ARM_STEPS_TAC S2N_AM_EX (k--(k+n-1)));;

let S2N_AM_AT_TAC off tac =
  W(fun (asl,w) ->
    let s = rand w in
    let pct = mk_comb(`read PC:armstate->int64`,s) in
    let target = mk_comb(`word:num->int64`,
                   mk_binop `(+):num->num->num` `pc:num`
                            (mk_small_numeral off)) in
    if exists (fun (_,th) -> concl th = mk_eq(pct,target)) asl then tac
    else ALL_TAC);;

let S2N_AM_IMP_TAC ant =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = ant then
      MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]
    else NO_TAC);;

let S2N_AM_SPLIT_IF_UNKNOWN tm =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = tm || concl th = mk_neg tm) asl
    then ALL_TAC else ASM_CASES_TAC tm);;

(* ------------------------------------------------------------------------- *)
(* Branches: the PC of the current state rewritten with ths and then the     *)
(* assumptions; normalised (zero extensions and byte comparisons); and, if   *)
(* it is still conditional, split on the comparisons of numbers in its       *)
(* condition (or on the condition itself, if it is a disjunction or has no   *)
(* such comparisons) and normalised again.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC ths THEN ASM_REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_AM_COND_OR = prove
 (`!p q. (if ~p then q else T) <=> p \/ q`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[]);;

let S2N_AM_NORM_PC_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    CONV_TAC(ONCE_DEPTH_CONV(S2N_AM_BYTE_CONV asl)) THEN
    REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    CONV_TAC(DEPTH_CONV(S2N_AM_BYTE_CONV asl)) THEN
    REWRITE_TAC[S2N_AM_COND_OR] THEN
    ASM_REWRITE_TAC[COND_ID] THEN DISCH_TAC);;

let S2N_AM_PC_IS_COND =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
        if is_cond(rand(concl th)) then ALL_TAC else NO_TAC
    with Failure _ -> NO_TAC);;

let S2N_AM_SPLIT_PC_TAC =
  S2N_AM_NORM_PC_TAC THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pcth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
    let v = rand(concl pcth) in
    if not(is_cond v) then ALL_TAC else
    let c = lhand(rator v) in
    let atoms = setify(find_terms (fun t -> is_eq t &&
                         type_of(lhand t) = `:num`) c) in
    let atoms = if atoms = [] || is_disj c then [c] else atoms in
    MAP_EVERY (fun a -> ASM_CASES_TAC a) atoms THEN
    S2N_AM_NORM_PC_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the final state (the first steps of                    *)
(* ENSURES_FINAL_STATE_TAC, whose attempt at the frame fails while its       *)
(* conditions are not resolved), the conditions of the frame and of the      *)
(* postcondition resolved by the case facts, the frame by                    *)
(* S2N_MONOTONE_MAYCHANGE_TAC, the stored message number, the stack pointer  *)
(* and the boolean ok of the byte of the receive context.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_EXISTS_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let v,bod = dest_exists w in
    let l = lhand bod in
    if is_cond l then EXISTS_TAC (lhand(rator l)) THEN REFL_TAC
    else (EXISTS_TAC `F` THEN REWRITE_TAC[] THEN NO_TAC) ORELSE
         (EXISTS_TAC `T` THEN REWRITE_TAC[] THEN NO_TAC));;

let S2N_AM_FINAL_TAC =
  ENSURES_OR_ENSURES_N_TAC
   (GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC)
   (GEN_REWRITE_TAC I [EVENTUALLY_N_TRIVIAL]) THEN
  GEN_REWRITE_TAC TRY_CONV [BETA_THM] THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_AM_WADD_VAL; ARITH_EQ] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
  TRY S2N_AM_EXISTS_TAC;;

(* ------------------------------------------------------------------------- *)
(* The stages of the proof: the assumptions, the names and their facts, the  *)
(* preservation of the registers and the simulation up to the test of the    *)
(* writer of the next message.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`;
    `mode:int32`; `fl:int32`; `sendf:int64`; `sctx:int64`; `rctx:int64`;
    `qb:byte`; `hs12:num`; `sm12:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `sof:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let cnz,rest = CONJ_PAIR rest in
    let hb,rest = CONJ_PAIR rest in
    let mb,rest = CONJ_PAIR rest in
    let tb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let soc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC cnz THEN ASSUME_TAC hb THEN ASSUME_TAC mb THEN
    ASSUME_TAC tb THEN ASSUME_TAC contract THEN ASSUME_TAC soc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "setsockopt"
     (REWRITE_RULE[s2n_socket_write_cork_setsockopt_contract] soc) THEN
    MP_TAC rest);;

let S2N_AM_NAMES_TAC =
  SUBGOAL_THEN `val(mn:int32) < 32 /\ val mn + 1 < 32 /\ val mn + 2 < 32`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(mn:int32) < 30` THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `e0 = s2n_conn_message_type_gcc13_O2 (sm:int32) hs12
                     (val(htype:int32)) (val(mn:int32))` THEN
  ABBREV_TAC `e1 = s2n_conn_message_type_gcc13_O2 (sm:int32) hs12
                     (val(htype:int32)) (val(mn:int32) + 1)` THEN
  ABBREV_TAC `e2 = s2n_conn_message_type_gcc13_O2 (sm:int32) hs12
                     (val(htype:int32)) (val(mn:int32) + 2)` THEN
  ABBREV_TAC
   `w0 = s2n_advance_message_writer_gcc13_O2 (sm:int32) sm12 e0` THEN
  ABBREV_TAC
   `w1 = s2n_advance_message_writer_gcc13_O2 (sm:int32) sm12 e1` THEN
  ABBREV_TAC
   `w2 = s2n_advance_message_writer_gcc13_O2 (sm:int32) sm12 e2` THEN
  ABBREV_TAC
   `rt1 = if (sm:int32) = word 2 then tls13_sm_record_type_gcc13_O2 e1
          else (sm12 DIV 2 EXP (8 * (24 * e1))) MOD 2 EXP 8` THEN
  ABBREV_TAC `ow = s2n_advance_message_own_writer_gcc13_O2 (mode:int32)` THEN
  SUBGOAL_THEN `e0 <= APPLICATION_DATA /\ e1 <= APPLICATION_DATA`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e0"; "e1"] THEN CONJ_TAC THEN
    MATCH_MP_TAC S2N_AM_ENTRY_BOUND THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(sm:int32 = word 2 ==> e2 <= APPLICATION_DATA) /\
                w0 < 256 /\ w1 < 256 /\ w2 < 256 /\ rt1 < 256 /\
                e0 < 2 EXP 32 /\ e1 < 2 EXP 32 /\ ow < 256 /\ ~(ow = 65)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN EXPAND_TAC "e2" THEN MATCH_MP_TAC S2N_AM_ENTRY_BOUND THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "w0" THEN REWRITE_TAC[S2N_AM_WRITER_BOUND];
      EXPAND_TAC "w1" THEN REWRITE_TAC[S2N_AM_WRITER_BOUND];
      EXPAND_TAC "w2" THEN REWRITE_TAC[S2N_AM_WRITER_BOUND];
      EXPAND_TAC "rt1" THEN COND_CASES_TAC THEN
      REWRITE_TAC[TLS13_SM_BOUNDS_GCC13_O2] THEN
      REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; MOD_LT_EQ] THEN
      CONV_TAC NUM_REDUCE_CONV;
      UNDISCH_TAC `e0 <= APPLICATION_DATA` THEN ARITH_TAC;
      UNDISCH_TAC `e1 <= APPLICATION_DATA` THEN ARITH_TAC;
      EXPAND_TAC "ow" THEN REWRITE_TAC[S2N_AM_OWN_BOUND];
      EXPAND_TAC "ow" THEN
      REWRITE_TAC[s2n_advance_message_own_writer_gcc13_O2] THEN
      COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC(SPECL [`sm:int32`; `hs12:num`; `sm12:num`; `mode:int32`;
                `htype:int32`; `mn:int32`; `e1:num`; `w1:num`; `rt1:num`;
                `ow:num`] S2N_AM_NEXT_THM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`sm:int32`; `hs12:num`; `sm12:num`; `mode:int32`;
                `htype:int32`; `mn:int32`; `e0:num`; `e1:num`; `e2:num`;
                `w0:num`; `w1:num`; `w2:num`; `rt1:num`; `ow:num`]
         S2N_AM_CORK_THM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF];;

let S2N_AM_INIT_TAC =
  S2N_AM_EXISTING_PRESERVED_TAC `SP` THEN
  S2N_AM_EXISTING_PRESERVED_TAC `X30` THEN
  S2N_AM_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_AM_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_AM_PRESERVED_TAC "x20_init" `X20` THEN
  S2N_AM_PRESERVED_TAC "x21_init" `X21` THEN
  S2N_AM_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_AM_RUN_TAC (S2N_AM_EX,[]) [];;

(* The offset 4 * mn of SBFIZ in X0 and X5 at the state s; the offsets       *)
(* 24 * e of the entries of the state machine for the regs at the state s.   *)

let S2N_AM_MN_TAC s =
  FIRST_ASSUM(fun mth -> if concl mth = `val(mn:int32) < 32` then
     S2N_AM_REG_RULE_TAC [`read X0:armstate->int64`;
                          `read X5:armstate->int64`] s
       [WORD_ZX_ZX_32_64; MP (SPEC `mn:int32` S2N_AM_SBFIZ) mth]
   else NO_TAC);;

let S2N_AM_T24_TAC e regs s =
  FIRST_ASSUM(fun eth ->
    if concl eth = mk_comb(mk_comb(`(<):num->num->bool`,e),`2 EXP 32`) then
      S2N_AM_REG_RULE_TAC regs s
       [MP (SPEC e S2N_AM_TIMES24) eth; MP (SPEC e S2N_AM_TIMES24_SHL) eth]
    else NO_TAC);;

let S2N_AM_PREFIX_TAC =
  ASM_CASES_TAC `sm:int32 = word 2` THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_AM_RUN_TAC (S2N_AM_EX,[]) [0x68bb4] THEN
  S2N_AM_MN_TAC `s25:armstate` THEN
  S2N_AM_LOAD_TAC S2N_AM_HS_READ ["e0"] `word e0:int32` 26 THEN
  ARM_STEPS_TAC S2N_AM_EX (26--28) THEN
  S2N_AM_T24_TAC `e0:num` [`read X0:armstate->int64`] `s28:armstate` THEN
  S2N_AM_LOAD_TAC S2N_AM_WRITER_READ ["w0"] `word w0:byte` 29 THEN
  ARM_STEPS_TAC S2N_AM_EX (29--30) THEN
  S2N_AM_LOAD_TAC S2N_AM_HS_READ ["e1"] `word e1:int32` 31 THEN
  ARM_STEPS_TAC S2N_AM_EX (31--34) THEN
  S2N_AM_T24_TAC `e1:num`
   [`read X0:armstate->int64`; `read X1:armstate->int64`] `s34:armstate` THEN
  S2N_AM_LOAD_TAC S2N_AM_WRITER_READ ["w1"] `word w1:byte` 35 THEN
  ARM_STEPS_TAC S2N_AM_EX (35--37);;

(* ------------------------------------------------------------------------- *)
(* The calls of the five callees, after the case splits that their           *)
(* conditional postconditions and frames need: bit 8 of the flags (rctx is   *)
(* then NULL unless the case split at the start says otherwise) for          *)
(* s2n_socket_quickack; bit 7, a NULL send callback and a NULL context for   *)
(* s2n_socket_was_corked, whose read of the context is named cvc; a NULL     *)
(* context for the corking calls.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_QUICKACK_TAC =
  let qa = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
             S2N_AM_EX, S2N_SOCKET_QUICKACK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and split =
    W(fun (asl,w) ->
      if exists (fun (_,th) ->
           concl th = `bit 8 (fl:int32) /\ ~(rctx:int64 = word 0)`) asl
      then ALL_TAC
      else ASM_CASES_TAC `bit 8 (fl:int32)` THENL
            [SUBGOAL_THEN `rctx:int64 = word 0` ASSUME_TAC THENL
              [UNDISCH_TAC `~(bit 8 (fl:int32) /\ ~(rctx:int64 = word 0))` THEN
               ASM_REWRITE_TAC[];
               ALL_TAC];
             ALL_TAC]) in
  fun k ->
    split THEN
    qa [`conn:int64`; `fl:int32`; `rctx:int64`; `qb:byte`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `sof:int64`; `eloc:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_AM_WAS_CORKED_TAC =
  let wc = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
             S2N_AM_EX,
             S2N_SOCKET_WAS_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and split =
    ASM_CASES_TAC `bit 7 (fl:int32)` THENL
     [ASM_CASES_TAC `sendf:int64 = word 0` THENL
       [ALL_TAC;
        ASM_CASES_TAC `sctx:int64 = word 0` THENL
         [ALL_TAC;
          S2N_AM_IMP_TAC
           `bit 0 (fl:int32) /\ bit 7 fl /\ ~(sendf:int64 = word 0) /\
            ~(sctx:int64 = word 0)`]];
      ALL_TAC] in
  fun k ->
    split THEN
    ABBREV_TAC (mk_eq(`cvc:int32`,
      vsubst [mk_var("s"^string_of_int(k-1),`:armstate`),`s:armstate`]
       `read (memory :> bytes32(word_add (sctx:int64) (word 8))) s`)) THEN
    wc [`conn:int64`; `fl:int32`; `sendf:int64`; `sctx:int64`; `cvc:int32`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_AM_MANAGED_CORKED_TAC =
  let imc = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_AM_EX,
    S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k ->
    imc [`conn:int64`; `fl:int32`; `pc:num`; `read X30 s`; `read SP s`;
         `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_AM_CORK_TAC th =
  let ck = S2N_SUBROUTINE_SIM_TAC
            (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_AM_EX, th) in
  fun k ->
    S2N_AM_SPLIT_IF_UNKNOWN `sctx:int64 = word 0` THEN
    ck [`conn:int64`; `sctx:int64`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `sof:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`] k;;

let S2N_AM_SUBS =
  [layout "s2n_socket_quickack", S2N_AM_QUICKACK_TAC;
   layout "s2n_socket_was_corked", S2N_AM_WAS_CORKED_TAC;
   layout "s2n_connection_is_managed_corked", S2N_AM_MANAGED_CORKED_TAC;
   layout "s2n_socket_write_cork",
   S2N_AM_CORK_TAC S2N_SOCKET_WRITE_CORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
   layout "s2n_socket_write_uncork",
   S2N_AM_CORK_TAC S2N_SOCKET_WRITE_UNCORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT];;

(* ------------------------------------------------------------------------- *)
(* The rest of the simulation: the loads of the record type of e1, of the    *)
(* entry at the new message number (e1, or e2 after a skip) and of its       *)
(* writer (w1 or w2), at their PC offsets, and rounds of S2N_AM_RUN_TAC with *)
(* the calls, the loads and the splits on the branches.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_AM_LOAD_RT_TAC =
  S2N_AM_LOADN_TAC S2N_AM_RT_READ ["rt1"] `word rt1:byte` THEN
  S2N_AM_STEPN_TAC 1;;

let S2N_AM_LOAD_ENTRY_TAC =
  let bth = prove
   (`val(mn:int32) < 30 ==> val mn + 1 < 2 EXP 31 /\ val mn + 2 < 2 EXP 31`,
    ARITH_TAC) in
  S2N_AM_STATE_TAC (fun s k ->
    FIRST_ASSUM(fun mth -> if concl mth = `val(mn:int32) < 30` then
     let b1,b2 = CONJ_PAIR(MP bth mth) in
     S2N_AM_REG_RULE_TAC [`read X0:armstate->int64`;
                          `read X1:armstate->int64`] s
       [WORD_ZX_ZX_32_64; MP (SPECL [`mn:int32`; `1`] S2N_AM_SX_ADD) b1;
        MP (SPECL [`mn:int32`; `2`] S2N_AM_SX_ADD) b2; word_zx;
        WORD_SHL_WORD; GSYM S2N_AM_PCADD]
     else NO_TAC)) THEN
  (S2N_AM_LOADN_TAC S2N_AM_HS_READ ["e1"] `word e1:int32` ORELSE
   S2N_AM_LOADN_TAC S2N_AM_HS_READ ["e2"] `word e2:int32`) THEN
  S2N_AM_STEPN_TAC 1;;

let S2N_AM_LOAD_WRITER_TAC =
  S2N_AM_STATE_TAC (fun s k ->
     S2N_AM_T24_TAC `e1:num` [`read X0:armstate->int64`] s THEN
     TRY(S2N_AM_IMP_TAC `sm:int32 = word 2` THEN
         SUBGOAL_THEN `e2 < 2 EXP 32` ASSUME_TAC THENL
          [UNDISCH_TAC `e2 <= APPLICATION_DATA` THEN ARITH_TAC; ALL_TAC] THEN
         S2N_AM_T24_TAC `e2:num` [`read X0:armstate->int64`] s)) THEN
  (S2N_AM_LOADN_TAC S2N_AM_WRITER_READ ["w1"] `word w1:byte` ORELSE
   S2N_AM_LOADN_TAC S2N_AM_WRITER_READ ["w2"] `word w2:byte`) THEN
  S2N_AM_STEPN_TAC 1;;

let S2N_AM_ROUND_TAC =
  S2N_AM_RUN_TAC (S2N_AM_EX,S2N_AM_SUBS) [0x68be4; 0x68c54; 0x68c60] THEN
  S2N_AM_AT_TAC 0x68be4 S2N_AM_LOAD_RT_TAC THEN
  S2N_AM_AT_TAC 0x68c54 S2N_AM_LOAD_ENTRY_TAC THEN
  S2N_AM_AT_TAC 0x68c60 S2N_AM_LOAD_WRITER_TAC THEN
  TRY(S2N_AM_PC_IS_COND THEN S2N_AM_SPLIT_PC_TAC);;

let rec S2N_AM_DRIVE_TAC n =
  if n = 0 then ALL_TAC else S2N_AM_ROUND_TAC THEN S2N_AM_DRIVE_TAC (n - 1);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_AM_INTRO_TAC THEN
  ASM_CASES_TAC `bit 8 (fl:int32) /\ ~(rctx:int64 = word 0)` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_AM_NAMES_TAC THEN S2N_AM_INIT_TAC THEN S2N_AM_PREFIX_TAC THEN
  S2N_AM_DRIVE_TAC 14 THEN S2N_AM_FINAL_TAC);;
