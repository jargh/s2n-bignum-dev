(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Pure lemmas of the proof of the call of s2n_read_full_record of           *)
(* s2n_handshake_read_io (RD_TLS): equations of words with numerals, bit 7  *)
(* of a byte, the bytes pending in the connection as the header bytes and   *)
(* the unread bytes of the input buffer (STREAM_ABS: with the header         *)
(* complete the bytes of the stuffer in are the bytes of the input buffer    *)
(* before its read cursor), the first five bytes of a stream as the header,  *)
(* and the length field of a record that is not complete.                    *)
(* ========================================================================= *)

needs "common/tls13_server_trace.ml";;

let S2N_RRT_WORD_EQ32 = prove
 (`!x:int32 n. n < 2 EXP 32 ==> ((x = word n) <=> (val x = n))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[WORD_VAL]]);;
let S2N_RRT_WORD_EQ8 = prove
 (`!x:byte n. n < 2 EXP 8 ==> ((x = word n) <=> (val x = n))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[WORD_VAL]]);;

let S2N_RRT_BIT7 = prove
 (`!x:byte. bit 7 x <=> 128 <= val x`,
  GEN_TAC THEN MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8; BIT_VAL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN ASM_CASES_TAC `128 <= val(x:byte)` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(x:byte) DIV 128 = 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ODD; ARITH]];
    SUBGOAL_THEN `val(x:byte) DIV 128 = 0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ODD; ARITH]]]);;

let S2N_RRT_STREAM_ABS = prove
 (`!(bl:int64->num->byte list) (hdr:int64) (bd:int64) (ind:int64)
    hwc brc bwc irc iwc.
     (!x. bl x 0 = []) /\ hwc <= 5 /\
     (hwc = 5 ==> bwc = brc) /\
     (~(ind = word 0) /\ hwc = 5 ==> brc = 5 + iwc) /\
     (hwc < 5 ==> irc = iwc) /\
     (ind = word 0 \/ ind = word_add bd (word 5)) /\
     irc <= iwc /\ (ind = word 0 ==> iwc = 0)
     ==> APPEND (bl hdr hwc)
           (if hwc = 5 then bl (word_add ind (word irc)) (iwc - irc)
            else bl (word_add bd (word brc)) (bwc - brc)) =
         APPEND (bl hdr hwc)
           (bl (word_add bd (word (brc - (iwc - irc))))
               ((bwc - brc) + (iwc - irc)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  AP_TERM_TAC THEN
  ASM_CASES_TAC `hwc = 5` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(bwc:num) = brc` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `hwc = 5 ==> (bwc:num) = brc`)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(ind:int64) = word 0` THENL
     [SUBGOAL_THEN `iwc = 0` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          concl th = `(ind:int64) = word 0 ==> iwc = 0`)) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `irc = 0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[SUB_0; ADD_CLAUSES; SUB_REFL];
      SUBGOAL_THEN `(brc:num) = 5 + iwc` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          concl th =
          `~((ind:int64) = word 0) /\ hwc = 5 ==> (brc:num) = 5 + iwc`))
        THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(ind:int64) = word_add (bd:int64) (word 5)`
        ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          concl th =
          `(ind:int64) = word 0 \/ ind = word_add (bd:int64) (word 5)`))
        THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(brc:num) - (iwc - irc) = 5 + irc` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `((bwc:num) - brc) + (iwc - irc) = iwc - irc`
        SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[WORD_ADD;
        WORD_RULE `word_add (word_add (b:int64) x) y =
                   word_add b (word_add x y)`]];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(irc:num) = iwc` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `hwc < 5 ==> (irc:num) = iwc`)) THEN
      SUBGOAL_THEN `hwc < 5` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUB_REFL; ADD_CLAUSES; SUB_0]]);;
let S2N_RRT_BYTELIST0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist;
              READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;
let S2N_RRT_U16_NUM = prove
 (`!a b:byte. tls_u16 (word(tls_num [a;b]):int16) = [a;b]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_u16; VAL_WORD; DIMINDEX_16] THEN
  SUBGOAL_THEN `tls_num [a;b:byte] MOD 2 EXP 16 = tls_num [a;b]`
    SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MP_TAC(SPEC `[a;b:byte]` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPEC `[a;b:byte]` TLS_UINT_TLS_NUM) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]);;
let S2N_RRT_FIRST5 = prove
 (`!l:byte list. 5 <= LENGTH l
     ==> SUB_LIST(0,5) l = [EL 0 l; EL 1 l; EL 2 l; EL 3 l; EL 4 l]`,
  let rr = [ARITH_RULE `!n. 5 <= SUC n <=> 4 <= n`;
            ARITH_RULE `!n. 4 <= SUC n <=> 3 <= n`;
            ARITH_RULE `!n. 3 <= SUC n <=> 2 <= n`;
            ARITH_RULE `!n. 2 <= SUC n <=> 1 <= n`;
            ARITH_RULE `!n. 1 <= SUC n <=> T`;
            ARITH_RULE `5 <= 0 <=> F`; ARITH_RULE `4 <= 0 <=> F`;
            ARITH_RULE `3 <= 0 <=> F`; ARITH_RULE `2 <= 0 <=> F`;
            ARITH_RULE `1 <= 0 <=> F`] in
  let step t h t2 =
    DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN h (X_CHOOSE_THEN t2 SUBST_ALL_TAC))
      (ISPEC t list_CASES) THEN REWRITE_TAC([LENGTH] @ rr) in
  GEN_TAC THEN step `l:byte list` `h1:byte` `t1:byte list` THEN
  step `t1:byte list` `h2:byte` `t2:byte list` THEN
  step `t2:byte list` `h3:byte` `t3:byte list` THEN
  step `t3:byte list` `h4:byte` `t4:byte list` THEN
  step `t4:byte list` `h5:byte` `t5:byte list` THEN
  REWRITE_TAC[EL_CONS; COND_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(CHANGED_TAC(CONV_TAC(DEPTH_CONV num_CONV) THEN
                     REWRITE_TAC[SUB_LIST_CLAUSES])));;
let S2N_RRT_LEN_BOUND = prove
 (`!(rest:byte list) (inp:byte list) n.
     tls_rec_incomplete rest /\ LENGTH rest = 5 + n
     ==> 5 <= LENGTH (APPEND rest inp) /\
         n < val (word(tls_num [EL 3 (APPEND rest inp);
                                EL 4 (APPEND rest inp)]):int16)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_rec_incomplete] THEN STRIP_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[LENGTH_APPEND] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `EL 3 (APPEND rest inp:byte list) = EL 3 rest /\
                  EL 4 (APPEND rest inp:byte list) = EL 4 rest`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC TLS_EL_APPEND_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
    SUBGOAL_THEN `tls_num [EL 3 rest:byte; EL 4 rest] MOD 2 EXP 16 =
                  tls_num [EL 3 rest; EL 4 rest]` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MP_TAC(SPEC `[EL 3 rest:byte; EL 4 rest]`
        TLS_NUM_BOUND) THEN REWRITE_TAC[LENGTH] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_ARITH_TAC]]);;
