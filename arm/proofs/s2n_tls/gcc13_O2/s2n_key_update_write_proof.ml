(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_key_update_write_spec.ml: the error report    *)
(* for a NULL blob, and otherwise the calls of s2n_stuffer_init (the stuffer *)
(* in the frame is a copy of the 24 bytes of the blob, which the lemmas      *)
(* BYTES24 and FIELDS relate to its fields), s2n_stuffer_write_uint8 for the *)
(* type, s2n_stuffer_write_uint24 for the length and s2n_stuffer_write_uint8 *)
(* for the byte read from the writable data, with the theorems of the writes *)
(* specialized to the cursors 0, 1 and 4 at the calls.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_update_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_KEY_UPDATE_WRITE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_key_update_write"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the 24 bytes of a struct s2n_blob as the numbers of its fields,   *)
(* the fields of the stuffer that s2n_stuffer_init makes from them, an       *)
(* address in a window apart from the address 0 is not NULL, and the 5       *)
(* bytes of the message read one by one.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KUW_BYTES24 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,24)) s =
     val(read (memory :> bytes64 a) s) +
     2 EXP 64 *
     (val(read (memory :> bytes32(word_add a (word 8))) s) +
      2 EXP 32 *
      (val(read (memory :> bytes32(word_add a (word 12))) s) +
       2 EXP 32 * val(read (memory :> bytes64(word_add a (word 16))) s)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; DIMINDEX_32;
              ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8) /\
                          2 EXP 32 = 2 EXP (8 * 4)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `24 = 8 + 16`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `16 = 4 + 12`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `12 = 4 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_KUW_UNIQ0 = prove
 (`!n x y a b. x < n /\ y < n /\ x + n * a = y + n * b
               ==> x = y /\ a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x + n * a`; `n:num`; `a:num`; `x:num`] DIVMOD_UNIQ) THEN
  MP_TAC(SPECL [`y + n * b`; `n:num`; `b:num`; `y:num`] DIVMOD_UNIQ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `x + n * a = a * n + x /\ y + n * b = b * n + y`
    (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `a * n + x = b * n + y` MP_TAC THENL
   [UNDISCH_TAC `x + n * a = y + n * b` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_KUW_UNIQ = prove
 (`!x0 x1 x2 x3 y0 y1 y2 y3.
     x0 < 2 EXP 64 /\ y0 < 2 EXP 64 /\ x1 < 2 EXP 32 /\ y1 < 2 EXP 32 /\
     x0 + 2 EXP 64 * (x1 + 2 EXP 32 * (x2 + 2 EXP 32 * x3)) =
     y0 + 2 EXP 64 * (y1 + 2 EXP 32 * (y2 + 2 EXP 32 * y3))
     ==> x0 = y0 /\ x1 = y1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2 EXP 64`; `x0:num`; `y0:num`;
                `x1 + 2 EXP 32 * (x2 + 2 EXP 32 * x3)`;
                `y1 + 2 EXP 32 * (y2 + 2 EXP 32 * y3)`] S2N_KUW_UNIQ0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`2 EXP 32`; `x1:num`; `y1:num`;
                `x2 + 2 EXP 32 * x3`; `y2 + 2 EXP 32 * y3`]
               S2N_KUW_UNIQ0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_KUW_FIELDS = prove
 (`!(a:int64) s (bdata:int64) (bsz:int32) (ball:int32) (bw2:int64).
     read (memory :> bytes(a,24)) s =
     val bdata +
     2 EXP 64 * (val bsz + 2 EXP 32 * (val ball + 2 EXP 32 * val bw2))
     ==> read (memory :> bytes64 a) s = bdata /\
         read (memory :> bytes32(word_add a (word 8))) s = bsz`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KUW_BYTES24] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `read (memory :> bytes64 (a:int64)) s` VAL_BOUND) THEN
  MP_TAC(ISPEC `read (memory :> bytes32(word_add (a:int64) (word 8))) s`
              VAL_BOUND) THEN
  MP_TAC(ISPEC `bdata:int64` VAL_BOUND) THEN
  MP_TAC(ISPEC `bsz:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_32] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL
   [`val(read (memory :> bytes64 (a:int64)) s)`;
    `val(read (memory :> bytes32(word_add a (word 8))) s)`;
    `val(read (memory :> bytes32(word_add a (word 12))) s)`;
    `val(read (memory :> bytes64(word_add a (word 16))) s)`;
    `val(bdata:int64)`; `val(bsz:int32)`; `val(ball:int32)`;
    `val(bw2:int64)`] S2N_KUW_UNIQ) THEN
  ASM_REWRITE_TAC[VAL_EQ]);;

let S2N_KUW_NONZERO0 = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_KUW_NONZERO = prove
 (`!(sp:int64) m n i.
     nonoverlapping (word_sub sp (word m),m) (word 0,1) /\ n <= m /\ i < n
     ==> ~(word_add (word_sub sp (word n)) (word i) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (MESON[LE_EXISTS] `n <= m ==> ?d. m = n + d`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`word_sub (sp:int64) (word(n + d))`; `n + d`; `d + i`]
              S2N_KUW_NONZERO0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `x = y ==> ~(x = z) ==> ~(y = z)`) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_KUW_BYTELIST5 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,5)) s =
     CONS (read (memory :> bytes8 a) s)
          (APPEND (read (memory :> bytelist(word_add a (word 1),3)) s)
                  [read (memory :> bytes8(word_add a (word 4))) s])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `5 = SUC 4 /\ 4 = SUC 3 /\ 3 = SUC 2 /\
                          2 = SUC 1 /\ 1 = SUC 0`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT; APPEND] THEN
  REWRITE_TAC[GSYM(ARITH_RULE `1 = SUC 0`)] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The theorems of the writes at the cursor c (the write cursor and the high *)
(* water mark are both c at each of the three calls): the numbers reduced.   *)
(* ------------------------------------------------------------------------- *)

(* NUM_RED_CONV turns 2 EXP 64 into a numeral: put it back *)
let S2N_KUW_RED =
  let back = SYM(NUM_REDUCE_CONV `2 EXP 64`) in
  fun th ->
    REWRITE_RULE[back]
     (CONV_RULE(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) th);;

let S2N_KUW_W8 c =
  let wc = mk_comb(`word:num->int32`,mk_small_numeral c) in
  let th = SPECL [`stuffer:int64`; `u:byte`; `bdata:int64`; `bsize:int32`;
                  wc; wc; `fl:byte`; `pc:num`; `returnaddress:int64`;
                  `stackpointer:int64`; `tga:int64`; `mmf:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
             S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `u:byte`; `bdata:int64`; `bsize:int32`; `fl:byte`;
        `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (if c = 0
    then REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES; WORD_ADD_0; MAX; LE_0; LT] th
    else S2N_KUW_RED th);;

let S2N_KUW_W24 c =
  let wc = mk_comb(`word:num->int32`,mk_small_numeral c) in
  let th = SPECL [`stuffer:int64`; `word 1:int32`; `bdata:int64`;
                  `bsize:int32`; wc; wc; `fl:byte`; `pc:num`;
                  `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
             S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `bdata:int64`; `bsize:int32`; `fl:byte`; `pc:num`;
        `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (S2N_KUW_RED th);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the proof.                                                 *)
(* ------------------------------------------------------------------------- *)

let kuw_ex = S2N_KEY_UPDATE_WRITE_GCC13_O2_EXEC;;

let kuw_sim th = S2N_SUBROUTINE_SIM_TAC
                  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, kuw_ex, th);;

let kuw_cs = kuw_sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
and kuw_si = kuw_sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
and kuw_w80 = kuw_sim (S2N_KUW_W8 0)
and kuw_w24 = kuw_sim (S2N_KUW_W24 1)
and kuw_w84 = kuw_sim (S2N_KUW_W8 4);;

let kuw_run = S2N_RUN_TAC (kuw_ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> kuw_cs [`pc:num`; `read X30 s`] k)]);;

let kuw_blobnum =
 `val(bdata:int64) +
  2 EXP 64 * (val(bsz:int32) +
              2 EXP 32 * (val(ball:int32) + 2 EXP 32 * val(bw2:int64)))`;;

(* The fields of the stuffer made by s2n_stuffer_init from the blob *)

let kuw_fields_tac sname =
  let s = mk_var(sname,`:armstate`) in
  let th = SPECL [`word_add (word_sub stackpointer (word 80)) (word 40)
                    :int64`; s; `bdata:int64`; `bsz:int32`; `ball:int32`;
                  `bw2:int64`] S2N_KUW_FIELDS in
  MP_TAC th THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC
     (CONJUNCTS(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                th)));;

(* The byte argument of a write: the low byte of w1 *)

let kuw_wtac k tm =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`] tm) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    ALL_TAC];;

let kuw_stuffer = `read X0 s`;;
let kuw_flag =
 `read (memory :> bytes8(word_add (word_sub stackpointer (word 80))
                                   (word 76))) s`;;
let kuw_tail =
  [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;
let kuw_tail8 =
  [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let kuw_preserve =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19`;;

let kuw_start =
  MAP_EVERY X_GEN_TAC [`blob:int64`; `bdata:int64`; `bsz:int32`;
    `ball:int32`; `bw2:int64`; `rv:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `blob:int64 = word 0` THEN ASM_REWRITE_TAC[];;

(* The facts for the non-NULL blob before the simulation *)

let kuw_facts =
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(blob:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 80)) (word 40):int64 = word 0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`stackpointer:int64`; `256`; `80`; `40`]
                 S2N_KUW_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bsz:int32) < 1) /\ ~(val bsz < 4) /\
                ~(val bsz < 5) /\ 1 <= val bsz /\ 4 <= val bsz`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= val(bsz:int32)` THEN ARITH_TAC; ALL_TAC];;

(* The state after the prologue and the stuffer made over the blob *)

let kuw_init =
  kuw_preserve THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN
   (mk_eq(`read (memory :> bytes(blob:int64,24)) (s0:armstate)`,kuw_blobnum))
  ASSUME_TAC THENL [ASM_REWRITE_TAC[S2N_KUW_BYTES24]; ALL_TAC] THEN
  ARM_STEPS_TAC kuw_ex (1--11) THEN
  kuw_si [`read X0 s`; `read X1 s`; kuw_blobnum; `pc:num`; `read X30 s`;
          `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
          `ev:num`] 12 THEN
  kuw_fields_tac "s12";;

(* The type, the length and the request *)

let kuw_type =
  ARM_STEPS_TAC kuw_ex (13--16) THEN
  kuw_wtac 17 `read (W1 :> bottom_16 :> bottom_8) s = word 24:byte` THEN
  kuw_w80 ([kuw_stuffer; `word 24:byte`; `bdata:int64`; `bsz:int32`;
            kuw_flag] @ kuw_tail8) 17;;

let kuw_length =
  ARM_STEPS_TAC kuw_ex (18--21) THEN
  kuw_wtac 22 `read W1 s = word 1` THEN
  kuw_w24 ([kuw_stuffer; `bdata:int64`; `bsz:int32`; kuw_flag] @ kuw_tail) 22;;

let kuw_request =
  ARM_STEPS_TAC kuw_ex [23] THEN
  ARM_STEPS_TAC kuw_ex [24] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC kuw_ex (25--27) THEN
  kuw_wtac 28 `read (W1 :> bottom_16 :> bottom_8) s = rv` THEN
  kuw_w84 ([kuw_stuffer; `rv:byte`; `bdata:int64`; `bsz:int32`; kuw_flag] @
           kuw_tail8) 28;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_UPDATE_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEY_UPDATE_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  kuw_start THENL
   [(* A NULL blob: the error report *)
    STRIP_TAC THEN kuw_preserve THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN kuw_run THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  kuw_facts THEN kuw_init THEN kuw_type THEN kuw_length THEN kuw_request THEN
  ARM_STEPS_TAC kuw_ex (29--32) THEN
  S2N_FINAL_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_KUW_BYTELIST5] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[tls_handshake; tls_vector; LENGTH; ARITH_RULE `SUC 0 = 1`];
    CONV_TAC WORD_RULE]);;
