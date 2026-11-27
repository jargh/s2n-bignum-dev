(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_psk_key_exchange_modes_recv_spec.ml: the      *)
(* paths for a NULL conn (error report), a NULL extension and no byte (the   *)
(* errors of s2n_stuffer_read_uint8), a vector longer than the bytes left or *)
(* empty (ignored), and the loop over the modes, proved with                 *)
(* ENSURES_WHILE_UP_TAC for k iterations: k = j + 1 if the first psk_dhe_ke  *)
(* is the mode j, and k = n (all the modes) if there is none. The cases are  *)
(* split before the simulation, with the conditions of the branches as       *)
(* assumptions in the forms that the simulation produces.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_key_exchange_modes_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_psk_key_exchange_modes_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: byte lists in memory, zero extensions of bytes, comparisons, the  *)
(* buffers in the frame (not NULL) and the read cursor.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEM_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_PKEM_SPLIT3 = prove
 (`!(l:A list) k m.
     k + m <= LENGTH l
     ==> l = APPEND (SUB_LIST(0,k) l)
                    (APPEND (SUB_LIST(k,m) l)
                            (SUB_LIST(k + m,LENGTH l - (k + m)) l))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUB_LIST_LENGTH] THEN
  SUBGOAL_THEN `LENGTH(l:A list) = k + (m + (LENGTH l - (k + m)))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES]);;

let S2N_PKEM_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_PKEM_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_PKEM_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_PKEM_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l1 = SUB_LIST(0,k) (l:byte list)` THEN
  ABBREV_TAC `l2 = SUB_LIST(k,m) (l:byte list)` THEN
  ABBREV_TAC `l3 = SUB_LIST(k + m,n - (k + m)) (l:byte list)` THEN
  SUBGOAL_THEN
   `LENGTH(l1:byte list) = k /\ LENGTH(l2:byte list) = m /\
    LENGTH(l3:byte list) = n - (k + m)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "l2"; "l3"] THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (a,n)) s = (l:byte list)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `n = LENGTH(l1:byte list) + LENGTH(APPEND l2 (l3:byte list))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_PKEM_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_PKEM_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_PKEM_READ8 = prove
 (`!(a:int64) m l k s.
     read (memory :> bytelist(a,m)) s = l /\ k < m
     ==> read (memory :> bytes8(word_add a (word k))) s = EL k l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `m:num`; `l:byte list`; `k:num`; `1`;
                `s:armstate`] S2N_PKEM_BYTELIST_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_PKEM_BYTELIST_LENGTH) THEN
  ASM_REWRITE_TAC[SUB_LIST_1] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[num_of_bytelist; MULT_CLAUSES; ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[WORD_VAL]);;

let S2N_PKEM_ZX8 = prove
 (`!b:byte. word_zx(word_zx(word_zx b:int32):int64):int32 = word_zx b /\
            word_zx(word_zx b:int32):int64 = word_zx b /\
            word_zx(word_zx b:int64):int32 = word_zx b`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64; GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 32`;
           ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 64`]);;

let S2N_PKEM_VAL_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 32`;
           ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 64`]);;

let S2N_PKEM_ONE = prove
 (`!b:byte. val(word_sub (word_zx b:int32) (word 1)) = 0 <=> b = word 1`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; S2N_PKEM_VAL_ZX8; VAL_WORD; DIMINDEX_32;
              DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PKEM_ZERO = prove
 (`!b:byte. (word_zx b:int32 = word 0 <=> b = word 0) /\
            (val(word_zx b:int32) = 0 <=> b = word 0) /\
            (val(word_zx b:int64) = 0 <=> b = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; S2N_PKEM_VAL_ZX8; VAL_WORD_0]);;

let S2N_PKEM_HI_LEMMA = S2N_WORD_HI_LEMMA;;

let S2N_PKEM_BUF_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 144))
              ==> ~(word_add sp (word 142) = word 0) /\
                  ~(word_add sp (word 143) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 144):int64)` THENL
   [SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 144) =
                          word_add (word_add sp (word 142)) (word 2)`);
    SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 144) =
                          word_add (word_add sp (word 143)) (word 1)`)] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_PKEM_CURSOR = prove
 (`!(rc:int32) (wc:int32) k.
     val rc + k <= val wc
     ==> word(val wc - (val wc - val rc - k)):int32 = word(val rc + k)`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_PKEM_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_PKEM_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_PKEM_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_PKEM_EL_TL = prove
 (`!(l:A list) i. EL (1 + i) l = EL i (TL l)`,
  REWRITE_TAC[ARITH_RULE `1 + i = SUC i`; EL]);;

let S2N_PKEM_VAL_WORD64 = prove
 (`!i. i < 256 ==> val(word i:int64) = i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `i < 256` THEN ARITH_TAC);;

let S2N_PKEM_SUB_EQ0 = prove
 (`!(b:byte) i. i < 256
                ==> (val(word_sub (word_zx b:int64) (word i)) = 0 <=>
                     val b = i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; S2N_PKEM_VAL_ZX8] THEN
  ASM_SIMP_TAC[S2N_PKEM_VAL_WORD64]);;

let S2N_PKEM_DECODE = prove
 (`!l. ~(l = [])
       ==> s2n_get_psk_ke_modes_gcc13_O2 l =
           if LENGTH(TL l) < val(HD l) then SOME(F,TL l)
           else s2n_psk_ke_scan_gcc13_O2 (val(HD l)) (TL l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; TL; s2n_get_psk_ke_modes_gcc13_O2;
              tls_get_u8; tls_bind]);;

(* ------------------------------------------------------------------------- *)
(* The simulation: s2n_stuffer_read_uint8 for the length (with generic       *)
(* arguments when the stuffer may be NULL or empty, and the first byte of l  *)
(* otherwise) and for the mode i (the byte i + 1 of l, at the cursor         *)
(* rc + 1 + i).                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEM_R8 = S2N_SUBROUTINE_SIM_TAC
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
   S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_EXEC,
   S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_PKEM_CS = S2N_CALCULATE_STACKTRACE_TAC
  S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_EXEC;;

let S2N_PKEM_RUN_TAC args = S2N_RUN_TAC
  (S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_PKEM_CS [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint8", (fun k -> S2N_PKEM_R8 args k)]);;

let S2N_PKEM_RUN0_TAC = S2N_PKEM_RUN_TAC
   [`extension:int64`; `read X1 s`; `read (memory :> bytes64 extension) s`;
    `read (memory :> bytes32(word_add extension (word 8))) s`;
    `read (memory :> bytes32(word_add extension (word 24))) s`;
    `read (memory :> bytes32(word_add extension (word 28))) s`;
    `read (memory :> bytes8(word_add (read (memory :> bytes64 extension) s)
       (word(val(read (memory :> bytes32(word_add extension (word 24)))
                      s))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_PKEM_ARGS1 =
   [`extension:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `HD(l:byte list)`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_PKEM_RUN1_TAC = S2N_PKEM_RUN_TAC S2N_PKEM_ARGS1;;

let S2N_PKEM_ARGS_LOOP =
   [`extension:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
    `word(val(rc:int32) + 1 + i):int32`; `wc:int32`;
    `EL i (TL(l:byte list))`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_PKEM_PRESERVED_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22`;;

let S2N_PKEM_START_TAC = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* The first byte of l at s0                                                 *)

let S2N_PKEM_READ_FIRST_TAC =
  SUBGOAL_THEN `read (memory :> bytes8(word_add bdata (word(val(rc:int32)))))
                     s0 = HD(l:byte list)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                  `val(wc:int32) - val(rc:int32)`; `l:byte list`; `0`;
                  `s0:armstate`] S2N_PKEM_READ8) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; EL] THEN DISCH_THEN MATCH_MP_TAC THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The loop: the invariant at the head (pc + 0x461b0, before reading the     *)
(* mode i) and at the test (pc + 0x46198, after reading it): the frame with  *)
(* the saved registers (the stack pointer is rebased by 144), the count i in *)
(* x19, the length n at sp + 62, the last mode read at sp + 63 and the read  *)
(* cursor after the length and i modes. ENTRY, BODY and BACK are the         *)
(* segments of ENSURES_WHILE_UP_TAC; noone is the fact that the modes before *)
(* the last iteration are not psk_dhe_ke.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_pkem_inv = `\i s.
  read SP s = word_add stackpointer (word 80) /\
  read X19 s = word i /\ read X20 s = extension /\
  read X21 s = word_add stackpointer (word 143) /\ read X22 s = conn /\
  read (memory :> bytes64(word_add stackpointer (word 80))) s = x29_init /\
  read (memory :> bytes64(word_add stackpointer (word 88))) s =
  returnaddress /\
  read (memory :> bytes64(word_add stackpointer (word 96))) s = x19_init /\
  read (memory :> bytes64(word_add stackpointer (word 104))) s = x20_init /\
  read (memory :> bytes64(word_add stackpointer (word 112))) s = x21_init /\
  read (memory :> bytes64(word_add stackpointer (word 120))) s = x22_init /\
  read (memory :> bytes8(word_add stackpointer (word 142))) s = HD l /\
  (0 < i ==> read (memory :> bytes8(word_add stackpointer (word 143))) s =
             EL (i - 1) (TL l)) /\
  read (memory :> bytes64 extension) s = bdata /\
  read (memory :> bytes32(word_add extension (word 8))) s = bsize /\
  read (memory :> bytes32(word_add extension (word 24))) s =
  word(val(rc:int32) + 1 + i) /\
  read (memory :> bytes32(word_add extension (word 28))) s = wc /\
  read (memory :> bytelist(word_add bdata (word(val rc)),val wc - val rc)) s =
  l /\
  read (memory :> bytes32(word_add conn
         (word s2n_connection__psk_params__psk_ke_mode))) s = mode /\
  read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
  read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
  read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
  word 0 /\
  read (memory :> bytes(ea,el)) s = ev`;;

let S2N_PKEM_ENTRY_TAC =
  let ex = S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_EXEC in
  S2N_PKEM_START_TAC THEN S2N_PKEM_READ_FIRST_TAC THEN
  ARM_STEPS_TAC ex (1--11) THEN S2N_PKEM_R8 S2N_PKEM_ARGS1 12 THEN
  ARM_STEPS_TAC ex (13--18) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PKEM_ZX8; S2N_WORD_HI_LEMMA;
             S2N_PKEM_VAL_ZX8] THEN
  ARM_STEPS_TAC ex (19--21) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PKEM_VAL_ZX8] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD_CLAUSES; WORD_ADD; WORD_VAL; WORD_ADD_0];;

let S2N_PKEM_BODY_TAC =
  let ex = S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_EXEC in
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(rc:int32) + 1 + i < val(wc:int32)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(val(rc:int32) + 1 + i):int32) = val rc + 1 + i`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < (val(rc:int32) + 1 + i) + 1) /\
                val(rc:int32) + 1 + i <= val(wc:int32)` STRIP_ASSUME_TAC
  THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `read (memory :> bytes8(word_add bdata
                  (word(val(rc:int32) + 1 + i)))) s0 = EL i (TL(l:byte list))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                  `val(wc:int32) - val(rc:int32)`; `l:byte list`; `1 + i`;
                  `s0:armstate`] S2N_PKEM_READ8) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; S2N_PKEM_EL_TL] THEN
    DISCH_THEN MATCH_MP_TAC THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--5) THEN S2N_PKEM_R8 S2N_PKEM_ARGS_LOOP 6 THEN
  ARM_STEPS_TAC ex [7] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD]; REWRITE_TAC[ADD_SUB];
    REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC];;

let S2N_PKEM_BACK_TAC noone =
  let ex = S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_EXEC in
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(EL (i - 1) (TL(l:byte list)) = word 1)` ASSUME_TAC THENL
   [UNDISCH_TAC noone THEN
    DISCH_THEN(MP_TAC o SPEC `i - 1`) THEN ANTS_TAC THENL
     [S2N_VAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word i:int64) <= n /\
                ~(val(word_sub (word_zx(HD(l:byte list)):int64) (word i)) =
                  0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `i < 256` ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_PKEM_VAL_WORD64; S2N_PKEM_SUB_EQ0] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  UNDISCH_TAC `0 < i` THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ARM_STEPS_TAC ex (1--3) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PKEM_ZX8; S2N_PKEM_ONE] THEN
  ARM_STEPS_TAC ex (4--6) THEN
  S2N_PC_TAC[S2N_PKEM_ZX8; S2N_WORD_HI_LEMMA; S2N_PKEM_VAL_ZX8] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof. The NULL conn and extension and the empty l are paths of       *)
(* S2N_RUN_TAC; then, with n the length read, the vector larger than the     *)
(* bytes left (A), empty (B), and the loop, for the first psk_dhe_ke at j    *)
(* (k = j + 1 iterations) or none (k = n). The postcondition is reduced with *)
(* the decoder's value first in each case.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_EXEC in
  let run0 = S2N_PKEM_RUN0_TAC and run1 = S2N_PKEM_RUN1_TAC
  and preserved = S2N_PKEM_PRESERVED_TAC and start = S2N_PKEM_START_TAC in
  let hi_tac = S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PKEM_ZX8; S2N_WORD_HI_LEMMA;
                          S2N_PKEM_VAL_ZX8; LT] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `mode:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN MP_TAC rest) THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_PKEM_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN preserved THEN start THEN run0 THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `extension:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL extension: the error of s2n_stuffer_read_uint8 *)
    STRIP_TAC THEN S2N_PKEM_VALS_TAC THEN preserved THEN start THEN run0 THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN S2N_PKEM_VALS_TAC THEN preserved THEN
  S2N_PKEM_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_PKEM_BYTELIST_LENGTH)) THEN
  ASM_CASES_TAC `l:byte list = []` THENL
   [(* No byte: the error of s2n_stuffer_read_uint8 *)
    ASM_REWRITE_TAC[S2N_GET_PSK_KE_MODES_GCC13_O2_NONE] THEN
    SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 1` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)` THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    start THEN run0 THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The length n of the vector, read by s2n_stuffer_read_uint8 *)
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 1) /\
                val(rc:int32) + 1 <= val(wc:int32)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l:byte list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_PKEM_DECODE] THEN
  ABBREV_TAC `n = val(HD(l:byte list))` THEN
  SUBGOAL_THEN `n < 256` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MP_TAC(ISPEC `HD(l:byte list)` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(TL(l:byte list)) = val(wc:int32) - val(rc:int32) - 1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LENGTH_TL]; ALL_TAC] THEN
  SUBGOAL_THEN `word(val(wc:int32) - (val wc - val(rc:int32) - 1)):int32 =
                word_add rc (word 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_PKEM_CURSOR; WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_sub wc (word_add rc (word 1)):int32) =
    val(wc:int32) - val(rc:int32) - 1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word_add rc (word 1):int32) = val rc + 1` ASSUME_TAC
    THENL
     [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
      MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) - 1 < n` THENL
   [(* A: a vector longer than the bytes left, ignored *)
    SUBGOAL_THEN `val(word_sub wc (word_add rc (word 1)):int32) < n`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
     `val(word_sub wc (word_add rc (word 1)):int32) =
      val(wc:int32) - val(rc:int32) - 1`)) THEN
    ASM_REWRITE_TAC[option_DISTINCT; S2N_PKEM_UNWIND] THEN
    start THEN S2N_PKEM_READ_FIRST_TAC THEN run1 THEN hi_tac THEN run1 THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub wc (word_add rc (word 1)):int32) < n)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
   `val(word_sub wc (word_add rc (word 1)):int32) =
    val(wc:int32) - val(rc:int32) - 1`)) THEN
  ASM_CASES_TAC `n = 0` THENL
   [(* B: an empty vector, ignored *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[s2n_psk_ke_scan_gcc13_O2; option_DISTINCT;
                    S2N_PKEM_UNWIND; LT] THEN
    start THEN S2N_PKEM_READ_FIRST_TAC THEN run1 THEN hi_tac THEN run1 THEN
    S2N_PC_TAC[S2N_PKEM_ZERO; S2N_PKEM_ZX8; S2N_PKEM_VAL_ZX8] THEN
    run1 THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The loop over the modes *)
  SUBGOAL_THEN `~(val(wc:int32) - val(rc:int32) - 1 < n) /\ n <= 255 /\
                0 < n`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `?j. j < n /\ EL j (TL(l:byte list)) = word 1` THENL
   [(* The first psk_dhe_ke at j: j + 1 iterations *)
    FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[num_WOP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!i. i < j ==> ~(EL i (TL(l:byte list)) = word 1)`
    ASSUME_TAC THENL [ASM_MESON_TAC[LT_TRANS]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `n:num`)) (concl th))) THEN
    MP_TAC(SPECL [`n:num`; `j:num`; `TL(l:byte list)`]
      S2N_PSK_KE_SCAN_EL_FOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[option_DISTINCT; S2N_PKEM_UNWIND; LENGTH_SUB_LIST] THEN
    SUBGOAL_THEN
     `word(val(wc:int32) - MIN (val wc - val(rc:int32) - 1 - (j + 1))
                               (val wc - val rc - 1 - (j + 1))):int32 =
      word(val rc + 1 + (j + 1))` SUBST1_TAC THENL
     [REWRITE_TAC[MIN; LE_REFL] THEN AP_TERM_TAC THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_WHILE_UP_TAC `j + 1` `pc + 0x461b0` `pc + 0x46198` s2n_pkem_inv
    THEN REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      S2N_PKEM_ENTRY_TAC;
      S2N_PKEM_BODY_TAC;
      S2N_PKEM_BACK_TAC `!i. i < j ==> ~(EL i (TL(l:byte list)) = word 1)`;
      (* The exit at psk_dhe_ke, and the mode recorded *)
      ENSURES_INIT_TAC "s0" THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB; ARITH_RULE `0 < j + 1`]) THEN
      ARM_STEPS_TAC ex (1--3) THEN
      S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PKEM_ZX8; S2N_PKEM_ONE] THEN
      ARM_STEPS_TAC ex (4--10) THEN S2N_FINAL_TAC];
    ALL_TAC] THEN
  (* No psk_dhe_ke: n iterations *)
  SUBGOAL_THEN `!i. i < n ==> ~(EL i (TL(l:byte list)) = word 1)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_neg(concl th) && is_exists(dest_neg(concl th)))) THEN
  MP_TAC(SPECL [`n:num`; `TL(l:byte list)`] S2N_PSK_KE_SCAN_EL_NOT_FOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [S2N_VAL_ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[option_DISTINCT; S2N_PKEM_UNWIND; LENGTH_SUB_LIST] THEN
  SUBGOAL_THEN
   `word(val(wc:int32) - MIN (val wc - val(rc:int32) - 1 - n)
                             (val wc - val rc - 1 - n)):int32 =
    word(val rc + 1 + n)` SUBST1_TAC THENL
   [REWRITE_TAC[MIN; LE_REFL] THEN AP_TERM_TAC THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `n:num` `pc + 0x461b0` `pc + 0x46198` s2n_pkem_inv THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_PKEM_ENTRY_TAC;
    S2N_PKEM_BODY_TAC;
    S2N_PKEM_BACK_TAC `!i. i < n ==> ~(EL i (TL(l:byte list)) = word 1)`;
    ALL_TAC] THEN
  (* The exit after the n modes *)
  SUBGOAL_THEN `~(EL (n - 1) (TL(l:byte list)) = word 1) /\
                val(word n:int64) <= n /\
                val(word_sub (word_zx(HD(l:byte list)):int64) (word n)) = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_PKEM_VAL_WORD64; S2N_PKEM_SUB_EQ0; LE_REFL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  UNDISCH_TAC `0 < n` THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ARM_STEPS_TAC ex (1--3) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PKEM_ZX8; S2N_PKEM_ONE] THEN
  ARM_STEPS_TAC ex (4--6) THEN
  S2N_PC_TAC[S2N_PKEM_ZX8; S2N_WORD_HI_LEMMA; S2N_PKEM_VAL_ZX8] THEN
  ARM_STEPS_TAC ex (7--11) THEN S2N_FINAL_TAC);;
