(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_protocol_preferences_read_spec.ml: the paths  *)
(* for a NULL stuffer or blob (error reports), no byte (the error of         *)
(* s2n_stuffer_read_uint8), a length of 0 (error report), a length larger    *)
(* than the bytes left (s2n_stuffer_raw_read fails; an error report that     *)
(* joins another one), and the name taken (s2n_stuffer_raw_read and          *)
(* s2n_blob_init). The cases are split before the simulation by the          *)
(* conditions of the decoder (S2N_PPR_TLS_GET_PROTOCOL_NAME_CASES), with the *)
(* conditions of the branches as assumptions in the forms of the simulation. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_protocol_preferences_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_protocol_preferences_read"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: byte lists in memory (their length, first byte and sublists), the *)
(* zero extensions of the length byte, the buffer of the length in the frame *)
(* (not NULL), and the read cursors.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PPR_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_PPR_READ8 = prove
 (`!(a:int64) m l s.
     read (memory :> bytelist(a,m)) s = l /\ 0 < m
     ==> read (memory :> bytes8 a) s = HD l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?h t. l = CONS (h:byte) t` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `l:byte list` list_CASES) THEN STRIP_TAC THEN
    ASM_MESON_TAC[LENGTH; LT_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[HD] THEN
  REWRITE_TAC[GSYM VAL_EQ; GSYM READ_MEMORY_BYTES_BYTES8] THEN
  SUBGOAL_THEN `read (memory :> bytes(a:int64,1)) s =
                read (memory :> bytes(a,m)) s MOD 2 EXP (8 * 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[num_of_bytelist]] THEN
  REWRITE_TAC[MULT_CLAUSES; EXP_1; ARITH_RULE `2 EXP 8 = 256`] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_PPR_SPLIT3 = prove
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

let S2N_PPR_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_PPR_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_PPR_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_PPR_SPLIT3) THEN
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
  REWRITE_TAC[S2N_PPR_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_PPR_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_PPR_ZX8 = prove
 (`!b:byte. word_zx(word_zx(word_zx b:int32):int64):int32 = word_zx b /\
            word_zx(word_zx b:int32):int64 = word_zx b /\
            word_zx(word_zx b:int64):int32 = word_zx b /\
            val(word_zx b:int32) = val b /\
            (word_zx b:int32 = word 0 <=> b = word 0) /\
            (val(word_zx b:int64) = 0 <=> b = word 0)`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
  SUBGOAL_THEN `val(word_zx b:int32) = val(b:byte) /\
                val(word_zx b:int64) = val b /\
                val(word_zx(word_zx b:int32):int64) = val b /\
                val(word_zx(word_zx b:int64):int32) = val b`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
    MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    SIMP_TAC[MOD_LT; ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 32`;
             ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 64`];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[VAL_WORD_0]);;

let S2N_PPR_BUF_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 128))
              ==> ~(word_add sp (word 127) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 128):int64)` THEN
  SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 128) =
                        word_add (word_add sp (word 127)) (word 1)`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_PPR_VAL_ADD1 = prove
 (`!(rc:int32) (wc:int32).
     val rc + 1 <= val wc ==> val(word_add rc (word 1)) = val rc + 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_PPR_PTR = prove
 (`!(bdata:int64) k m.
     ~(bdata = word 0) /\ val bdata + m < 2 EXP 64 /\ k <= m
     ==> ~(word_add bdata (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add bdata (word k):int64) = val bdata + k`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
  UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC);;

let S2N_PPR_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_PPR_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The simulation: S2N_RUN_TAC with the callees (their arguments: the byte   *)
(* at the read cursor for s2n_stuffer_read_uint8, the length as a 32-bit     *)
(* value in W1 or W2 for s2n_stuffer_raw_read and s2n_blob_init).            *)
(* ------------------------------------------------------------------------- *)

let S2N_PPR_RUN_TAC =
  let ex = S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and r8 = sim S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rr = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bi = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let r8_args =
   [`stuffer:int64`; `read X1 s`; `read (memory :> bytes64 stuffer) s`;
    `read (memory :> bytes32(word_add stuffer (word 8))) s`;
    `read (memory :> bytes32(word_add stuffer (word 24))) s`;
    `read (memory :> bytes32(word_add stuffer (word 28))) s`;
    `read (memory :> bytes8(word_add (read (memory :> bytes64 stuffer) s)
       (word(val(read (memory :> bytes32(word_add stuffer (word 24)))
                      s))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and rr_args =
   [`stuffer:int64`; `word_zx(HD(l:byte list)):int32`; `bdata:int64`;
    `word_add rc (word 1):int32`; `wc:int32`; `fl:byte`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and bi_args =
   [`blob:int64`; `read X1 s`; `word_zx(HD(l:byte list)):int32`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let cur_state (asl,w) = rand w in
  let wreg_tac r =
    W(fun (asl,w) ->
      let s = cur_state (asl,w) in
      SUBGOAL_THEN (subst [s,`s:armstate`; r,`W1:(armstate,int32)component`]
                     `read W1 s = word_zx(HD(l:byte list))`)
      ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[S2N_PPR_ZX8];
        ALL_TAC]) in
  let subs =
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint8", (fun k -> r8 r8_args k);
    layout "s2n_stuffer_raw_read", (fun k -> wreg_tac `W1` THEN rr rr_args k);
    layout "s2n_blob_init", (fun k -> wreg_tac `W2` THEN bi bi_args k)] in
  S2N_RUN_TAC (ex,subs);;

let S2N_PPR_PRESERVED_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20`;;

let S2N_PPR_START_TAC = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_PPR_ZX_TAC =
  let ths = CONJUNCTS(SPEC_ALL S2N_PPR_ZX8) in
  RULE_ASSUM_TAC(REWRITE_RULE[el 0 ths; el 1 ths; el 2 ths]);;

(* The facts ~(val p = 0) for the pointers p not NULL, for the CBZs.         *)

let S2N_PPR_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_PPR_RUN_TAC
  and preserved = S2N_PPR_PRESERVED_TAC
  and start = S2N_PPR_START_TAC
  and zx = S2N_PPR_ZX_TAC
  and vals = S2N_PPR_VALS_TAC in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `blob:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`; `l:byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 128 THEN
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
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer *)
    STRIP_TAC THEN preserved THEN start THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `blob:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL blob *)
    STRIP_TAC THEN vals THEN preserved THEN start THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN vals THEN preserved THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_IMP_LE o check (fun th ->
    concl th = `val(bdata:int64) + val(bsize:int32) < 2 EXP 64`)) THEN
  S2N_PPR_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_PPR_BYTELIST_LENGTH)) THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_PPR_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_PPR_TLS_GET_PROTOCOL_NAME_CASES] THEN
  ASM_CASES_TAC `l:byte list = []` THEN ASM_REWRITE_TAC[] THENL
   [(* No byte: s2n_stuffer_read_uint8 fails *)
    SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 1` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)` THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    start THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 1) /\
                val(rc:int32) + 1 <= val(wc:int32)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l:byte list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* The length n of the name, read by s2n_stuffer_read_uint8 *)
  ABBREV_TAC `n = val(HD(l:byte list))` THEN
  SUBGOAL_THEN `n < 256` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MP_TAC(ISPEC `HD(l:byte list)` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;
    ALL_TAC] THEN
  let read_n =
    start THEN
    SUBGOAL_THEN `read (memory :> bytes8(word_add bdata
                    (word(val(rc:int32))))) s0 = HD(l:byte list)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PPR_READ8 THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    run THEN zx in
  ASM_CASES_TAC `HD(l:byte list) = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A length of 0 *)
    read_n THEN S2N_PC_TAC[S2N_PPR_ZX8] THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add rc (word 1):int32) = val rc + 1` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PPR_VAL_ADD1 THEN EXISTS_TAC `wc:int32` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add rc (word 1):int32) <= val(wc:int32)` ASSUME_TAC
  THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 1 + n` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Fewer bytes than n: s2n_stuffer_raw_read fails *)
    SUBGOAL_THEN
     `val(wc:int32) < val(word_add rc (word 1):int32) +
                      val(word_zx(HD(l:byte list)):int32)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[S2N_PPR_ZX8] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `val(word_add rc (word 1):int32) = val rc + 1`)) THEN
    read_n THEN S2N_PC_TAC[S2N_PPR_ZX8] THEN run THEN
    S2N_PC_TAC[] THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The name taken, and the blob set *)
  SUBGOAL_THEN
   `~(val(wc:int32) < val(word_add rc (word 1):int32) +
                      val(word_zx(HD(l:byte list)):int32))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_PPR_ZX8] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add bdata (word(val(rc:int32) + 1)):int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PPR_PTR THEN EXISTS_TAC `val(bsize:int32)` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(word_add bdata (word(val(word_add rc (word 1):int32))):int64 =
      word 0) /\
    ~(val(word_add bdata (word(val(word_add rc (word 1):int32))):int64) =
      0) /\
    ~(val(word_add bdata (word(val(rc:int32) + 1)):int64) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH(SUB_LIST(1,n) (l:byte list)) = n /\
    word(val(wc:int32) -
         LENGTH(SUB_LIST(1 + n,val wc - val(rc:int32) - (1 + n)) l)):int32 =
    word_add (word_add rc (word 1)) (word_zx(HD l))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_ADD; DIMINDEX_32] THEN
    ASM_REWRITE_TAC[S2N_PPR_ZX8] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN CONV_TAC MOD_DOWN_CONV THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[S2N_PPR_UNWIND; option_DISTINCT] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `val(word_add rc (word 1):int32) = val rc + 1`)) THEN
  start THEN
  SUBGOAL_THEN `read (memory :> bytes8(word_add bdata
                  (word(val(rc:int32))))) s0 = HD(l:byte list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PPR_READ8 THEN
    EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add bdata (word(val(rc:int32) + 1)),n))
         s0 = SUB_LIST(1,n) (l:byte list)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(rc + 1)) =
                           word_add (word_add bdata (word rc)) (word 1)`] THEN
    MATCH_MP_TAC S2N_PPR_BYTELIST_SUB THEN
    EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  run THEN zx THEN S2N_PC_TAC[S2N_PPR_ZX8] THEN run THEN
  S2N_PC_TAC[] THEN run THEN S2N_FINAL_TAC THEN
  SUBGOAL_THEN `val(word_add rc (word 1):int32) = val rc + 1`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC S2N_PPR_VAL_ADD1 THEN EXISTS_TAC `wc:int32` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[word_zx] THEN ASM_REWRITE_TAC[]);;
