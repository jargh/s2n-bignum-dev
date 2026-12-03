(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_max_frag_len_recv_spec.ml: the paths   *)
(* for a configuration that does not accept the extension (nothing read),    *)
(* no byte (the error of s2n_stuffer_read_uint8), a byte above 4 (ignored)   *)
(* and the codes 0 to 4, split into their values, for which the entry of     *)
(* the table is loaded through the GOT slot and                              *)
(* s2n_connection_set_max_fragment_length is called with it. The             *)
(* postcondition is reduced first with the decoder's value in each case.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_max_frag_len_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_max_frag_len_recv"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the length of a byte list in memory and its first byte, the       *)
(* condition HI after CMP with 4, the buffer of the byte in the frame (not   *)
(* NULL), the read cursor after the byte, the decoder on a non-empty list,   *)
(* the entries of the table and the address of an entry.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CMFL_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CMFL_READ8 = prove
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

let S2N_CMFL_HI4 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 4:int32`] S2N_WORD_HI_LEMMA));;

let S2N_CMFL_ZX8 = prove
 (`!b:byte. word_zx(word_zx(word_zx b:int32):int64):int32 = word_zx b /\
            word_zx(word_zx b:int32):int64 = word_zx b /\
            val(word_zx b:int32) = val b /\
            val(word_zx b:int64) = val b`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64; GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 32`;
           ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 64`]);;

let S2N_CMFL_BUF_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 128))
              ==> ~(word_add sp (word 127) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 128):int64)` THEN
  SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 128) =
                        word_add (word_add sp (word 127)) (word 1)`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_CMFL_CURSOR1 = prove
 (`!(l:byte list) (rc:int32) (wc:int32).
     LENGTH l = val wc - val rc /\ val rc + 1 <= val wc
     ==> word(val wc - LENGTH(TL l)):int32 = word_add rc (word 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l:byte list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LENGTH_TL] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_CMFL_SOME = prove
 (`!l. ~(l = [])
       ==> s2n_get_mfl_gcc13_O2 l =
           SOME((if val(HD l) <= 4 then SOME(HD l) else NONE),TL l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_get_mfl_gcc13_O2; tls_get_u8; NOT_CONS_NIL; HD; TL;
              tls_bind]);;

let S2N_CMFL_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CMFL_UNWIND1 = prove
 (`!P (a:A). (!x. SOME a = SOME x ==> P x) <=> P a`,
  REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_CMFL_TABLE_EL = prove
 (`EL 0 s2n_mfl_code_to_length_gcc13_O2 = 8087 /\
   EL 1 s2n_mfl_code_to_length_gcc13_O2 = 512 /\
   EL 2 s2n_mfl_code_to_length_gcc13_O2 = 1024 /\
   EL 3 s2n_mfl_code_to_length_gcc13_O2 = 2048 /\
   EL 4 s2n_mfl_code_to_length_gcc13_O2 = 4096`,
  REWRITE_TAC[s2n_mfl_code_to_length_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC EL_CONV)));;

let S2N_CMFL_ADDR = prove
 (`!pc a b. word(pc + a + b):int64 = word_add (word(pc + a)) (word b)`,
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_CMFL_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_CMFL_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The codes k from 0 to 4. SM_THM: the theorem of                           *)
(* s2n_connection_set_max_fragment_length for the code k and the length t    *)
(* of the table (the smaller of t and t is t). TABLEK: the entry k of the    *)
(* table, from the precondition, at the address that the load computes (and  *)
(* in the form of the precondition). W1: the 16-bit argument of the call.    *)
(* ------------------------------------------------------------------------- *)

let S2N_CMFL_SM_THM k =
  let t = el k [8087; 512; 1024; 2048; 4096] in
  let kt = mk_small_numeral k and tt = mk_small_numeral t in
  let wk = mk_comb(`word:num->byte`,kt)
  and wt = mk_comb(`word:num->int16`,tt) in
  let vk = prove(mk_eq(mk_comb(`val:byte->num`,wk),kt),
                 REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
                 CONV_TAC NUM_REDUCE_CONV)
  and vt = prove(mk_eq(mk_comb(`val:int16->num`,wt),tt),
                 REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
                 CONV_TAC NUM_REDUCE_CONV)
  and eq0 = WORD_REDUCE_CONV (mk_eq(wk,`word 0:byte`))
  and lt4 = NUM_REDUCE_CONV (mk_binop `(<):num->num->bool` `4` kt)
  and mn = prove(mk_eq(mk_binop `MIN` tt tt,tt),
                 REWRITE_TAC[MIN; LE_REFL]) in
  REWRITE_RULE[vk; vt; eq0; lt4; mn; S2N_CMFL_TABLE_EL]
   (SPECL [`conn:int64`; wt; wk]
    S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_CMFL_TABLEK_TAC k =
  let kt = mk_small_numeral k in
  W(fun (asl,w) ->
    let s = rand w in
    let th = snd(find (fun (_,th) -> let c = concl th in
               is_forall c && can (find_term ((=) s)) c &&
               can (find_term ((=) `s2n_mfl_code_to_length_gcc13_O2`)) c)
             asl) in
    let th' = REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
                (REWRITE_RULE[S2N_CMFL_TABLE_EL] (SPEC kt th))) in
    let th'' = REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
                (REWRITE_RULE[S2N_CMFL_ADDR; S2N_CMFL_TABLE_EL]
                  (SPEC kt th))) in
    ASSUME_TAC th' THEN ASSUME_TAC th'');;

let S2N_CMFL_W1_TAC tt =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (subst [s,`s:armstate`; tt,`t:num`]
                   `read (W1 :> bottom_16) s = word t`) ASSUME_TAC THENL
     [REWRITE_TAC[READ_COMPONENT_COMPOSE; WREG_EXPAND_CLAUSES;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let r8 = sim S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let r8_args b =
   [`extension:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; b;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and sm_args =
   [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] in
  (* The run, with the byte b read, and the code k (if any) recorded       *)
  let run b k =
    let subs =
      [layout "s2n_stuffer_read_uint8", (fun n -> r8 (r8_args b) n)] @
      (if k < 0 then [] else
       let tt = mk_small_numeral(el k [8087; 512; 1024; 2048; 4096]) in
       let sm = sim (S2N_CMFL_SM_THM k) in
       [layout "s2n_connection_set_max_fragment_length",
        (fun n -> S2N_CMFL_W1_TAC tt THEN sm sm_args n)]) in
    S2N_RUN_TAC (ex, subs) in
  let runs b k =
    run b k THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN run b k
  and start = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and read8 v =
    SUBGOAL_THEN
     (subst [v,`v:byte`]
       `read (memory :> bytes8(word_add bdata (word(val(rc:int32))))) s0 =
        v`)
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`word_add bdata (word(val(rc:int32))):int64`;
                     `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                     `s0:armstate`] S2N_CMFL_READ8) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] in
  let ktac k =
    let wk = mk_comb(`word:num->byte`,mk_small_numeral k) in
    let hd_eq = mk_eq(`HD(l:byte list)`,wk) in
    FIRST_ASSUM(fun th -> if concl th = hd_eq then REWRITE_TAC[th]
                          else NO_TAC) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[option_DISTINCT; S2N_CMFL_UNWIND1] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[S2N_CMFL_TABLE_EL] THEN
    start THEN read8 wk THEN S2N_CMFL_TABLEK_TAC k THEN
    runs wk k THEN S2N_FINAL_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `config:int64`;
    `cw:int32`; `code:byte`; `mlen:int16`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `l:byte list`; `pc:num`;
    `returnaddress:int64`] THEN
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
    ASSUME_TAC mmc THEN STRIP_ASSUME_TAC rest) THEN
  S2N_CMFL_VALS_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_CMFL_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_CMFL_BYTELIST_LENGTH)) THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  (* The configuration does not accept the extension: nothing is read *)
  ASM_CASES_TAC `bit 4 (cw:int32)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; start THEN runs `word 0:byte` (-1) THEN S2N_FINAL_TAC] THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_CMFL_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* No byte: the error of s2n_stuffer_read_uint8 *)
  ASM_CASES_TAC `l:byte list = []` THENL
   [SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 1` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)` THEN
      ASM_REWRITE_TAC[LENGTH] THEN
      UNDISCH_TAC `val(rc:int32) <= val(wc:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[S2N_GET_MFL_GCC13_O2_NONE] THEN
    start THEN
    runs `read (memory :> bytes8 (word_add bdata (word(val(rc:int32))))) s`
         (-1) THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The byte HD l is read: the decoder's value and the cursor after it *)
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 1) /\ 0 < val wc - val rc`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `l:byte list` LENGTH_EQ_NIL) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `val(rc:int32) <= val(wc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[S2N_CMFL_SOME; ASSUME `~(l:byte list = [])`] THEN
  REWRITE_TAC[option_DISTINCT; S2N_CMFL_UNWIND] THEN
  MP_TAC(SPECL [`l:byte list`; `rc:int32`; `wc:int32`] S2N_CMFL_CURSOR1) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(val(wc:int32) < val(rc:int32) + 1)` THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  (* A byte above 4: ignored *)
  ASM_CASES_TAC `4 < val(HD(l:byte list))` THENL
   [SUBGOAL_THEN `~(val(HD(l:byte list)) <= 4)` (fun th -> REWRITE_TAC[th])
    THENL [UNDISCH_TAC `4 < val(HD(l:byte list))` THEN ARITH_TAC;
           ALL_TAC] THEN
    REWRITE_TAC[option_DISTINCT] THEN
    start THEN read8 `HD(l:byte list)` THEN
    runs `HD(l:byte list)` (-1) THEN
    S2N_PC_TAC[S2N_CMFL_ZX8; S2N_CMFL_HI4] THEN
    run `HD(l:byte list)` (-1) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The codes 0 to 4 *)
  SUBGOAL_THEN
   `HD(l:byte list) = word 0 \/ HD l = word 1 \/ HD l = word 2 \/
    HD l = word 3 \/ HD l = word 4`
  MP_TAC THENL
   [UNDISCH_TAC `~(4 < val(HD(l:byte list)))` THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)] THENL
   (map ktac [0; 1; 2; 3; 4]));;
