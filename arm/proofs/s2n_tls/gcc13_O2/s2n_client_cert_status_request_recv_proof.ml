(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_cert_status_request_recv_spec.ml: the  *)
(* paths for fewer than 5 bytes (nothing read), and for the type read by     *)
(* s2n_stuffer_read_uint8, 1 or not. The postcondition is reduced first with *)
(* the decoder's value in each case, and the conditions of the branches are  *)
(* assumptions in the forms that the simulation produces.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_cert_status_request_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_cert_status_request_recv"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the length of a byte list in memory and its first byte, the       *)
(* bytes left, the condition HI after CMP with 4, the test of the type, the  *)
(* buffer of the type in the frame (not NULL), and the read cursor.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CCSR_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CCSR_READ8 = prove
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

let S2N_CCSR_AVAIL = prove
 (`!(rc:int32) wc. val rc <= val wc ==> val(word_sub wc rc) = val wc - val rc`,
  SIMP_TAC[VAL_WORD_SUB_CASES]);;

let S2N_CCSR_HI4 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 4:int32`] S2N_WORD_HI_LEMMA));;

let S2N_CCSR_TYPE1 = prove
 (`!b:byte. val(word_sub (word_zx b:int32) (word 1)) = 0 <=> b = word 1`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x < 256 ==> x < 4294967296`]);;

let S2N_CCSR_BUF_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 128))
              ==> ~(word_add sp (word 127) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 128):int64)` THEN
  SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 128) =
                        word_add (word_add sp (word 127)) (word 1)`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_CCSR_CURSOR0 = prove
 (`!(rc:int32) (wc:int32).
     val rc <= val wc ==> word(val wc - (val wc - val rc)):int32 = rc`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `r <= w ==> w - (w - r) = r`; WORD_VAL]);;

let S2N_CCSR_CURSOR1 = prove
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

let S2N_CCSR_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_EXEC in
  let r8 = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
             S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let r8_args =
   [`extension:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `HD(l:byte list)`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let run = S2N_RUN_TAC
   (ex, [layout "s2n_stuffer_read_uint8", (fun k -> r8 r8_args k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `st:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`;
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
    ASSUME_TAC mmc THEN STRIP_ASSUME_TAC rest) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_CCSR_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_CCSR_BYTELIST_LENGTH)) THEN
  REWRITE_TAC[S2N_GET_STATUS_REQUEST_GCC13_O2_SOME; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[MESON[] `(!x y. a = x /\ b = y ==> P x y) <=> P a b`] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 5` THENL
   [(* Fewer than 5 bytes: nothing is read *)
    SUBGOAL_THEN `~(4 < val(word_sub wc rc:int32))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_CCSR_AVAIL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_CCSR_CURSOR0; ARITH_RULE `l < 5 ==> ~(5 <= l)`] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CCSR_HI4] THEN
    run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The type is read *)
  SUBGOAL_THEN `4 < val(word_sub wc rc:int32) /\
                ~(val(wc:int32) < val(rc:int32) + 1)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_CCSR_AVAIL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 5) ==> 5 <= l`] THEN
  MP_TAC(SPECL [`l:byte list`; `rc:int32`; `wc:int32`] S2N_CCSR_CURSOR1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]
  THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_CCSR_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes8(word_add bdata (word(val(rc:int32)))))
                     s0 = HD(l:byte list)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CCSR_READ8 THEN
    EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CCSR_HI4] THEN run THEN
  ASM_CASES_TAC `HD(l:byte list) = word 1` THEN ASM_REWRITE_TAC[] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CCSR_TYPE1] THEN run THEN S2N_FINAL_TAC);;
