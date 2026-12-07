(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_pq_kem_recv_spec.ml: the call of       *)
(* s2n_pq_is_enabled (the constant 1), the call of s2n_stuffer_read_uint16   *)
(* with the pointer to the local number in the frame, the comparisons of     *)
(* the number n with the bytes left and with an odd value, and the stores    *)
(* of the size and of the pointer that s2n_stuffer_raw_read gives. The paths *)
(* are split before the simulation, so that the branches resolve: fewer than *)
(* 2 bytes (the error of s2n_stuffer_read_uint16), n more than the bytes     *)
(* left, n odd, and the others.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_pq_kem_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_pq_kem_recv"; "plt_tls_get_addr"];;

let S2N_CPKR_PQ = S2N_PQ_IS_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CPKR_RU = S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CPKR_RR = S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* An address of a region apart from the address 0 is not 0, as the callees  *)
(* need for the pointer to the local number in the frame.                    *)

let S2N_CPKR_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The number n read, as a word of 32 bits: its value, the comparison of     *)
(* the bytes left with it (the code computes the bytes left as a difference  *)
(* of 32-bit words) and its parity (bit 0).                                  *)

let S2N_CPKR_ZXV = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  ARITH_TAC);;

let S2N_CPKR_ODD = prove
 (`!x:int16. bit 0 (word_zx x:int32) <=> ODD(val x)`,
  GEN_TAC THEN REWRITE_TAC[BIT_LSB; S2N_CPKR_ZXV]);;

let S2N_CPKR_ADDV = prove
 (`!rc:int32.
     val rc + 2 < 2 EXP 32 ==> val(word_add rc (word 2)) = val rc + 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CPKR_SUBV = prove
 (`!wc rc:int32.
     val rc + 2 <= val wc
     ==> val(word_sub wc (word_add rc (word 2))) = val wc - (val rc + 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  SUBGOAL_THEN `val(word_add rc (word 2):int32) = val rc + 2` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_CPKR_ADDV THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* The read cursor after the number and the n bytes of the vector.           *)

let S2N_CPKR_CURSOR = prove
 (`!rc:int32 x:int16.
     word_add (word_add rc (word 2)) (word_zx x) = word(val rc + 2 + val x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[word_zx; WORD_ADD] THEN
  REWRITE_TAC[WORD_VAL] THEN CONV_TAC WORD_RULE);;

(* The pointer to the data inside the stuffer is not NULL.                  *)

let S2N_CPKR_P_NONZERO = prove
 (`!(bdata:int64) (bsize:int32) k.
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\ k <= val bsize
     ==> ~(word_add bdata (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ (val(bdata:int64) + k) MOD 2 EXP 64 =
                val bdata + k` (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC]);;

let S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_pq_is_enabled",
    (fun k -> sim S2N_CPKR_PQ [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint16",
    (fun k -> sim S2N_CPKR_RU
       [`stuffer:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
        `rc:int32`; `wc:int32`;
        `read (memory :> bytes16(word_add bdata (word(val(rc:int32))))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_stuffer_raw_read",
    (fun k ->
       let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
       SUBGOAL_THEN
        (mk_eq(mk_comb(`read W1:armstate->int32`,s),
               `word_zx(word_bytereverse w:int16):int32`)) ASSUME_TAC THENL
        [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                     READ_ZEROTOP_32] THEN
         ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN NO_TAC;
         ALL_TAC] THEN
       sim S2N_CPKR_RR
       [`stuffer:int64`; `word_zx(word_bytereverse w:int16):int32`;
        `bdata:int64`; `word_add rc (word 2):int32`; `wc:int32`; `fl:byte`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA; VAL_EQ_0;
               DIMINDEX_32; DIMINDEX_64; ARITH] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) &&
         (rand(dest_neg c) = `word 0:int64` ||
          rand(dest_neg c) = `word 0:int32`)
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let path post =
    vals THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    REPEAT_N 3 (TRY(branch THEN run)) THEN
    post THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_CPKR_CURSOR] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `stuffer:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`; `w:int16`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 48)) (word 46):int64 = word 0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `word_add (word_sub stackpointer (word 48)) (word 46):int64 =
      word_add (word_sub stackpointer (word 160)) (word 158)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    MATCH_MP_TAC S2N_CPKR_NONZERO THEN EXISTS_TAC `160` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  split `val(wc:int32) < val(rc:int32) + 2` THENL [path ALL_TAC; ALL_TAC] THEN
  (* the data have the 2 bytes of the number n *)
  SUBGOAL_THEN `val(rc:int32) + 2 <= val(wc:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(rc:int32) + 2 < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add rc (word 2):int32) <= val(wc:int32)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_CPKR_ADDV] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(word_add bdata (word(val(word_add rc (word 2):int32))):int64 =
     word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CPKR_P_NONZERO THEN EXISTS_TAC `bsize:int32` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(wc:int32) - (val(rc:int32) + 2) < val(word_bytereverse w:int16)) <=>
    val(word_sub wc (word_add rc (word 2))) <
    val(word_zx(word_bytereverse w:int16):int32)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_CPKR_SUBV; S2N_CPKR_ZXV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ODD(val(word_bytereverse w:int16)) <=>
    bit 0 (word_zx(word_bytereverse w:int16):int32)`
  ASSUME_TAC THENL [REWRITE_TAC[S2N_CPKR_ODD]; ALL_TAC] THEN
  split `val(word_sub wc (word_add rc (word 2)):int32) <
         val(word_zx(word_bytereverse w:int16):int32)` THENL
   [path ALL_TAC;
    split `bit 0 (word_zx(word_bytereverse w:int16):int32)` THENL
     [path ALL_TAC;
      (* s2n_stuffer_raw_read finds n bytes left *)
      SUBGOAL_THEN
       `~(val(wc:int32) <
          val(word_add rc (word 2):int32) +
          val(word_zx(word_bytereverse w:int16):int32))`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
          `~(val(word_sub wc (word_add rc (word 2)):int32) <
             val(word_zx(word_bytereverse w:int16):int32))`)) THEN
        REWRITE_TAC[MP (SPECL [`wc:int32`; `rc:int32`] S2N_CPKR_SUBV)
                     (ASSUME `val(rc:int32) + 2 <= val(wc:int32)`);
                    MP (SPEC `rc:int32` S2N_CPKR_ADDV)
                     (ASSUME `val(rc:int32) + 2 < 2 EXP 32`);
                    S2N_CPKR_ZXV] THEN
        UNDISCH_TAC `val(rc:int32) + 2 <= val(wc:int32)` THEN ARITH_TAC;
        ALL_TAC] THEN
      path
       (SUBGOAL_THEN `val(word_add rc (word 2):int32) = val(rc:int32) + 2`
        ASSUME_TAC THENL
         [MATCH_MP_TAC S2N_CPKR_ADDV THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC])]]);;
