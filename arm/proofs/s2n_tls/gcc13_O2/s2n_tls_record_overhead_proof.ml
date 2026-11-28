(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls_record_overhead_spec.ml: the error report *)
(* for a NULL conn, and otherwise, for each mode (client or not), the call   *)
(* of s2n_hmac_digest_size (an error, or the digest length in the byte at    *)
(* the top of the frame) and the paths for the cipher types and the actual   *)
(* protocol version, split before the simulation.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls_record_overhead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS_RECORD_OVERHEAD_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls_record_overhead"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the digest length (at the top of the 96 bytes below   *)
(* the entry SP, stackpointer + 96) is not at address 0; the condition HI of *)
(* CMP with 31; the version byte zero-extended; the cipher types.            *)
(* ------------------------------------------------------------------------- *)

let S2N_TRO_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 96))
              ==> ~(word_add sp (word 95) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 96):int64)` THEN
  REWRITE_TAC[WORD_RULE `word_add sp (word 96):int64 =
                         word_add (word_add sp (word 95)) (word 1)`] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let S2N_TRO_HI31 = GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 31:int32`] S2N_WORD_HI_LEMMA));;

let S2N_TRO_VAL_ZX = prove
 (`!v:byte. val(word_zx v:int32) = val v`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_TRO_TYPES = prove
 (`(word 2:int32 = word 1 <=> F) /\ (word 3:int32 = word 1 <=> F) /\
   (word 3:int32 = word 2 <=> F)`,
  CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The simulation: the error report and the call of s2n_hmac_digest_size     *)
(* (with the HMAC algorithm in w0 and the byte at stackpointer + 95), and    *)
(* the branches on the mode, the cipher type and the version, resolved by    *)
(* the case assumptions; S2N_TRO_BRANCH_TAC fails if there is no branch or   *)
(* it is not resolved.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_TRO_RUN_TAC =
  let ex = S2N_TLS_RECORD_OVERHEAD_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and hm = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_hmac_digest_size_fn",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      SUBGOAL_THEN (subst [s,`s:armstate`] `read W0 s = hmac`)
       ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
        ALL_TAC] THEN
      hm [`hmac:int32`; `word_add stackpointer (word 95):int64`;
          `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k)]);;

let S2N_TRO_BRANCH_TAC =
  let pcfact w (_,th) =
    is_eq(concl th) &&
    lhand(concl th) = mk_comb(`read PC:armstate->int64`,rand w) in
  let conditional_pc (asl,w) =
    try is_cond(rand(concl(snd(find (pcfact w) asl))))
    with Failure _ -> false in
  W(fun gl ->
    if not(conditional_pc gl) then FAIL_TAC "S2N_TRO_BRANCH_TAC"
    else
      S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0; S2N_TRO_HI31;
                 S2N_TRO_VAL_ZX] THEN
      W(fun gl' -> if conditional_pc gl' then FAIL_TAC "S2N_TRO_BRANCH_TAC"
                   else ALL_TAC));;

(* Rewriting with the case assumptions on the cipher type and the version    *)
(* only, and the value stored: an identity of bytes and their zero           *)
(* extensions, by the lemmas S2N_TRO_BYTE_ADD below for the additions masked *)
(* to 8 bits (proved by val arithmetic: WORD_BLAST takes too long on them).  *)

let S2N_TRO_CASES_TAC =
  let is_read t = match t with Const("read",_) -> true | _ -> false
  and ct = `ctype:int32` and vt = `version:byte` in
  let case_fact th =
    let c = concl th in
    not(can (find_term is_read) c) &&
    (can (find_term ((=) ct)) c || can (find_term ((=) vt)) c) in
  ASSUM_LIST(fun ths -> REWRITE_TAC(filter case_fact ths));;

let S2N_TRO_MOD256 = prove
 (`!x. x MOD 256 < 4294967296`,
  GEN_TAC THEN MP_TAC(SPECL [`x:num`; `256`] MOD_LT_EQ) THEN ARITH_TAC);;

let S2N_TRO_BYTE_ADD = prove
 (`(!x:byte. word_and (word_add (word_zx x:int32) (word 1)) (word 255) =
             word_zx(word_add x (word 1))) /\
   (!x y:byte. word_and (word_add (word_zx x:int32) (word_zx y)) (word 255) =
               word_zx(word_add x y)) /\
   (!x y z:byte.
      word_and (word_add (word_zx x:int32) (word_add (word_zx y) (word_zx z)))
               (word 255) =
      word_zx(word_add x (word_add y z))) /\
   (!x:byte. word_zx(word_zx x:int32):int16 = word_zx x)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; ARITH_RULE `255 = 2 EXP 8 - 1`] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_AND_MASK_WORD; VAL_WORD;
              DIMINDEX_8; DIMINDEX_16; DIMINDEX_32] THEN
  W(fun (_,w) ->
    MAP_EVERY (fun v -> MP_TAC(ISPEC v VAL_BOUND))
      (filter (fun v -> type_of v = `:byte`) (frees w))) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT; S2N_TRO_MOD256;
               ARITH_RULE `a < 256 ==> a < 4294967296`;
               ARITH_RULE `a < 256 ==> a < 65536`;
               ARITH_RULE `a < 256 ==> a + 1 < 4294967296`;
               ARITH_RULE `a < 256 /\ b < 256 ==> a + b < 4294967296`;
               ARITH_RULE `a < 256 /\ b < 256 /\ c < 256
                           ==> a + b + c < 4294967296`] THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_TRO_RUN_TAC in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and paths = run THEN REPEAT(S2N_TRO_BRANCH_TAC THEN run) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `mode:int32`;
    `cparams:int64`; `sparams:int64`; `version:byte`; `cs:int64`;
    `ra:int64`; `c:int64`; `hmac:int32`; `ctype:int32`; `iv:byte`;
    `tag:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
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
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN init THEN paths THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `mode:int32 = word 1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `8 < val(hmac:int32)` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_TRO_NONZERO) THENL
   [(* The error of s2n_hmac_digest_size, for a client *)
    init THEN paths THEN S2N_FINAL_TAC;
    ALL_TAC;
    (* The error of s2n_hmac_digest_size, otherwise *)
    init THEN paths THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The cipher types, and the version for CBC and composite ciphers *)
  (ASM_CASES_TAC `ctype:int32 = word 1` THENL
    [ASM_CASES_TAC `31 < val(version:byte)`;
     ASM_CASES_TAC `ctype:int32 = word 2` THENL
      [ALL_TAC;
       ASM_CASES_TAC `ctype:int32 = word 3` THENL
        [ASM_CASES_TAC `31 < val(version:byte)`; ALL_TAC]]]) THEN
  init THEN paths THEN S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_tls_record_overhead_gcc13_O2; S2N_TRO_TYPES] THEN
  S2N_TRO_CASES_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_TRO_BYTE_ADD]);;
