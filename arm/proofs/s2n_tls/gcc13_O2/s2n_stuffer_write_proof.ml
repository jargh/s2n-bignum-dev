(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_write_spec.ml: the error report for a *)
(* NULL stuffer, or the two calls of s2n_blob_validate (the second one       *)
(* fails for a NULL blob, and the function returns -1), the loads of the     *)
(* data pointer and the size of the blob and the tail call of                *)
(* s2n_stuffer_write_bytes, with the paths of the callee (no bytes, NULL     *)
(* data, too many bytes, a NULL address of the bytes, or the copy) split     *)
(* before the simulation, so that its frame and postcondition are single     *)
(* cases (a NULL data pointer of the stuffer is substituted everywhere, as   *)
(* in s2n_stuffer_read_proof.ml).                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_write"; "plt_tls_get_addr"];;

(* The simulation of a path, with the calls on it keyed by their entry       *)
(* addresses: s2n_blob_validate for the pointer in X0 at the call, and       *)
(* s2n_stuffer_write_bytes with the 32-bit size in W2. The arguments of the  *)
(* latter are (bd,dt,sz) for the data pointer of the stuffer and the data    *)
(* pointer and the size of the blob (word 0 once a zero one is substituted), *)
(* or, with gh, the contents of the stuffer and of the data in the state of  *)
(* the call (for the paths on which the callee returns at once, where the    *)
(* facts of s0 about them may have been dropped).                            *)

let S2N_STUFFER_WRITE_RUN_TAC gh (bd,dt,sz) =
  let ex = S2N_STUFFER_WRITE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wb = sim S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let fields =
    if gh then
      [`read (memory :> bytes64 stuffer) s`;
       `read (memory :> bytes32(word_add stuffer (word 8))) s`;
       `read (memory :> bytes32(word_add stuffer (word 28))) s`;
       `read (memory :> bytes32(word_add stuffer (word 32))) s`;
       `read (memory :> bytes8(word_add stuffer (word 36))) s`;
       vsubst [dt,`data:int64`; sz,`size:int32`]
        `read (memory :> bytes(data,val(size:int32))) s`]
    else [bd; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `x:num`] in
  let x0 k (asl,w) =
    let l = mk_comb(`read X0:armstate->int64`,
                    mk_var("s"^string_of_int(k-1),`:armstate`)) in
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = l) asl))) in
  let w2 k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`; sz,`size:int32`]
                    `read W2 s = size`)
     ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; WORD_ZX_ZX_32_64] THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> W(fun g ->
       bv [x0 k g; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
           `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k));
    layout "s2n_stuffer_write_bytes",
    (fun k -> w2 k THEN
              wb ([`stuffer:int64`; dt; sz] @ fields @
                  [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                   `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`]) k)]);;

let S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let path_gen gh bds =
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_STUFFER_WRITE_RUN_TAC gh bds THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    TRY(RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN ASM_REWRITE_TAC[]) in
  let path = path_gen false (`bdata:int64`,`data:int64`,`size:int32`) in
  MAP_EVERY X_GEN_TAC
   [`stuffer:int64`; `blob:int64`; `data:int64`; `size:int32`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `x:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 128 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN MP_TAC rest) THEN
  (* A NULL stuffer: the error report *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN path; ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
    (ASSUME `~(stuffer:int64 = word 0)`)) THEN
  (* A NULL blob: the error of s2n_blob_validate *)
  ASM_CASES_TAC `blob:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN path; ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
    (ASSUME `~(blob:int64 = word 0)`)) THEN
  (* The cases of s2n_stuffer_write_bytes that report errors or do nothing *)
  ASM_CASES_TAC `size:int32 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    path_gen true (`bdata:int64`,`data:int64`,`word 0:int32`);
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `data:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    path_gen true (`bdata:int64`,`word 0:int64`,`size:int32`);
    ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + val(size:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [path;
    ASM_CASES_TAC `bdata:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      path_gen false (`word 0:int64`,`data:int64`,`size:int32`);
      REWRITE_TAC[ASSUME `~(bdata:int64 = word 0)`] THEN path]]);;
