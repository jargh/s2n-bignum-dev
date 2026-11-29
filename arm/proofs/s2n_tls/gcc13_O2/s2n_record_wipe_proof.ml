(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_wipe_spec.ml: the error report for a   *)
(* NULL connection, the two calls of s2n_stuffer_wipe (on paths split by     *)
(* whether their data pointers are NULL and their high water marks 0), the   *)
(* store of in_status, s2n_stuffer_free on in, the load-modify-store of the  *)
(* flags of buffer_in, s2n_stuffer_is_consumed and s2n_stuffer_rewrite (on   *)
(* paths split by brc = bwc). s2n_stuffer_free is used through S2N_RWP_FREE  *)
(* below, proved from its code for a stuffer that is not alloced (as         *)
(* S2N_RII_FREE of s2n_recv_in_init_proof.ml, with the fields of the blob).  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECORD_WIPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_wipe"; "s2n_stuffer_free";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_free for a stuffer that is not NULL and not alloced (bit 0 of *)
(* its flags fl clear): after s2n_blob_validate, its 40 bytes become 0 and   *)
(* the result is 0. It uses 32 bytes of stack and 16 for its callee.         *)
(* ------------------------------------------------------------------------- *)

let S2N_RWP_FREE = prove
 (`!stuffer fl pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~bit 0 fl /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word_sub stackpointer (word 48),48;
          tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read X0 s = word 0 /\
               read (memory :> bytes64 stuffer) s = word 0 /\
               read (memory :> bytes32(word_add stuffer (word 8))) s =
               word 0 /\
               read (memory :> bytes32(word_add stuffer (word 12))) s =
               word 0 /\
               read (memory :> bytes8(word_add stuffer (word 16))) s =
               word 0 /\
               read (memory :> bytes32(word_add stuffer (word 24))) s =
               word 0 /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word 0 /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word 0 /\
               read (memory :> bytes8(word_add stuffer (word 36))) s =
               word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(stuffer,40);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`,
  let ex = S2N_RECORD_WIPE_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `fl:byte`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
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
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--6) THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 7 THEN
  ARM_STEPS_TAC ex (8--11) THEN
  S2N_PC_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64;
             ARITH] THEN
  ARM_STEPS_TAC ex (12--18) THEN
  MEMORY_SPLIT_TAC 2 THEN MEMORY_SPLIT_TAC 3 THEN MEMORY_SPLIT_TAC 4 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the stuffers of the connection are not at NULL; bits of the      *)
(* flags after the tainted flag (bit 2) is cleared.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_RWP_NONZERO = prove
 (`!conn:int64 k.
     ~(conn = word 0) /\ val conn + k < 2 EXP 64
     ==> ~(word_add conn (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  UNDISCH_TAC `~(conn:int64 = word 0)` THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC);;

let S2N_RWP_BIT0 = prove
 (`!x:byte. bit 0 (word_and x (word 251)) <=> bit 0 x`,
  CONV_TAC WORD_BLAST);;

let S2N_RWP_BIT2 = prove
 (`!x:byte. ~bit 2 (word_and x (word 251))`,
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_RECORD_WIPE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wp = sim S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and fr = sim S2N_RWP_FREE
  and ic = sim S2N_STUFFER_IS_CONSUMED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rr = sim S2N_STUFFER_REWRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let value asl t =
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = t) asl))) in
  let common = [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`] in
  let wipecall k =
    W(fun (asl,w) ->
      let x0 = value asl (mk_comb(`read X0:armstate->int64`,state(k-1))) in
      if x0 = `word_add conn (word 1632):int64` then
        wp ([x0; `hdata:int64`; `hhwm:int32`; `hfl:byte`] @ common @
            [`msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]) k
      else
        wp ([x0; `idata:int64`; `ihwm:int32`; `ifl:byte`] @ common @
            [`msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]) k)
  and freecall k =
    fr ([`word_add conn (word 1712):int64`; `word_and ifl (word 251):byte`]
        @ common @ [`tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]) k
  and iccall k =
    W(fun (asl,w) ->
      let fl = value asl
        (mk_comb(`read (memory :> bytes8(word_add conn (word 1708)))`,
                 state(k-1))) in
      SUBGOAL_THEN (mk_eq(fl,`word_and bfl (word 251):byte`))
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
       [CONV_TAC WORD_BLAST; ALL_TAC]) THEN
    ic [`word_add conn (word 1672):int64`; `brc:int32`; `bwc:int32`;
        `word_and bfl (word 251):byte`; `pc:num`; `read X30 s`] k
  and rrcall k =
    rr ([`word_add conn (word 1672):int64`] @ common @
        [`tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]) k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_wipe", wipecall;
    layout "s2n_stuffer_free", freecall;
    layout "s2n_stuffer_is_consumed", iccall;
    layout "s2n_stuffer_rewrite", rrcall]) in
  let pcres =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; BIT_WORD_ZX; BIT_WORD_0;
               BIT_WORD_1; BIT_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
               ARITH; WORD_ZX_0; VAL_WORD_0; S2N_RWP_BIT2] in
  let rec go n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = value asl pct in
      if v = `returnaddress:int64` then ALL_TAC
      else pcres THEN go (n - 1)) in
  let start =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and final =
    S2N_FINAL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let path n = ASM_REWRITE_TAC[] THEN start THEN go n THEN final in
  (* The nonoverlapping facts guarded by a data pointer that is not NULL *)
  let guarded d =
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = mk_neg(mk_eq(d,`word 0:int64`)))) THEN
    ASM_REWRITE_TAC[ALL] THEN STRIP_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `hdata:int64`; `hhwm:int32`;
    `hfl:byte`; `idata:int64`; `ihwm:int32`; `ifl:byte`; `brc:int32`;
    `bwc:int32`; `bfl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL [path 3; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`conn:int64`; mk_small_numeral k] S2N_RWP_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      DISCH_TAC]) [1632; 1672; 1712] THEN
  SUBGOAL_THEN `~bit 0 (word_and (ifl:byte) (word 251))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_RWP_BIT0]; ALL_TAC] THEN
  (* An empty wiped region at NULL: its length val(word 0) is 0, and it is *)
  (* disjoint from everything (NONOVERLAPPING_TAC needs these as drivers)   *)
  let empty =
    SUBGOAL_THEN `val(word 0:int32) = 0` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
    MAP_EVERY (fun r ->
      SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [`(word 0:int64,0)`; r])
       ASSUME_TAC THENL
       [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[]; ALL_TAC])
     [`(word pc:int64,libs2n_size)`;
      `(word(pc + libs2n_data):int64,libs2n_data_size)`;
      `(ea:int64,el:num)`; `(tlsb:int64,libs2n_tls_size)`;
      `(word_sub stackpointer (word 80):int64,80)`;
      `(conn:int64,s2n_connection_size)`;
      `(hdata:int64,val(hhwm:int32))`; `(idata:int64,val(ihwm:int32))`] in
  ASM_CASES_TAC `hdata:int64 = word 0` THENL
   [ASM_CASES_TAC `hhwm:int32 = word 0` THENL [empty; path 6];
    guarded `hdata:int64`] THEN
  (ASM_CASES_TAC `idata:int64 = word 0` THENL
    [ASM_CASES_TAC `ihwm:int32 = word 0` THENL [empty; path 6];
     guarded `idata:int64`]) THEN
  ASM_CASES_TAC `brc:int32 = bwc` THEN path 8);;
