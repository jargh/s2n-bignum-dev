(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contract hypotheses of committed specs discharged for concrete callees    *)
(* (4), for callbacks whose theorems leave the region of the contract out of *)
(* their postconditions on an error path (it is in their frames there),      *)
(* although the code does not write it on that path: that path is proved     *)
(* here again from the code with a frame without the region (helpers from    *)
(* the proofs of the functions), and the other paths use the theorems of the *)
(* functions.                                                                *)
(*                                                                           *)
(* - s2n_psk_key_exchange_modes_recv (psk_key_exchange_modes), for the recv  *)
(*   contract of s2n_extension_recv_spec.ml, with the region (wa,wl) the     *)
(*   32-bit psk_ke_mode of the connection: for data d that are not empty the *)
(*   result is success and the mode becomes 2 if the decoder of the spec     *)
(*   records psk_dhe_ke (SOME(T,r) for some r) and keeps its contents cw     *)
(*   otherwise; for empty data the error is S2N_ERR_STUFFER_OUT_OF_DATA and  *)
(*   the mode keeps its contents (path: the error of s2n_stuffer_read_uint8, *)
(*   with that function's theorem).                                          *)
(* - s2n_client_early_data_indication_is_missing (early_data), for the       *)
(*   if_missing contract of s2n_extension_is_missing_spec.ml, with the       *)
(*   region (wa,wl) the 32-bit early_data_state of the connection (contents  *)
(*   cw): success for the states 0, 2 and 4, the state 0 becoming 2 (NOT     *)
(*   REQUESTED) and the others kept; for any other state the error           *)
(*   S2N_ERR_INVALID_EARLY_DATA_STATE with the state kept (path: the refused *)
(*   change to 2 in s2n_connection_set_early_data_state, simulated with its  *)
(*   error report, then the result -1 of the callback).                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_key_exchange_modes_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_early_data_indication_is_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_psk_key_exchange_modes_recv"; "s2n_stuffer_read_uint8";
   "s2n_calculate_stacktrace"; "s2n_connection__psk_params__psk_ke_mode";
   "s2n_client_early_data_indication_is_missing";
   "s2n_connection_set_early_data_state"; "rodata_valid_previous_states";
   "s2n_connection__early_data_state"; "S2N_ERR_STUFFER_OUT_OF_DATA";
   "S2N_ERR_INVALID_EARLY_DATA_STATE"];;

let S2N_CD4_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_psk_key_exchange_modes_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Helpers (from s2n_psk_key_exchange_modes_recv_proof.ml).                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CD4_BUF_NONZERO = prove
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

let S2N_CD4_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_CD4_R8 = S2N_SUBROUTINE_SIM_TAC
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_CD4_EXEC,
   S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_CD4_CS = S2N_CALCULATE_STACKTRACE_TAC S2N_CD4_EXEC;;

let S2N_CD4_RUN0_TAC = S2N_RUN_TAC
  (S2N_CD4_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_CD4_CS [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint8", (fun k -> S2N_CD4_R8
   [`extension:int64`; `read X1 s`; `read (memory :> bytes64 extension) s`;
    `read (memory :> bytes32(word_add extension (word 8))) s`;
    `read (memory :> bytes32(word_add extension (word 24))) s`;
    `read (memory :> bytes32(word_add extension (word 28))) s`;
    `read (memory :> bytes8(word_add (read (memory :> bytes64 extension) s)
       (word(val(read (memory :> bytes32(word_add extension (word 24)))
                      s))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]);;

let S2N_CD4_PRESERVED_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22`;;

(* ------------------------------------------------------------------------- *)
(* The path of empty data (no byte for the length): the error of             *)
(* s2n_stuffer_read_uint8, and nothing of the connection written.            *)
(* ------------------------------------------------------------------------- *)

let S2N_CD4_PKEM_EMPTY = prove
 (`!conn extension bdata bsize rc wc pc returnaddress stackpointer
    tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(conn = word 0) /\ ~(extension = word 0) /\
     val rc <= val wc /\ val wc < val rc + 1 /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (extension,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_key_exchange_modes_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0xffffffff /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_STUFFER_OUT_OF_DATA)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144);
                      memory :> bytes(word_add extension (word 24),4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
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
  MP_TAC(SPEC `stackpointer:int64` S2N_CD4_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_TAC THEN S2N_CD4_VALS_TAC THEN S2N_CD4_PRESERVED_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_CD4_RUN0_TAC THEN S2N_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The contract: empty data by the path above, other data by the theorem of  *)
(* the function, whose decoder then gives SOME(found,r).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CD4_BYTES4 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,4)) s = val(read (memory :> bytes32 a) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CD4_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CD4_NONE_NIL = prove
 (`s2n_get_psk_ke_modes_gcc13_O2 [] = NONE`,
  REWRITE_TAC[S2N_GET_PSK_KE_MODES_GCC13_O2_NONE]);;

let S2N_CD4_FOUND = prove
 (`!(found:bool) (r0:byte list).
     (?r. SOME(found,r0) = SOME(T,r)) <=> found`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CD4_END_TAC =
  ARM_BIGSTEP_TAC S2N_CD4_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ONCE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[S2N_CD4_BYTES4] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CD4_PSK_KEY_EXCHANGE_MODES_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw d.
     s2n_extension_recv_recv_contract_gcc13_O2
      (word(pc + s2n_psk_key_exchange_modes_recv)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (word_add conn (word s2n_connection__psk_params__psk_ke_mode)) 4 cw d
      (~(d = []))
      (if ?r. s2n_get_psk_ke_modes_gcc13_O2 d = SOME(T,r) then 2 else cw)
      S2N_ERR_STUFFER_OUT_OF_DATA`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `cw < 2 EXP 32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `cw:num`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC(ARITH_RULE `x < 2 EXP (8 * 4) ==> x < 2 EXP 32`) THEN
    REWRITE_TAC[READ_BYTES_BOUND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add conn
      (word s2n_connection__psk_params__psk_ke_mode))) s0 = word cw:int32`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add conn
                    (word s2n_connection__psk_params__psk_ke_mode):int64`;
                  `s0:armstate`] S2N_CD4_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(d:byte list) = val(wc:int32) - val(rc:int32)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `d:byte list`
      then MESON_TAC[th; READ_BYTELIST_EQ_BYTES] else NO_TAC);
    ALL_TAC] THEN
  ASM_CASES_TAC `d:byte list = []` THEN
  ASM_REWRITE_TAC[S2N_GET_PSK_KE_MODES_GCC13_O2_NONE; S2N_CD4_NONE_NIL;
                  option_DISTINCT] THENL
   [SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 1` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(d:byte list) = val(wc:int32) - val(rc:int32)` THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `bdata:int64`;
      `bsize:int32`; `rc:int32`; `wc:int32`; `pc:num`;
      `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
      `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
     S2N_CD4_PKEM_EMPTY) THEN
    ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    SOME_FLAGS; MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
      S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    S2N_CD4_END_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `s2n_get_psk_ke_modes_gcc13_O2 d` (cases "option")) THEN
  ASM_REWRITE_TAC[S2N_GET_PSK_KE_MODES_GCC13_O2_NONE; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `found:bool` (X_CHOOSE_TAC `r0:byte list`)) THEN
  ASM_REWRITE_TAC[S2N_CD4_FOUND] THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `word cw:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `d:byte list`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; option_DISTINCT;
                  S2N_CD4_UNWIND] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  S2N_CD4_END_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_early_data_indication_is_missing: the refused change to 2 in   *)
(* s2n_connection_set_early_data_state (from a state other than 0 and 2:     *)
(* the entry 0 of the table rodata_valid_previous_states for 2 differs),     *)
(* with the helpers of s2n_connection_set_early_data_state_proof.ml, and the *)
(* path of the callback through it (from a state other than 4).              *)
(* ------------------------------------------------------------------------- *)

let S2N_CD4_SEDS_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_set_early_data_state";
    "s2n_client_early_data_indication_is_missing"; "plt_tls_get_addr"];;

let S2N_CD4_SEDS_BYTES32 = prove
 (`!(a:int64) n N k s.
     read (memory :> bytes(a,n)) s = N /\ k + 4 <= n
     ==> read (memory :> bytes32 (word_add a (word k))) s =
         word((N DIV 2 EXP (8 * k)) MOD 2 EXP 32)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes32; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 4 <= n ==> MIN (n - k) 4 = 4`]);;

let S2N_CD4_SEDS_TABLE =
  let chunk = "rodata_valid_previous_states" in
  let base = layout chunk in
  let th1 = REWRITE_RULE
   [s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk; bytes_loaded;
    READ_BYTELIST_EQ_BYTES]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let th2 = UNDISCH(CONV_RULE (RAND_CONV
   (DEPTH_CONV LENGTH_CONV THENC REWRITE_CONV[] THENC
    REWRITE_CONV[num_of_bytelist] THENC DEPTH_CONV WORD_NUM_RED_CONV THENC
    NUM_REDUCE_CONV)) th1) in
  let n = snd(dest_pair(rand(rand(rand(rator(lhand(concl th2))))))) in
  let entry i =
    let th3 = SPECL [mk_comb(`word:num->int64`,
                       mk_binop `(+):num->num->num` `pc:num`
                        (mk_small_numeral base));
                     n; rand(concl th2); mk_small_numeral(4 * i);
                     `s:armstate`] S2N_CD4_SEDS_BYTES32 in
    let th4 = MP th3 (CONJ th2 (EQT_ELIM(NUM_REDUCE_CONV
                (rand(lhand(concl th3)))))) in
    CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
               LAND_CONV(ONCE_DEPTH_CONV(REWR_CONV(GSYM WORD_ADD)))) th4 in
  CONV_RULE(REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV)
   (GEN_ALL(DISCH_ALL(end_itlist CONJ (map entry (0--5)))));;

let S2N_CD4_SEDS_EQ = prove
 (`!a b:int32. val(word_sub a b) = 0 <=> a = b`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;

let S2N_CD4_SEDS_ERROR2 = prove
 (`!conn next cur pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(conn = word 0) /\
     ALL (nonoverlapping
           (word_add conn (word s2n_connection__early_data_state),4))
         [word pc,libs2n_size; word_sub stackpointer (word 16),16] /\
     next = word 2 /\ ~(cur = word 0) /\ ~(cur = word 2)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_set_early_data_state) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = next /\
               read (memory :> bytes32
                      (word_add conn
                        (word s2n_connection__early_data_state))) s = cur /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0xffffffff /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_INVALID_EARLY_DATA_STATE)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  let ex = S2N_CD4_SEDS_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                              (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `next:int32`; `cur:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_CD4_VALS_TAC THEN S2N_WARG_TAC `next:int32` `x1:int64` THEN
  ARM_STEPS_TAC ex (1--6) THEN
  SUBGOAL_THEN `~(cur = word_zx(x1:int64):int32)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CD4_SEDS_EQ] THEN
  ARM_STEPS_TAC ex (7--9) THEN
  MP_TAC(SPECL [`pc:num`; `s9:armstate`] S2N_CD4_SEDS_TABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex [10] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (11--14) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN run THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE));;

let S2N_CD4_EDI_RUN_TAC =
  let ex = S2N_CD4_SEDS_EXEC in
  let se = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CD4_SEDS_ERROR2) in
  S2N_RUN_TAC (ex,
   [layout "s2n_connection_set_early_data_state",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      SUBGOAL_THEN (subst [s,`s:armstate`] `read W1 s = word 2`)
      ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC] THEN
      se [`conn:int64`; `word 2:int32`; `cur:int32`; `pc:num`;
          `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k)]);;

let S2N_CD4_EDI_ERROR = prove
 (`!conn cur pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(conn = word 0) /\
     ALL (nonoverlapping
           (word_add conn (word s2n_connection__early_data_state),4))
         [word pc,libs2n_size; word_sub stackpointer (word 32),32] /\
     ~(cur = word 4) /\ ~(cur = word 0) /\ ~(cur = word 2)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_client_early_data_indication_is_missing) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = cur /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0xffffffff /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_INVALID_EARLY_DATA_STATE)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cur:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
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
  SUBGOAL_THEN
   `~(val(word_sub (word_zx(word_zx(cur:int32):int64):int32) (word 4)) = 0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_CD4_EDI_RUN_TAC THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE));;

(* ------------------------------------------------------------------------- *)
(* The contract: the states 0, 2 and 4 by the theorem of the callback, the   *)
(* others by the path above.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CD4_W32_DISTINCT = prove
 (`~(word 0:int32 = word 4) /\ ~(word 2:int32 = word 4) /\
   ~(word 2:int32 = word 0) /\ ~(word 4:int32 = word 0) /\
   ~(word 4:int32 = word 2) /\ ~(word 0:int32 = word 2)`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_CD4_W32_NE = prove
 (`!x k. x < 2 EXP 32 /\ k < 2 EXP 32 /\ ~(x = k)
         ==> ~(word x:int32 = word k)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN SIMP_TAC[MOD_LT]);;

let S2N_CD4_EDI_STATE_TAC v =
  SUBGOAL_THEN
   (subst [v,`v:num`]
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__early_data_state))) s0 = word v:int32`)
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add conn
                    (word s2n_connection__early_data_state):int64`;
                  `s0:armstate`] S2N_CD4_BYTES4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC];;

let S2N_CD4_EDI_CALL_TAC th args =
  MP_TAC(SPECL args th) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; S2N_CD4_W32_DISTINCT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_CD4_SEDS_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ONCE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[S2N_CD4_BYTES4] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let S2N_CD4_EDI_THM =
S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CD4_EDI_GOOD_TAC k =
  ASM_CASES_TAC (subst [k,`k:num`] `(cw:num) = k`) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_INIT_TAC "s0" THEN S2N_CD4_EDI_STATE_TAC k THEN
    S2N_CD4_EDI_CALL_TAC S2N_CD4_EDI_THM
     [`conn:int64`; mk_comb(`word:num->int32`,k); `pc:num`;
      `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];
    ALL_TAC];;

let S2N_CD4_CLIENT_EARLY_DATA_INDICATION_IS_MISSING = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc cw.
     s2n_extension_is_missing_if_missing_contract_gcc13_O2
      (word(pc + s2n_client_early_data_indication_is_missing)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (word_add conn (word s2n_connection__early_data_state)) 4 cw
      (cw = 0 \/ cw = 2 \/ cw = 4)
      (if cw = 0 then 2 else cw)
      S2N_ERR_INVALID_EARLY_DATA_STATE`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  S2N_CD4_EDI_GOOD_TAC `0` THEN S2N_CD4_EDI_GOOD_TAC `2` THEN
  S2N_CD4_EDI_GOOD_TAC `4` THEN
  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `cw < 2 EXP 32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `cw:num`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC(ARITH_RULE `x < 2 EXP (8 * 4) ==> x < 2 EXP 32`) THEN
    REWRITE_TAC[READ_BYTES_BOUND];
    ALL_TAC] THEN
  S2N_CD4_EDI_STATE_TAC `cw:num` THEN
  SUBGOAL_THEN
   `~(word cw:int32 = word 4) /\ ~(word cw:int32 = word 0) /\
    ~(word cw:int32 = word 2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_CD4_W32_NE THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_CD4_EDI_CALL_TAC S2N_CD4_EDI_ERROR
   [`conn:int64`; `word cw:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`]);;
