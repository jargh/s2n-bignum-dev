(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_recv_in_init_free0_spec.ml: the proof of the  *)
(* theorem of s2n_recv_in_init_ek_spec.ml (the EK variant of the committed   *)
(* statement), with the call of s2n_stuffer_free made through the lemma      *)
(* S2N_RIF_FREE below. The lemma is proved from the code of s2n_stuffer_free *)
(* for a stuffer that is not alloced (as the lemma of the committed proof)   *)
(* and for an alloced stuffer whose blob is empty (data pointer NULL, size   *)
(* and allocated size 0), for which the code goes through s2n_free: the      *)
(* callees s2n_blob_zero and s2n_free_without_wipe are simulated in line     *)
(* (the blob has nothing to zero or to release, so that memset and the       *)
(* callback that frees memory are not called), and s2n_blob_validate, the    *)
(* callee that can report an error, is called by its EK variant. The         *)
(* hypothesis of the statement "bit 0 of the flags of in ==> the blob is     *)
(* empty" is that of the lemma, so that one proof of the function covers     *)
(* both kinds of in.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_free0_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_recv_in_init"; "s2n_stuffer_free";
                         "plt_tls_get_addr"];;

(* The code of s2n_stuffer_free and of what it calls for an alloced stuffer  *)
(* with an empty blob (s2n_free, s2n_blob_zero and s2n_free_without_wipe)    *)

let S2N_RIF_FREE_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_free"; "s2n_free"; "s2n_blob_zero";
                         "s2n_free_without_wipe"; "plt_tls_get_addr"];;

(* The result -1 is not 0 (the success clause of the variant is vacuous on   *)
(* the error paths)                                                          *)

let S2N_RIF_NEG1 = prove
 (`~(word 4294967295:int64 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The error code after a call that succeeded: the implication of the        *)
(* postcondition of the EK variant of the callee, resolved by its result     *)
(* (when the assumptions prove the antecedent)                               *)

let S2N_RIF_KEEP_TAC : tactic =
  TRY(FIRST_X_ASSUM(fun th ->
    let a,c = dest_imp(concl th) in
    if not(is_eq c && rand c = `e0:int32`) then failwith "KEEP_TAC" else
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* A 64-bit word in memory that is known by its two 32-bit halves to be 0,   *)
(* and the address of its upper half in the form of the facts.               *)
(* ------------------------------------------------------------------------- *)

let S2N_RIF_ZERO64 = prove
 (`!(a:int64) s.
     read (memory :> bytes32 a) s = word 0 /\
     read (memory :> bytes32 (word_add a (word 4))) s = word 0
     ==> read (memory :> bytes64 a) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let s2n_rif_addr_conv =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_free for a stuffer that is not NULL and is either not alloced *)
(* (bit 0 of its flags fl clear) or alloced with an empty blob (data NULL,   *)
(* size and allocated size 0): after s2n_blob_validate, the 40 bytes become  *)
(* 0 and the result is 0. For an alloced stuffer the code calls s2n_free,    *)
(* which zeroes the blob (nothing to do: s2n_blob_zero does not call memset  *)
(* for a blob of size 0), and s2n_free_without_wipe, which validates the     *)
(* blob again, checks the initialization of s2n-tls (data_initialized is 1)  *)
(* and, for a blob with no data (the byte g of its growable flag whatever it *)
(* is: a growable blob with a NULL data pointer, or a static one whose size  *)
(* and allocated size are 0), zeroes its 24 bytes and returns 0 without      *)
(* calling the callback that releases memory. It uses 32 bytes of stack for  *)
(* its frame, 32 for s2n_free, 32 for s2n_free_without_wipe and 16 for       *)
(* s2n_blob_validate (s2n_blob_zero, which does not call memset here, uses   *)
(* 16 bytes).                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RIF_FREE_STMT = ek_variant
 `!stuffer fl data size allocated g pc returnaddress stackpointer tga tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_initialized),1;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\
     (bit 0 fl ==> data = word 0 /\ size = word 0 /\ allocated = word 0) /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word_sub stackpointer (word 112),112;
          tlsb,libs2n_tls_size; word(pc + data_initialized),1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 12))) s =
               allocated /\
               read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read X0 s = word 0 /\
               read (memory :> bytes64 stuffer) s = word 0 /\
               read (memory :> bytes64(word_add stuffer (word 8))) s =
               word 0 /\
               read (memory :> bytes64(word_add stuffer (word 16))) s =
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
                      memory :> bytes(word_sub stackpointer (word 112),
                                      112)])`;;

let () =
  if frees S2N_RIF_FREE_STMT <> [] then failwith "S2N_RIF_FREE_STMT";;

let S2N_RIF_FREE = prove
 (S2N_RIF_FREE_STMT,
  let ex = S2N_RIF_FREE_EXEC in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_blob_validate",
    (fun k -> S2N_SUBROUTINE_SIM_TAC
       (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
        S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `e0:int32`] k THEN
      S2N_RIF_KEEP_TAC)]) in
  (* The test of a bit of a byte that the code zero-extends *)
  let bitpc =
    S2N_PC_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
               DIMINDEX_64; ARITH]
  and start =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and finish =
    MEMORY_SPLIT_TAC 2 THEN MEMORY_SPLIT_TAC 3 THEN MEMORY_SPLIT_TAC 4 THEN
    S2N_FINAL_TAC in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `fl:byte`; `data:int64`;
    `size:int32`; `allocated:int32`; `g:byte`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `e0:int32`] THEN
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
  ASM_CASES_TAC `bit 0 (fl:byte)` THENL
   [(* Alloced: the blob is empty *)
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `bit 0 (fl:byte)`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `data:int64 = word 0`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `size:int32 = word 0`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `allocated:int32 = word 0`)) THEN
    start THEN
    MP_TAC(CONV_RULE s2n_rif_addr_conv
      (ISPECL [`word_add stuffer (word 8):int64`; `s0:armstate`]
        S2N_RIF_ZERO64)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    run THEN bitpc THEN run THEN
    (* The growable flag of the blob: both cases have nothing to release *)
    ASM_CASES_TAC `bit 0 (g:byte)` THENL
     [bitpc THEN run THEN finish; bitpc THEN run THEN finish];
    (* Not alloced *)
    start THEN run THEN bitpc THEN run THEN finish]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the carry flag of a 32-bit CMP, the pointer to the bytes read,    *)
(* and s2n_stuffer_skip_write for the cleared stuffer.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RIF_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_RIF_NONNULL = prove
 (`!(bdata:int64) (brc:int32) (bwc:int32) (bsize:int32).
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bsize
     ==> ~(val(word_add bdata (word(val brc))) = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(brc:int32) MOD 2 EXP 64 = val brc` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(bdata:int64) + val(brc:int32)) MOD 2 EXP 64 =
                val bdata + val brc` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_RIF_SKIP_WRITE =
  let th = SPECL [`stuffer:int64`; `n:int32`; `size:int32`; `word 0:int32`;
                  `word 0:int32`; `word 0:byte`]
             S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `n:int32`; `size:int32`]
   (REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES; LE_0; BIT_WORD_0; WORD_ADD_0;
                 MAX; WORD_VAL] th);;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RIF_WREG_TAC tm =
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]; ALL_TAC];;

let S2N_RIF_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_RIF_RUN_TAC =
  let ex = S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
  and cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_stuffer_raw_read",
   (fun k -> S2N_RIF_WREG_TAC
               (S2N_RIF_AT `read W1 s = word_zx(x1:int64):int32` (k-1)) THEN
             sim S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
              [`word_add conn (word 1672):int64`; `word_zx(x1:int64):int32`;
               `bdata:int64`; `brc:int32`; `bwc:int32`; `bfl:byte`; `pc:num`;
               `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
               `ea:int64`; `el:num`; `ev:num`; `e0:int32`] k THEN
             S2N_RIF_KEEP_TAC);
   layout "s2n_stuffer_free",
   (fun k -> sim S2N_RIF_FREE
              [`word_add conn (word 1712):int64`; `ifl:byte`;
               `idata:int64`; `isize:int32`; `iall:int32`;
               `read (memory :> bytes8 (word_add conn (word 1728))) s`;
               `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
               `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `e0:int32`] k THEN
             S2N_RIF_KEEP_TAC);
   layout "s2n_blob_init",
   (fun k -> S2N_RIF_WREG_TAC
               (S2N_RIF_AT `read W2 s = word_zx(x2:int64):int32` (k-1)) THEN
             sim S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
              [`word_add conn (word 1712):int64`;
               `word_add bdata (word(val(brc:int32))):int64`;
               `word_zx(x2:int64):int32`; `pc:num`;
               `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
               `ea:int64`; `el:num`; `ev:num`; `e0:int32`] k THEN
             S2N_RIF_KEEP_TAC);
   layout "s2n_stuffer_skip_write",
   (fun k -> S2N_RIF_WREG_TAC
               (S2N_RIF_AT `read W1 s = word_zx(x1:int64):int32` (k-1)) THEN
             sim S2N_RIF_SKIP_WRITE
              [`word_add conn (word 1712):int64`; `word_zx(x1:int64):int32`;
               `word_zx(x2:int64):int32`; `pc:num`;
               `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
               `ea:int64`; `el:num`; `ev:num`; `e0:int32`] k THEN
             S2N_RIF_KEEP_TAC)]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_RIF_RUN_TAC in
  let preserve =
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `written:int32` `x1:int64` THEN
    S2N_WARG_TAC `total:int32` `x2:int64`
  and final =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE)
  and checks =
    S2N_PC_TAC[S2N_WORD_HI_LEMMA] THEN S2N_RIF_RUN_TAC THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RIF_CS; NOT_LE] THEN S2N_RIF_RUN_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `written:int32`; `total:int32`;
    `bdata:int64`; `bsize:int32`; `brc:int32`; `bwc:int32`; `bfl:byte`;
    `ifl:byte`; `idata:int64`; `isize:int32`; `iall:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `e0:int32`] THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let memsetc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC memsetc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASSUME_TAC S2N_RIF_NEG1 THEN
  (* A NULL connection *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN final; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(word_add conn (word 1672):int64 = word 0) /\
                ~(word_add conn (word 1712):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1672 < 18446744073709551616 /\
                  val(conn:int64) + 1712 < 18446744073709551616`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC];
    ALL_TAC] THEN
  (* More bytes written than in the record *)
  ASM_CASES_TAC `val(total:int32) < val(written:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN S2N_PC_TAC[S2N_WORD_HI_LEMMA] THEN run THEN final;
    ALL_TAC] THEN
  (* Not enough room after the write cursor of buffer_in *)
  SUBGOAL_THEN `val(word_sub bsize bwc:int32) = val bsize - val bwc /\
                val(word_sub total written:int32) = val total - val written`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `val(bsize:int32) - val(bwc:int32) < val(total:int32) - val(written:int32)`
  THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN S2N_PC_TAC[S2N_WORD_HI_LEMMA] THEN run THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RIF_CS; NOT_LE] THEN run THEN final;
    ALL_TAC] THEN
  (* The written bytes are not there, or the data pointer is NULL *)
  ASM_CASES_TAC `val(bwc:int32) < val(brc:int32) + val(written:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN checks THEN final; ALL_TAC] THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN checks THEN final; ALL_TAC] THEN
  (* The view of the record *)
  MP_TAC(SPECL [`bdata:int64`; `brc:int32`; `bwc:int32`; `bsize:int32`]
               S2N_RIF_NONNULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(word_add bdata (word(val(brc:int32))):int64 = word 0)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
  preserve THEN run THEN checks THEN final);;
