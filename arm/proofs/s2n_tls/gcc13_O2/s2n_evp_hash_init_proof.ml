(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_evp_hash_init_spec.ml: the paths for a NULL   *)
(* context, no algorithm, an algorithm above 8 (two error reports, from the  *)
(* inlined s2n_hash_alg_to_evp_md and for its NULL result) and a NULL entry  *)
(* of the table, the load of the entry (with the lemmas of                   *)
(* s2n_hash_alg_to_evp_md_proof.ml, copied), the call of EVP_DigestInit_ex   *)
(* through the PLT, with its contract, and the two cases of its result. The  *)
(* stack region has the symbolic size sk + 16, handled as in                 *)
(* s2n_evp_hash_reset_proof.ml (the frame tactics are copies of those        *)
(* there).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EVP_HASH_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_evp_hash_init"; "plt_tls_get_addr"; "plt_EVP_DigestInit_ex"];;

(* ------------------------------------------------------------------------- *)
(* The entries of the table, as 64-bit words at the offsets 8 * i.           *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_INIT_BYTES64 = prove
 (`!(a:int64) (s:armstate) i.
     i <= 8
     ==> read (memory :> bytes64 (word_add a (word(8 * i)))) s =
         word((read (memory :> bytes(a,72)) s DIV 2 EXP (64 * i)) MOD
              2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `64 * i = 8 * (8 * i)`;
              ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i <= 8 ==> MIN (72 - 8 * i) 8 = 8`]);;

let S2N_EVP_HASH_INIT_ENTRY = prove
 (`!pc mds (s:armstate) i j.
     read (memory :> bytes(word_add (word pc) (word data_s2n_evp_mds),72)) s =
     s2n_evp_mds_gcc13_O2 mds /\ i <= 8 /\ j = i
     ==> read (memory :> bytes64
                (word_add (word pc) (word(data_s2n_evp_mds + 8 * j)))) s =
         (if i = 0 then word 0 else mds i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word pc) (word(k + 8 * i)):int64 =
    word_add (word_add (word pc) (word k)) (word(8 * i))`] THEN
  ASM_SIMP_TAC[S2N_EVP_HASH_INIT_BYTES64; s2n_evp_mds_gcc13_O2] THEN
  MP_TAC(ISPECL [`[word 0:int64; mds 1; mds 2; mds 3; mds 4; mds 5;
                   mds 6; mds 7; mds 8]`; `i:num`] NUM_OF_WORDLIST_EL) THEN
  REWRITE_TAC[DIMINDEX_64; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `i <= 8 ==> i < 9`; WORD_VAL] THEN
  DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `i <= 8 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/
               i = 6 \/ i = 7 \/ i = 8`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[ARITH_EQ]);;

(* The index of the load: the 32-bit argument, zero-extended twice           *)

let S2N_EVP_HASH_INIT_ZX = prove
 (`!x:int64. val(word_zx(word_zx(word_zx x:int32):int32):int64) =
             val(word_zx x:int32)`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 32 ==> x < 2 EXP 64`) THEN
  REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

(* HI after a CMP with the immediate 8                                       *)

let S2N_EVP_HASH_INIT_HI8 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 8:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stacks of the callees (ALLOC_CONTAINED_TAC).             *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_INIT_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EVP_HASH_INIT_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EVP_HASH_INIT_SUBSUMED_TAC;;

(* The end of a path: the postcondition, with its existentials, and the      *)
(* frame.                                                                    *)

let S2N_EVP_HASH_INIT_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_EVP_HASH_INIT_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; COND_ID] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

let S2N_EVP_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EVP_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EVP_HASH_INIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `alg:int32`; `ctx:int64`; `mds:num->int64`; `m:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `dif:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let dic,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "init" (REWRITE_RULE[evp_digestinit_ex_contract] dic) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 16):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `alg:int32` `x1:int64` THEN
  (* A NULL context *)
  ARM_STEPS_TAC ex (1--4) THEN
  ASM_CASES_TAC `ctx:int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THENL
   [S2N_ERROR_REPORT_TAC (ex,cs) 5 THEN
    ARM_STEPS_TAC ex (33--36) THEN S2N_EVP_HASH_INIT_END_TAC;
    ALL_TAC] THEN
  (* The context is one (for the error paths below, too) *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(ctx:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* No algorithm *)
  ARM_STEPS_TAC ex [5] THEN
  ASM_CASES_TAC `word_zx(x1:int64):int32 = word 0` THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0]) THEN
  S2N_PC_TAC[] THENL
   [ARM_STEPS_TAC ex (6--8) THEN S2N_EVP_HASH_INIT_END_TAC; ALL_TAC] THEN
  (* An algorithm above 8: two error reports *)
  ARM_STEPS_TAC ex (6--7) THEN
  ASM_CASES_TAC `8 < val(word_zx(x1:int64):int32)` THEN
  S2N_PC_TAC[S2N_EVP_HASH_INIT_HI8] THENL
   [S2N_ERROR_REPORT_TAC (ex,cs) 8 THEN S2N_ERROR_REPORT_TAC (ex,cs) 36 THEN
    ARM_STEPS_TAC ex (64--67) THEN S2N_EVP_HASH_INIT_END_TAC;
    ALL_TAC] THEN
  (* The entry of the table, NULL or not *)
  ARM_STEPS_TAC ex [8] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex [9] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`; `s9:armstate`;
                `val(word_zx(x1:int64):int32)`;
                `val(word_zx(word_zx(word_zx(x1:int64):int32):int32):int64)`]
         S2N_EVP_HASH_INIT_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_EVP_HASH_INIT_ZX; GSYM NOT_LT]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [ASSUME `~(val(word_zx(x1:int64):int32) = 0)`]) THEN
  ARM_STEPS_TAC ex (10--11) THEN
  ASM_CASES_TAC `mds(val(word_zx(x1:int64):int32)):int64 = word 0` THEN
  S2N_PC_TAC[VAL_EQ_0] THENL
   [S2N_ERROR_REPORT_TAC (ex,cs) 12 THEN
    ARM_STEPS_TAC ex (40--43) THEN S2N_EVP_HASH_INIT_END_TAC;
    ALL_TAC] THEN
  (* The call of EVP_DigestInit_ex *)
  SUBGOAL_THEN `1 <= val(word_zx(x1:int64):int32) /\
                val(word_zx(x1:int64):int32) <= 8`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC ex (12--13) THEN S2N_PLT_TAC ex 13 THEN
  S2N_CALL_TAC "init" ex
   [`ctx:int64`; `val(word_zx(x1:int64):int32)`; `m:num`; `read SP s`;
    `read X30 s`] 18 THEN
  ASM_CASES_TAC `word_zx(r:int64):int32 = word 1` THENL
   [FIRST_X_ASSUM(fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP th) THEN ASSUME_TAC th);
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (19--20) THEN S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THENL
   [ARM_STEPS_TAC ex (21--23) THEN S2N_EVP_HASH_INIT_END_TAC;
    S2N_ERROR_REPORT_TAC (ex,cs) 21 THEN
    ARM_STEPS_TAC ex (49--52) THEN S2N_EVP_HASH_INIT_END_TAC]);;
