(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_supported_groups_parse_count_spec.ml: the     *)
(* error reports for a NULL count or extension, the error of                 *)
(* s2n_stuffer_read_uint16 for fewer than 2 bytes, and otherwise, with n the *)
(* length read, the three cases of the code: a vector longer than the bytes  *)
(* left, an odd n (both error reports), and the count stored. The cases are  *)
(* split before the simulation, with the conditions of the branches as       *)
(* assumptions in the forms that the simulation produces, as in              *)
(* s2n_recv_supported_sig_scheme_list_proof.ml (whose code starts in the     *)
(* same way and from which the lemmas about the bytes are taken).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_supported_groups_parse_count_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_supported_groups_parse_count"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Sublists, and the decoder for the cases of the code.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_PARSE_COUNT_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_SG_PARSE_COUNT_SPLIT3 = prove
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

let S2N_SG_PARSE_COUNT_DECODE = prove
 (`!l n. 2 <= LENGTH l /\ tls_num(SUB_LIST(0,2) l) = n
         ==> s2n_get_supported_groups_count_gcc13_O2 l =
             if LENGTH l < 2 + n \/ ODD n then NONE
             else SOME(n DIV 2,SUB_LIST(2,LENGTH l - 2) l)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_get_supported_groups_count_gcc13_O2; tls_get_uint;
                  tls_get_bytes; tls_bind] THEN
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= l ==> (l - 2 < n <=> l < 2 + n)`]);;

(* ------------------------------------------------------------------------- *)
(* Memory: the 16-bit length at the read cursor, as in                       *)
(* s2n_recv_supported_sig_scheme_list_proof.ml.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_PARSE_COUNT_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SG_PARSE_COUNT_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_SG_PARSE_COUNT_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SG_PARSE_COUNT_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_SG_PARSE_COUNT_SPLIT3)
  THEN ASM_REWRITE_TAC[] THEN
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
  REWRITE_TAC[S2N_SG_PARSE_COUNT_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_SG_PARSE_COUNT_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_SG_PARSE_COUNT_BYTEREVERSE = prove
 (`!(x:byte) (y:byte).
     val(word_bytereverse(word(val x + 256 * val y):int16)) =
     256 * val x + val y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word(val(x:byte) + 256 * val(y:byte)):int16 =
                word_join (y:byte) (x:byte)` SUBST1_TAC THENL
   [REWRITE_TAC[word_join; DIMINDEX_8] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_bytereverse(word_join (y:byte) (x:byte):int16) =
                word_join x y` SUBST1_TAC THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_8; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SG_PARSE_COUNT_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_SG_PARSE_COUNT_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_SG_PARSE_COUNT_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_SG_PARSE_COUNT_BYTELIST_SUB th) THEN
    ASSUME_TAC(MATCH_MP S2N_SG_PARSE_COUNT_BYTELIST_LENGTH (CONJUNCT1 th))
    THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_SG_PARSE_COUNT_LENGTH_EQ_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_SG_PARSE_COUNT_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; S2N_SG_PARSE_COUNT_BYTEREVERSE] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Words: the zero extensions of the length n and of the count, the bytes    *)
(* left after the length, the stack buffer (not NULL), and the fact phi of   *)
(* the precondition as an assumption.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_PARSE_COUNT_ZX16 = prove
 (`!n. n < 65536
       ==> word_zx(word_zx(word_zx(word n:int16):int32):int64):int32 =
           word n /\
           word_zx(word_zx(word n:int16):int32):int64 = word n /\
           word_zx(word n:int64):int32 = word n /\
           val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 16 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SG_PARSE_COUNT_AVAIL = prove
 (`!rc wc:int32 k.
     val rc + k <= val wc /\ k < 2 EXP 32
     ==> val(word_sub wc (word_add rc (word k))) = val wc - (val rc + k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add rc (word k):int32) = val rc + k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]]);;

let S2N_SG_PARSE_COUNT_COUNT = prove
 (`!n. n < 65536
       ==> word_zx(word_zx(word_zx(word_ushr (word n:int32) 1):int64):int32)
           :int16 = word(n DIV 2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_USHR; VAL_WORD;
              DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; EXP_1] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n /\ n DIV 2 < 2 EXP 16`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 2 EXP 16 ==> x < 2 EXP 32`;
               ARITH_RULE `x < 2 EXP 16 ==> x < 2 EXP 64`]);;

let S2N_SG_PARSE_COUNT_BUF_NONZERO = prove
 (`!sp:int64.
     aligned 16 (word_add sp (word 160))
     ==> ~(word_add sp (word 158) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 160):int64)` THEN
  SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 160) =
                        word_add (word_add sp (word 158)) (word 2)`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_SG_PARSE_COUNT_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_SG_PARSE_COUNT_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

(* ------------------------------------------------------------------------- *)
(* The proof. NULL count and extension, and fewer than 2 bytes, are paths of *)
(* S2N_RUN_TAC; otherwise the decoder is unwound for the length n, and the   *)
(* conditions of the branches (a vector longer than the bytes left, an odd   *)
(* n) are assumptions in the forms that the simulation produces.             *)
(* ------------------------------------------------------------------------- *)

let S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_EXEC in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and ru = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let ru_args =
   [`extension:int64`; `read X1 s`; `read (memory :> bytes64 extension) s`;
    `read (memory :> bytes32(word_add extension (word 8))) s`;
    `read (memory :> bytes32(word_add extension (word 24))) s`;
    `read (memory :> bytes32(word_add extension (word 28))) s`;
    `read (memory :> bytes16(word_add (read (memory :> bytes64 extension) s)
       (word(val(read (memory :> bytes32(word_add extension (word 24)))
                      s))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint16", (fun k -> ru ru_args k)]) in
  let preserved =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let avail_hi =
    `val(word_sub wc (word_add rc (word 2)):int32) < val(word n:int32)` in
  (* Facts about n and the bytes left, from the arithmetic                *)
  let val_tac =
    MP_TAC(SPEC `n:num` S2N_SG_PARSE_COUNT_ZX16) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`rc:int32`; `wc:int32`; `2`] S2N_SG_PARSE_COUNT_AVAIL) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; DISCH_TAC]
    THEN ASM_REWRITE_TAC[BIT_LSB] THEN ASM_ARITH_TAC in
  let zx64_fact =
    SUBGOAL_THEN `word_zx(word n:int64):int32 = word n` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` S2N_SG_PARSE_COUNT_ZX16) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] in
  (* The call of s2n_stuffer_read_uint16 for n, the value n at the       *)
  (* buffer, and the comparison of n with the bytes left                  *)
  let prefix =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--11) THEN ru ru_args 12 THEN
    SUBGOAL_THEN `word_bytereverse(read (memory :> bytes16
       (word_add bdata (word(val(rc:int32))))) s12):int16 = word n`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
      EXPAND_TAC "n" THEN
      MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
        `val(wc:int32) - val(rc:int32)`; `l:byte list`; `0`; `s12:armstate`]
        S2N_SG_PARSE_COUNT_BYTES16) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC
      THEN MAP_EVERY UNDISCH_TAC
       [`~(val(wc:int32) < val(rc:int32) + 2)`;
        `val(rc:int32) <= val(wc:int32)`]
      THEN ARITH_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (13--17) THEN
    SUBGOAL_THEN
     `word_zx(word_zx(word_zx(word n:int16):int32):int64):int32 = word n /\
      word_zx(word_zx(word n:int16):int32):int64 = word n`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; WORD_ZX_ZX_32_64])) THENL
     [MP_TAC(SPEC `n:num` S2N_SG_PARSE_COUNT_ZX16) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex [18] THEN S2N_PC_TAC[S2N_WORD_HI_LEMMA] in
  MAP_EVERY X_GEN_TAC [`extension:int64`; `count:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 160 THEN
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
  ASM_CASES_TAC `count:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL count *)
    STRIP_TAC THEN preserved THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `extension:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL extension, after the 0 stored at count *)
    STRIP_TAC THEN vals THEN preserved THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN vals THEN preserved THEN
  S2N_SG_PARSE_COUNT_PURE_TAC
   `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_SG_PARSE_COUNT_BYTELIST_LENGTH)) THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_SG_PARSE_COUNT_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN ASM_REWRITE_TAC[] THENL
   [(* Fewer than 2 bytes: the error of s2n_stuffer_read_uint16 *)
    SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 2 /\
                  val(wc:int32) - val(rc:int32) < 2` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The length n of the vector and the decoder for it *)
  ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
  SUBGOAL_THEN `n < 65536` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_SIMP_TAC[ARITH_RULE
     `~(l < 2) ==> MIN 2 (l - 0) = 2`] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:byte list`; `n:num`] S2N_SG_PARSE_COUNT_DECODE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 2) /\
                ~(val(wc:int32) - val(rc:int32) < 2)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 2 + n` THENL
   [(* A vector longer than the bytes left *)
    SUBGOAL_THEN avail_hi ASSUME_TAC THENL [val_tac; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN prefix THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_neg avail_hi) ASSUME_TAC THENL [val_tac; ALL_TAC] THEN
  ASM_CASES_TAC `ODD n` THENL
   [(* An odd length *)
    SUBGOAL_THEN `bit 0 (word n:int32)` ASSUME_TAC THENL
     [val_tac; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN zx64_fact THEN prefix THEN run THEN
    S2N_PC_TAC[] THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The count n DIV 2 *)
  SUBGOAL_THEN `~bit 0 (word n:int32)` ASSUME_TAC THENL [val_tac; ALL_TAC] THEN
  ASM_REWRITE_TAC[option_DISTINCT; S2N_SG_PARSE_COUNT_UNWIND] THEN
  MP_TAC(SPEC `n:num` S2N_SG_PARSE_COUNT_COUNT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  zx64_fact THEN prefix THEN run THEN S2N_PC_TAC[] THEN run THEN
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]);;
