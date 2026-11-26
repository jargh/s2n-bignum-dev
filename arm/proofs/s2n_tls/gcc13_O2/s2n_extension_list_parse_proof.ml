(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_list_parse_spec.ml. Any block of    *)
(* extensions is a sequence es of well-formed extensions with distinct       *)
(* supported types, possibly followed by a tail that is not one more such    *)
(* extension; the loop over the extensions is proved with an invariant on    *)
(* the number of extensions of es read, and the code after it either returns *)
(* 0 (no tail) or fails on the tail. The other paths are the NULL pointers,  *)
(* a block longer than the bytes left, an empty block and fewer than 2 bytes *)
(* (no extensions, where the callee s2n_stuffer_read_uint16 is simulated     *)
(* with its code since its statement does not give the read cursor after its *)
(* failure).                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The decoding of the code: of the function and the PLT stubs it calls,     *)
(* and, for the path with fewer than 2 bytes, also of                        *)
(* s2n_stuffer_read_uint16 and s2n_stuffer_read_bytes, which are simulated   *)
(* there.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_extension_list_parse"; "plt_tls_get_addr"; "plt_memset"];;

let S2N_EXTENSION_LIST_PARSE_GCC13_O2_INLINE_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_extension_list_parse"; "s2n_stuffer_read_uint16";
    "s2n_stuffer_read_bytes"; "plt_tls_get_addr"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* The internal ids of the extension types: the supported types are          *)
(* distinct, so that the id of a supported type is its unique index, and the *)
(* statement of s2n_extension_supported_iana_value_to_id with the table of   *)
(* the ids as the spec states it.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_INDEX = prove
 (`!(t:int16) l.
     (s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l) /\
     (MEM t l ==> EL (s2n_extension_index_gcc13_O2 t l) l = t) /\
     (~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l) /\
     (!k. PAIRWISE (\x y. ~(x = y)) l /\ k < LENGTH l /\ EL k l = t
          ==> s2n_extension_index_gcc13_O2 t l = k)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; CONJUNCT1 LT] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `t:int16 = h` THEN ASM_REWRITE_TAC[LT_0; EL; HD; LT_SUC] THEN
  REWRITE_TAC[TL; SUC_INJ] THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; PAIRWISE; LT_SUC; NOT_SUC] THEN
  ASM_MESON_TAC[ALL_MEM; MEM_EL]);;

let S2N_EXTENSION_LIST_PARSE_SUPPORTED_DISTINCT = prove
 (`PAIRWISE (\x y. ~(x = y)) s2n_supported_extensions_gcc13_O2`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_LENGTH_SUPPORTED = prove
 (`LENGTH s2n_supported_extensions_gcc13_O2 = 21`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let S2N_EXTENSION_LIST_PARSE_ID = prove
 (`(!t. s2n_extension_id_gcc13_O2 t < 21 <=>
        MEM t s2n_supported_extensions_gcc13_O2) /\
   (!t. s2n_extension_id_gcc13_O2 t <= 21) /\
   (!t. MEM t s2n_supported_extensions_gcc13_O2
        ==> EL (s2n_extension_id_gcc13_O2 t)
               s2n_supported_extensions_gcc13_O2 = t) /\
   (!t. ~MEM t s2n_supported_extensions_gcc13_O2
        ==> s2n_extension_id_gcc13_O2 t = 21) /\
   (!k t. k < 21 /\ EL k s2n_supported_extensions_gcc13_O2 = t
          ==> s2n_extension_id_gcc13_O2 t = k) /\
   (!t t'. MEM t s2n_supported_extensions_gcc13_O2
           ==> (s2n_extension_id_gcc13_O2 t' = s2n_extension_id_gcc13_O2 t <=>
                t' = t))`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(GEN `t:int16` (SPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_EXTENSION_LIST_PARSE_INDEX)) THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_LENGTH_SUPPORTED;
              S2N_EXTENSION_LIST_PARSE_SUPPORTED_DISTINCT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!t. s2n_extension_index_gcc13_O2 t
                     s2n_supported_extensions_gcc13_O2 <= 21`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_CASES_TAC `MEM (t:int16) s2n_supported_extensions_gcc13_O2` THEN
    ASM_MESON_TAC[LT_IMP_LE; LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(DISCH_TAC) THEN TRY(EQ_TAC) THEN ASM_MESON_TAC[LT_REFL]);;

let S2N_EXTENSION_LIST_PARSE_BYTE_NE21 = prove
 (`!n. n < 21 ==> ~(word n:byte = word 21)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n < 21` THEN ARITH_TAC;
    UNDISCH_TAC `n < 21` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let S2N_EXTENSION_LIST_PARSE_IANA = prove
 (`!iana out pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(out = word 0) /\
     ALL (nonoverlapping (out,1))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_extension_supported_iana_value_to_id) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read (W0 :> bottom_16) s = iana /\ read X1 s = out /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes8 out) s =
               word(s2n_extension_id_gcc13_O2 iana) /\
               read X0 s =
               (if MEM iana s2n_supported_extensions_gcc13_O2 then word 0
                else word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           MAYCHANGE [memory :> bytes(out,1);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`iana:int16`; `out:int64`;
                `\i. word(s2n_extension_id_gcc13_O2(word i)):byte`;
                `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:armstate` THEN
  REWRITE_TAC[WORD_VAL] THEN
  MP_TAC S2N_EXTENSION_LIST_PARSE_ID THEN
  MATCH_MP_TAC(TAUT `(p ==> q ==> r) ==> p ==> q ==> r`) THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTE_NE21) THEN
    ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[WORD_VAL] `n = val(w:byte) ==> w = word n`) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the stuffer in memory: sublists of the bytes l read as       *)
(* bytelists, 16-bit values and bytes.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_EXTENSION_LIST_PARSE_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_EXTENSION_LIST_PARSE_SPLIT3 = prove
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

let S2N_EXTENSION_LIST_PARSE_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_EXTENSION_LIST_PARSE_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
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
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_EXTENSION_LIST_PARSE_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_BYTEREVERSE = prove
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

let S2N_EXTENSION_LIST_PARSE_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_EXTENSION_LIST_PARSE_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTELIST_SUB th) THEN
    ASSUME_TAC(MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTELIST_LENGTH
      (CONJUNCT1 th)) THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_LENGTH_EQ_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; S2N_EXTENSION_LIST_PARSE_BYTEREVERSE]
  THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The decoding of a block of extensions. Any block b is either a sequence   *)
(* of well-formed extensions with distinct supported types or such a         *)
(* sequence followed by a nonempty tail that does not start with an          *)
(* extension or starts with one whose supported type repeats (DECOMPOSE);    *)
(* s2n_get_extension_list_gcc13_O2 then decodes the bytes l with the block   *)
(* (GOOD), or rejects them (BAD, with the condition for                      *)
(* S2N_ERR_DUPLICATE_EXTENSION, and SHORT for a block longer than the bytes  *)
(* left).                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_EXTENSION = prove
 (`!t d. tls_extension(t,d) =
         APPEND (tls_u16 t) (APPEND (tls_uint 2 (LENGTH d)) d)`,
  REWRITE_TAC[tls_extension; tls_vector]);;

let S2N_EXTENSION_LIST_PARSE_LENGTH_EXTENSION = prove
 (`!e. LENGTH(tls_extension e) = 4 + LENGTH(SND e)`,
  REWRITE_TAC[FORALL_PAIR_THM; S2N_EXTENSION_LIST_PARSE_EXTENSION;
              LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT] THEN
  ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) xs ys.
     tls_list e (APPEND xs ys) = APPEND (tls_list e xs) (tls_list e ys)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_EXTENSION_LIST_PARSE_SUB_LIST_SNOC = prove
 (`!(l:A list) i.
     i < LENGTH l ==> SUB_LIST(0,i + 1) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_1]);;

let S2N_EXTENSION_LIST_PARSE_GET_EXTENSION =
  REWRITE_RULE[tls_decodes] TLS_DECODES_GET_EXTENSION;;

let S2N_EXTENSION_LIST_PARSE_NONEMPTY = prove
 (`!e. ~(tls_extension e = [])`,
  REWRITE_TAC[GSYM LENGTH_EQ_NIL; S2N_EXTENSION_LIST_PARSE_LENGTH_EXTENSION]
  THEN ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_GET_LIST =
  let th = MATCH_MP TLS_GET_LIST (CONJ TLS_DECODES_GET_EXTENSION
   (REWRITE_RULE[] (GEN `x:tls_ext` (DISCH `tls_extension_wf x`
     (SPEC `x:tls_ext` S2N_EXTENSION_LIST_PARSE_NONEMPTY))))) in
  REWRITE_RULE[LE_REFL] (GEN `l:byte list` (SPECL [`LENGTH(l:byte list)`;
   `l:byte list`] th));;

let S2N_EXTENSION_LIST_PARSE_EXTENSION_UNIQUE = prove
 (`!x y r1 r2.
     tls_extension_wf x /\ tls_extension_wf y /\
     APPEND (tls_extension x) r1 = APPEND (tls_extension y) r2
     ==> x = y /\ r1 = r2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (tls_extension x) r1`; `x:tls_ext`; `r1:byte list`]
    S2N_EXTENSION_LIST_PARSE_GET_EXTENSION) THEN
  MP_TAC(ISPECL [`APPEND (tls_extension x) r1`; `y:tls_ext`; `r2:byte list`]
    S2N_EXTENSION_LIST_PARSE_GET_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(TRANS (SYM th1) th2))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_PREFIX = prove
 (`!xs ys r r'.
     ALL tls_extension_wf xs /\ ALL tls_extension_wf ys /\
     APPEND (tls_list tls_extension xs) r =
     APPEND (tls_list tls_extension ys) r'
     ==> (?zs. ys = APPEND xs zs /\
               r = APPEND (tls_list tls_extension zs) r') \/
         (?zs. xs = APPEND ys zs /\
               r' = APPEND (tls_list tls_extension zs) r)`,
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN DISJ1_TAC THEN EXISTS_TAC `ys:tls_exts` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TLS_LIST_CLAUSES; APPEND]) THEN
    ASM_REWRITE_TAC[APPEND];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN DISJ2_TAC THEN EXISTS_TAC `CONS (h:tls_ext) t` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TLS_LIST_CLAUSES; APPEND]) THEN
    ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; TLS_LIST_CLAUSES; GSYM APPEND_ASSOC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:tls_ext`; `h':tls_ext`;
                 `APPEND (tls_list tls_extension t) r`;
                 `APPEND (tls_list tls_extension t') r'`]
    S2N_EXTENSION_LIST_PARSE_EXTENSION_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `h:tls_ext = h'`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "r")) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_exts`; `r:byte list`; `r':byte list`])
  THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[APPEND; CONS_11] THENL
   [DISJ1_TAC; DISJ2_TAC] THEN
  EXISTS_TAC `zs:tls_exts` THEN ASM_REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_DISTINCT = prove
 (`s2n_extensions_distinct_gcc13_O2 [] /\
   (!xs ys. s2n_extensions_distinct_gcc13_O2 (APPEND xs ys)
            ==> s2n_extensions_distinct_gcc13_O2 xs) /\
   (!xs e. s2n_extensions_distinct_gcc13_O2 (APPEND xs [e]) <=>
           s2n_extensions_distinct_gcc13_O2 xs /\
           (MEM (FST e) s2n_supported_extensions_gcc13_O2
            ==> ~MEM (FST e) (MAP FST xs)))`,
  REWRITE_TAC[s2n_extensions_distinct_gcc13_O2; MAP; FILTER; PAIRWISE;
              MAP_APPEND; FILTER_APPEND; PAIRWISE_APPEND] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[PAIRWISE; MEM; ALL; MEM_FILTER] THEN ASM_MESON_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_DECOMPOSE_GEN = prove
 (`!n p b.
     LENGTH b <= n /\ ALL tls_extension_wf p /\
     s2n_extensions_distinct_gcc13_O2 p
     ==> (?es. ALL tls_extension_wf es /\
               s2n_extensions_distinct_gcc13_O2 (APPEND p es) /\
               b = tls_list tls_extension es) \/
         (?es tail.
               ALL tls_extension_wf es /\
               s2n_extensions_distinct_gcc13_O2 (APPEND p es) /\
               b = APPEND (tls_list tls_extension es) tail /\ ~(tail = []) /\
               (tls_get_extension tail = NONE \/
                ?e r. tls_get_extension tail = SOME(e,r) /\
                      ~s2n_extensions_distinct_gcc13_O2
                        (APPEND p (APPEND es [e]))))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN DISJ1_TAC THEN
    EXISTS_TAC `[]:tls_exts` THEN
    ASM_REWRITE_TAC[ALL; APPEND_NIL; TLS_LIST_CLAUSES];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `b:byte list = []` THENL
   [DISJ1_TAC THEN EXISTS_TAC `[]:tls_exts` THEN
    ASM_REWRITE_TAC[ALL; APPEND_NIL; TLS_LIST_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPEC `tls_get_extension b` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xr:tls_ext#byte list` ASSUME_TAC)) THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`[]:tls_exts`; `b:byte list`] THEN
    ASM_REWRITE_TAC[ALL; APPEND_NIL; TLS_LIST_CLAUSES; APPEND];
    ALL_TAC] THEN
  X_CHOOSE_THEN `p1:tls_ext` (X_CHOOSE_THEN `p2:byte list` SUBST_ALL_TAC)
   (ISPEC `xr:tls_ext#byte list` PAIR_SURJECTIVE) THEN
  FIRST_ASSUM(MP_TAC o
    REWRITE_RULE[S2N_EXTENSION_LIST_PARSE_GET_EXTENSION]) THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `s2n_extensions_distinct_gcc13_O2 (APPEND p [p1:tls_ext])` THENL
   [ALL_TAC;
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`[]:tls_exts`; `b:byte list`] THEN
    ASM_REWRITE_TAC[ALL; APPEND_NIL; TLS_LIST_CLAUSES; APPEND] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`p1:tls_ext`; `p2:byte list`] THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND p [p1:tls_ext]`; `p2:byte list`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL_APPEND; ALL] THEN
    UNDISCH_TAC `LENGTH(b:byte list) <= SUC n` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; S2N_EXTENSION_LIST_PARSE_LENGTH_EXTENSION]
    THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN EXISTS_TAC `CONS (p1:tls_ext) es` THEN
    ASM_REWRITE_TAC[ALL; TLS_LIST_CLAUSES];
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`CONS (p1:tls_ext) es`; `tail:byte list`] THEN
    ASM_REWRITE_TAC[ALL; TLS_LIST_CLAUSES; APPEND; GSYM APPEND_ASSOC];
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`CONS (p1:tls_ext) es`; `tail:byte list`] THEN
    ASM_REWRITE_TAC[ALL; TLS_LIST_CLAUSES; APPEND; GSYM APPEND_ASSOC] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`e:tls_ext`; `r:byte list`] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_EXTENSION_LIST_PARSE_VECTOR_DECODES =
  REWRITE_RULE[tls_decodes]
   (MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`));;

let S2N_EXTENSION_LIST_PARSE_APPEND_EQ = prove
 (`!(a:A list) b c d.
     LENGTH a = LENGTH c /\ APPEND a b = APPEND c d ==> a = c /\ b = d`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; APPEND; NOT_SUC; SUC_INJ; CONS_11] THEN
  ASM_MESON_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_GET_VECTOR = prove
 (`!h b r. LENGTH h = 2 /\ LENGTH b = tls_num h
           ==> tls_get_vector 2 0 (2 EXP 16 - 1) (APPEND h (APPEND b r)) =
               SOME(b,r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_VECTOR_DECODES; tls_vector;
              tls_bounded; GSYM APPEND_ASSOC] THEN
  ASM_REWRITE_TAC[LE_0] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `h:byte list` TLS_NUM_BOUND) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    UNDISCH_TAC `LENGTH(h:byte list) = 2` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV)
      [SYM th]) THEN
    REWRITE_TAC[TLS_UINT_TLS_NUM]]);;

let S2N_EXTENSION_LIST_PARSE_GET_VECTOR_SHORT = prove
 (`!h t. LENGTH h = 2 /\ LENGTH t < tls_num h
         ==> tls_get_vector 2 0 (2 EXP 16 - 1) (APPEND h t) = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `tls_get_vector 2 0 (2 EXP 16 - 1) (APPEND h t)`
    (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[S2N_EXTENSION_LIST_PARSE_VECTOR_DECODES])
  THEN REWRITE_TAC[tls_vector; GSYM APPEND_ASSOC; tls_bounded] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:byte list`; `t:byte list`;
                 `tls_uint 2 (LENGTH(p1:byte list))`;
                 `APPEND p1 (p2:byte list)`]
    S2N_EXTENSION_LIST_PARSE_APPEND_EQ) THEN
  ASM_REWRITE_TAC[LENGTH_TLS_UINT] THEN STRIP_TAC THEN
  UNDISCH_TAC `LENGTH(t:byte list) < tls_num h` THEN
  ASM_REWRITE_TAC[TLS_NUM_TLS_UINT; LENGTH_APPEND] THEN
  MP_TAC(SPECL [`LENGTH(p1:byte list)`; `256 EXP 2`] MOD_LE) THEN ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_BIND_BIND = prove
 (`!m (r:byte list) (g:tls_exts->byte list->(tls_exts#byte list)option).
     tls_bind (tls_bind m (\xs r'. SOME(xs,r))) g =
     tls_bind m (\xs r'. g xs r)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_bind]);;

let S2N_EXTENSION_LIST_PARSE_UNFOLD = prove
 (`!h b r. LENGTH h = 2 /\ LENGTH b = tls_num h
     ==> s2n_get_extension_list_gcc13_O2 (APPEND h (APPEND b r)) =
         tls_bind (tls_get_list (LENGTH b) tls_get_extension b)
          (\es r'. if s2n_extensions_distinct_gcc13_O2 es then SOME(es,r)
                   else NONE)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_get_extension_list_gcc13_O2; LENGTH_APPEND] THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(2 + n < 2)`] THEN
  REWRITE_TAC[tls_get_extensions; tls_get_vector_of] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_GET_VECTOR; tls_bind] THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_BIND_BIND]);;

let S2N_EXTENSION_LIST_PARSE_GOOD = prove
 (`!h b r es.
     LENGTH h = 2 /\ LENGTH b = tls_num h /\
     ALL tls_extension_wf es /\ s2n_extensions_distinct_gcc13_O2 es /\
     b = tls_list tls_extension es
     ==> s2n_get_extension_list_gcc13_O2 (APPEND h (APPEND b r)) = SOME(es,r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:byte list`; `b:byte list`; `r:byte list`]
    S2N_EXTENSION_LIST_PARSE_UNFOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `tls_get_list (LENGTH b) tls_get_extension b = SOME(es,[])`
  SUBST1_TAC THENL
   [UNDISCH_TAC `b = tls_list tls_extension es` THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_GET_LIST];
    ASM_REWRITE_TAC[tls_bind]]);;

let S2N_EXTENSION_LIST_PARSE_NEXT = prove
 (`!es tail zs t.
     ALL tls_extension_wf zs /\ ~(zs = []) /\
     tail = APPEND (tls_list tls_extension zs) t /\
     (tls_get_extension tail = NONE \/
      ?e r0. tls_get_extension tail = SOME(e,r0) /\
             ~s2n_extensions_distinct_gcc13_O2 (APPEND es [e]))
     ==> ~s2n_extensions_distinct_gcc13_O2 (APPEND es [HD zs]) /\
         ?e r0. tls_get_extension tail = SOME(e,r0) /\
                ~s2n_extensions_distinct_gcc13_O2 (APPEND es [e])`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `zs:tls_exts` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; ALL; HD; TLS_LIST_CLAUSES; GSYM APPEND_ASSOC] THEN
  STRIP_TAC THEN
  (SUBGOAL_THEN `tls_get_extension tail =
                 SOME(h,APPEND (tls_list tls_extension t') t)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_GET_EXTENSION]; ALL_TAC]) THEN
  ASM_MESON_TAC[option_DISTINCT; option_INJ; PAIR_EQ]);;

let S2N_EXTENSION_LIST_PARSE_BAD = prove
 (`!h b r es tail.
     LENGTH h = 2 /\ LENGTH b = tls_num h /\
     ALL tls_extension_wf es /\ s2n_extensions_distinct_gcc13_O2 es /\
     b = APPEND (tls_list tls_extension es) tail /\ ~(tail = []) /\
     (tls_get_extension tail = NONE \/
      ?e r0. tls_get_extension tail = SOME(e,r0) /\
             ~s2n_extensions_distinct_gcc13_O2 (APPEND es [e]))
     ==> s2n_get_extension_list_gcc13_O2 (APPEND h (APPEND b r)) = NONE /\
         (s2n_extension_list_duplicate_gcc13_O2 (APPEND h (APPEND b r)) <=>
          ?e r0. tls_get_extension tail = SOME(e,r0) /\
                 ~s2n_extensions_distinct_gcc13_O2 (APPEND es [e]))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`h:byte list`; `b:byte list`; `r:byte list`]
    S2N_EXTENSION_LIST_PARSE_UNFOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPEC `tls_get_list (LENGTH b) tls_get_extension b` (cases "option"))
  THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `xr:tls_exts#byte list` MP_TAC)) THEN
  REWRITE_TAC[tls_bind] THEN
    X_CHOOSE_THEN `xs:tls_exts` (X_CHOOSE_THEN `r1:byte list` SUBST1_TAC)
   (ISPEC `xr:tls_exts#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; tls_bind] THEN MP_TAC th) THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_GET_LIST] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`es:tls_exts`; `xs:tls_exts`; `tail:byte list`;
                 `[]:byte list`] S2N_EXTENSION_LIST_PARSE_PREFIX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[APPEND_NIL]; ALL_TAC] THEN
  REWRITE_TAC[APPEND_NIL] THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `zs:tls_exts` STRIP_ASSUME_TAC))
  THENL
   [SUBGOAL_THEN `ALL tls_extension_wf zs /\ ~(zs:tls_exts = [])`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[ALL_APPEND];
        DISCH_THEN SUBST_ALL_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[TLS_LIST_CLAUSES]) THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`es:tls_exts`; `tail:byte list`; `zs:tls_exts`;
                   `[]:byte list`] S2N_EXTENSION_LIST_PARSE_NEXT) THEN
    ASM_REWRITE_TAC[APPEND_NIL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)
    THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_EXTENSION_LIST_PARSE_DISTINCT)) THEN
    EXISTS_TAC `TL(zs:tls_exts)` THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
    SUBST1_TAC(SYM(MATCH_MP CONS_HD_TL (ASSUME `~(zs:tls_exts = [])`))) THEN
    UNDISCH_TAC `s2n_extensions_distinct_gcc13_O2 xs` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[APPEND_EQ_NIL]];
    REWRITE_TAC[s2n_extension_list_duplicate_gcc13_O2] THEN
  MP_TAC(SPECL [`h:byte list`; `b:byte list`; `r:byte list`]
    S2N_EXTENSION_LIST_PARSE_GET_VECTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b':byte list` (X_CHOOSE_THEN `r':byte list`
     (X_CHOOSE_THEN `es':tls_exts` (X_CHOOSE_THEN `t:byte list`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
    MP_TAC(ISPECL [`es:tls_exts`; `es':tls_exts`; `tail:byte list`;
                   `t:byte list`] S2N_EXTENSION_LIST_PARSE_PREFIX) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `zs:tls_exts`
      (CONJUNCTS_THEN ASSUME_TAC))) THENL
     [ASM_CASES_TAC `zs:tls_exts = []` THENL
       [UNDISCH_TAC `~s2n_extensions_distinct_gcc13_O2 es'` THEN
        ASM_REWRITE_TAC[APPEND_NIL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`es:tls_exts`; `tail:byte list`; `zs:tls_exts`;
                     `t:byte list`] S2N_EXTENSION_LIST_PARSE_NEXT) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[ALL_APPEND]; SIMP_TAC[]];
      UNDISCH_TAC `~s2n_extensions_distinct_gcc13_O2 es'` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_EXTENSION_LIST_PARSE_DISTINCT)) THEN
      EXISTS_TAC `zs:tls_exts` THEN ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `e:tls_ext` (X_CHOOSE_THEN `r0:byte list`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[S2N_EXTENSION_LIST_PARSE_GET_EXTENSION]
      o check (fun th -> is_eq(concl th) &&
                         is_comb(lhand(concl th)) &&
                         rator(lhand(concl th)) = `tls_get_extension`)) THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`b:byte list`; `r:byte list`;
                          `APPEND es [e:tls_ext]`; `r0:byte list`] THEN
    ASM_REWRITE_TAC[ALL_APPEND; ALL; S2N_EXTENSION_LIST_PARSE_TLS_LIST_APPEND;
                    TLS_LIST_CLAUSES; APPEND_NIL; GSYM APPEND_ASSOC]]]);;

let S2N_EXTENSION_LIST_PARSE_SHORT = prove
 (`!h t. LENGTH h = 2 /\ LENGTH t < tls_num h
         ==> s2n_get_extension_list_gcc13_O2 (APPEND h t) = NONE /\
             ~s2n_extension_list_duplicate_gcc13_O2 (APPEND h t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_get_extension_list_gcc13_O2;
              s2n_extension_list_duplicate_gcc13_O2; LENGTH_APPEND] THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(2 + n < 2)`; tls_get_extensions;
                  tls_get_vector_of] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_GET_VECTOR_SHORT; tls_bind;
               option_DISTINCT]);;

let S2N_EXTENSION_LIST_PARSE_DECOMPOSE =
  REWRITE_RULE[LE_REFL; ALL; APPEND;
               CONJUNCT1 S2N_EXTENSION_LIST_PARSE_DISTINCT]
   (GEN `b:byte list` (SPECL [`LENGTH(b:byte list)`; `[]:tls_exts`;
     `b:byte list`] S2N_EXTENSION_LIST_PARSE_DECOMPOSE_GEN));;

(* ------------------------------------------------------------------------- *)
(* The table: parts of regions of memory, and                                *)
(* s2n_extension_list_parse_entries list base es i s, the entries of the     *)
(* first i extensions of es and zeros in the entries of the ids of none of   *)
(* them (the first two parts of s2n_parsed_extensions_list_gcc13_O2), with   *)
(* how they change when one more extension is entered.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_READ_SUB = prove
 (`!(a:int64) n k m s.
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_READ_SUB_EQ = prove
 (`!(a:int64) n k m s s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s' =
         read (memory :> bytes(word_add a (word k),m)) s`,
  SIMP_TAC[S2N_EXTENSION_LIST_PARSE_READ_SUB]);;

let S2N_EXTENSION_LIST_PARSE_READ_BYTESN = prove
 (`(!(a:int64) s.
      read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read]);;

let S2N_EXTENSION_LIST_PARSE_SLOT_EQ = prove
 (`!p data e w s s'.
     read (memory :> bytes(p,32)) s' = read (memory :> bytes(p,32)) s
     ==> (s2n_parsed_extension_gcc13_O2 p data e w s' <=>
          s2n_parsed_extension_gcc13_O2 p data e w s)`,
  REWRITE_TAC[FORALL_PAIR_THM; s2n_parsed_extension_gcc13_O2] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_READ_BYTESN] THEN
  GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [MESON[WORD_ADD_0] `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  SUBGOAL_THEN
   `!k m. k + m <= 32
          ==> read (memory :> bytes(word_add p (word k),m)) s' =
              read (memory :> bytes(word_add p (word k),m)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_READ_SUB_EQ THEN
    EXISTS_TAC `32` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `0 + 8 <= 32 /\ 8 + 4 <= 32 /\ 12 + 4 <= 32 /\
                           16 + 1 <= 32 /\ 24 + 2 <= 32 /\ 26 + 2 <= 32 /\
                           28 + 1 <= 32`]);;

let s2n_extension_list_parse_entries = new_definition
 `s2n_extension_list_parse_entries (list:int64) (base:int64) (es:tls_exts) i
                                   s <=>
    (!j. j < i /\ MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2
         ==> s2n_parsed_extension_gcc13_O2
              (word_add list
                (word(32 * s2n_extension_id_gcc13_O2(FST(EL j es)))))
              (word_add base
                (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) +
                      4)))
              (EL j es)
              (LENGTH(FILTER
                (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                (SUB_LIST(0,j) es)))
              s) /\
    (!k. k < 21 /\
         (!j. j < i ==> ~(s2n_extension_id_gcc13_O2(FST(EL j es)) = k))
         ==> read (memory :> bytes(word_add list (word(32 * k)),32)) s = 0)`;;

let S2N_EXTENSION_LIST_PARSE_EL_SUB_LIST = prove
 (`!(l:A list) i j.
     j < i /\ i <= LENGTH l ==> EL j (SUB_LIST(0,i) l) = EL j l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `i:num`] SUB_LIST_TOPSPLIT) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[EL_APPEND; LENGTH_SUB_LIST] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_DISTINCT_PREFIX = prove
 (`!es i. s2n_extensions_distinct_gcc13_O2 es /\ i < LENGTH es
          ==> s2n_extensions_distinct_gcc13_O2
               (APPEND (SUB_LIST(0,i) es) [EL i es])`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM S2N_EXTENSION_LIST_PARSE_SUB_LIST_SNOC] THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_EXTENSION_LIST_PARSE_DISTINCT)) THEN
  EXISTS_TAC `SUB_LIST(i + 1,LENGTH es - (i + 1)) (es:tls_exts)` THEN
  ASM_REWRITE_TAC[SUB_LIST_TOPSPLIT]);;

let S2N_EXTENSION_LIST_PARSE_DISTINCT_EL = prove
 (`!es i j.
     s2n_extensions_distinct_gcc13_O2 es /\ j < i /\ i < LENGTH es /\
     MEM (FST(EL i es)) s2n_supported_extensions_gcc13_O2
     ==> ~(s2n_extension_id_gcc13_O2(FST(EL j es)) =
           s2n_extension_id_gcc13_O2(FST(EL i es)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FST(EL j (es:tls_exts)) = FST(EL i es)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`FST(EL i (es:tls_exts))`; `FST(EL j (es:tls_exts))`]
     (last(CONJUNCTS S2N_EXTENSION_LIST_PARSE_ID))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`es:tls_exts`; `i:num`]
    S2N_EXTENSION_LIST_PARSE_DISTINCT_PREFIX) THEN
  ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_DISTINCT; MEM_MAP] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN DISJ2_TAC THEN REWRITE_TAC[] THEN
  EXISTS_TAC `EL j es:tls_ext` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `EL j es:tls_ext = EL j (SUB_LIST(0,i) es)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_EL_SUB_LIST
    THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MEM_EL THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
    ASM_ARITH_TAC]);;

let S2N_EXTENSION_LIST_PARSE_ENTRIES_STEP = prove
 (`!list base es i s s'.
     i < LENGTH es /\ s2n_extensions_distinct_gcc13_O2 es /\
     s2n_extension_list_parse_entries list base es i s /\
     (!k. k < 21 /\ ~(k = s2n_extension_id_gcc13_O2 (FST(EL i es)))
          ==> read (memory :> bytes(word_add list (word(32 * k)),32)) s' =
              read (memory :> bytes(word_add list (word(32 * k)),32)) s) /\
     (MEM (FST(EL i es)) s2n_supported_extensions_gcc13_O2
      ==> s2n_parsed_extension_gcc13_O2
            (word_add list
              (word(32 * s2n_extension_id_gcc13_O2(FST(EL i es)))))
            (word_add base
              (word(LENGTH(tls_list tls_extension (SUB_LIST(0,i) es)) + 4)))
            (EL i es)
            (LENGTH(FILTER
              (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
              (SUB_LIST(0,i) es)))
            s')
     ==> s2n_extension_list_parse_entries list base es (i + 1) s'`,
  REWRITE_TAC[s2n_extension_list_parse_entries] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `j:num = i` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `j < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(s2n_extension_id_gcc13_O2(FST(EL j es)) =
        s2n_extension_id_gcc13_O2(FST(EL i (es:tls_exts))))`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `MEM (FST(EL i (es:tls_exts)))
                         s2n_supported_extensions_gcc13_O2` THENL
       [MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_DISTINCT_EL THEN
        ASM_REWRITE_TAC[];
        MP_TAC(SPEC `FST(EL j (es:tls_exts))`
          (CONJUNCT1 S2N_EXTENSION_LIST_PARSE_ID)) THEN
        MP_TAC(SPEC `FST(EL i (es:tls_exts))`
          (el 3 (CONJUNCTS S2N_EXTENSION_LIST_PARSE_ID))) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC];
      ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
       S2N_EXTENSION_LIST_PARSE_SLOT_EQ w)) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[S2N_EXTENSION_LIST_PARSE_ID];
      DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(k = s2n_extension_id_gcc13_O2 (FST(EL i (es:tls_exts))))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      REWRITE_TAC[ARITH_RULE `i < i + 1`] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes(word_add list (word(32 * k)),32)) s` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let S2N_EXTENSION_LIST_PARSE_ENTRIES_ZERO = prove
 (`!list base es i s.
     i < LENGTH es /\ s2n_extensions_distinct_gcc13_O2 es /\
     MEM (FST(EL i es)) s2n_supported_extensions_gcc13_O2 /\
     s2n_extension_list_parse_entries list base es i s
     ==> read (memory :> bytes(word_add list
                (word(32 * s2n_extension_id_gcc13_O2(FST(EL i es)))),32)) s =
         0`,
  REWRITE_TAC[s2n_extension_list_parse_entries] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[S2N_EXTENSION_LIST_PARSE_ID;
                S2N_EXTENSION_LIST_PARSE_DISTINCT_EL]);;

let S2N_EXTENSION_LIST_PARSE_ENTRIES_EQ = prove
 (`!list base es i s s'.
     (!k. k < 21
          ==> read (memory :> bytes(word_add list (word(32 * k)),32)) s' =
              read (memory :> bytes(word_add list (word(32 * k)),32)) s)
     ==> (s2n_extension_list_parse_entries list base es i s' <=>
          s2n_extension_list_parse_entries list base es i s)`,
  REWRITE_TAC[s2n_extension_list_parse_entries] THEN REPEAT STRIP_TAC THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `MEM (FST(EL j (es:tls_exts)))
                       s2n_supported_extensions_gcc13_O2` THEN
    ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SLOT_EQ THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[S2N_EXTENSION_LIST_PARSE_ID];
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `k < 21` THEN ASM_SIMP_TAC[]]);;

let S2N_EXTENSION_LIST_PARSE_TLS_LIST_EL = prove
 (`!es j.
     j < LENGTH es
     ==> tls_list tls_extension es =
         APPEND (tls_list tls_extension (SUB_LIST(0,j) es))
          (APPEND (tls_extension (EL j es))
            (tls_list tls_extension
              (SUB_LIST(j + 1,LENGTH es - (j + 1)) es)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(ISPECL [`es:tls_exts`; `j + 1`] SUB_LIST_TOPSPLIT)] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_SUB_LIST_SNOC] THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_TLS_LIST_APPEND; TLS_LIST_CLAUSES;
              APPEND_NIL; GSYM APPEND_ASSOC]);;

let S2N_EXTENSION_LIST_PARSE_ENTRY_DATA = prove
 (`!p data e w s. s2n_parsed_extension_gcc13_O2 p data e w s
                  ==> read (memory :> bytes64 p) s = data`,
  REWRITE_TAC[FORALL_PAIR_THM; s2n_parsed_extension_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_ENTRIES_DUP = prove
 (`!list base es s e.
     s2n_extensions_distinct_gcc13_O2 es /\
     ~s2n_extensions_distinct_gcc13_O2 (APPEND es [e]) /\
     s2n_extension_list_parse_entries list base es (LENGTH es) s
     ==> MEM (FST e) s2n_supported_extensions_gcc13_O2 /\
         ?j. j < LENGTH es /\
             LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4 <=
             LENGTH(tls_list tls_extension es) /\
             read (memory :> bytes64(word_add list
                (word(32 * s2n_extension_id_gcc13_O2 (FST e))))) s =
             word_add base
              (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `s2n_extensions_distinct_gcc13_O2 es` THEN
  ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_DISTINCT] THEN
  ASM_CASES_TAC `MEM (FST(e:tls_ext)) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MEM_MAP; ISPEC `es:tls_exts` MEM_EXISTS_EL;
              s2n_extension_list_parse_entries] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x:tls_ext` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC)) ASSUME_TAC))
   (MP_TAC o SPEC `j:num` o CONJUNCT1)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `x:tls_ext`)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `FST(e:tls_ext)`
    then REWRITE_TAC[GSYM th] THEN ASSUME_TAC(SYM th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP S2N_EXTENSION_LIST_PARSE_ENTRY_DATA) THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`es:tls_exts`; `j:num`]
    S2N_EXTENSION_LIST_PARSE_TLS_LIST_EL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_EXTENSION_LIST_PARSE_LENGTH_EXTENSION] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Facts for the iterations of the loop (the bytes of the next extension in  *)
(* the block and the offsets of its fields), a version of                    *)
(* S2N_SUBROUTINE_SIM_TAC with extra rewrites that fails visibly when a side *)
(* condition is not proved, and lemmas about the values that the code        *)
(* computes (pointers into the stack that are not NULL, the ids from the     *)
(* table data_s2n_extension_ianas_to_ids, the slot of an id, the 16-bit      *)
(* counter of supported extensions).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_EXTENSION_LIST_PARSE_SUB_LIST_APPEND_LEFT = prove
 (`!(l1:A list) l2 k m.
     k + m <= LENGTH l1 ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k,m) l1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC; CONS_11] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_SUB_LIST_MID = prove
 (`!(p:A list) x q k m.
     LENGTH p = k /\ LENGTH x = m
     ==> SUB_LIST(k,m) (APPEND p (APPEND x q)) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A list`; `APPEND x (q:A list)`; `0`; `m:num`]
    S2N_EXTENSION_LIST_PARSE_SUB_LIST_APPEND_RIGHT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]);;

let S2N_EXTENSION_LIST_PARSE_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n k m.
     k + m <= n /\ j + n <= LENGTH l
     ==> SUB_LIST(k,m) (SUB_LIST(j,n) l) = SUB_LIST(j + k,m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `j:num`; `n:num`]
    S2N_EXTENSION_LIST_PARSE_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,j) (l:A list)) = j /\
                LENGTH(SUB_LIST(j,n) (l:A list)) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o
    LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_SUB_LIST_APPEND_RIGHT] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_ITER_FACTS = prove
 (`!l n es tail i t d off.
    2 + n <= LENGTH(l:byte list) /\
    SUB_LIST(2,n) l = APPEND (tls_list tls_extension es) tail /\
    ALL tls_extension_wf es /\ i < LENGTH es /\ EL i es = (t,d) /\
    LENGTH(tls_list tls_extension (SUB_LIST(0,i) es)) = off
    ==> off + 4 + LENGTH d <= n /\ LENGTH d < 65536 /\
        LENGTH(tls_list tls_extension (SUB_LIST(0,i + 1) es)) =
        off + 4 + LENGTH d /\
        tls_num(SUB_LIST(2 + off,2) l) = val t /\
        tls_num(SUB_LIST(2 + off + 2,2) l) = LENGTH d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`es:tls_exts`; `i:num`] S2N_EXTENSION_LIST_PARSE_TLS_LIST_EL)
  THEN ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_EXTENSION] THEN
  ABBREV_TAC `R = tls_list tls_extension
                   (SUB_LIST(i + 1,LENGTH es - (i + 1)) es)` THEN
  ABBREV_TAC `P = tls_list tls_extension (SUB_LIST(0,i) es)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_extension_wf(t,d)` MP_TAC THENL
   [UNDISCH_TAC `EL i es = (t:int16,d:byte list)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `ALL tls_extension_wf es` THEN
    REWRITE_TAC[GSYM ALL_EL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[tls_extension_wf; tls_bounded] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `SUB_LIST(2,n) (l:byte list) =
    APPEND P (APPEND (tls_u16 t)
     (APPEND (tls_uint 2 (LENGTH(d:byte list))) (APPEND d (APPEND R tail))))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM APPEND_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `n = off + 4 + LENGTH(d:byte list) +
                LENGTH(R:byte list) + LENGTH(tail:byte list)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:byte list->num` (ASSUME
     `SUB_LIST(2,n) (l:byte list) =
      APPEND P (APPEND (tls_u16 t)
       (APPEND (tls_uint 2 (LENGTH(d:byte list)))
        (APPEND d (APPEND R tail))))`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; LENGTH_TLS_U16;
                    LENGTH_TLS_UINT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_SUB_LIST_SNOC] THEN
    ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_TLS_LIST_APPEND;
      TLS_LIST_CLAUSES; APPEND_NIL; LENGTH_APPEND;
      S2N_EXTENSION_LIST_PARSE_LENGTH_EXTENSION] THEN ARITH_TAC;
    SUBGOAL_THEN `SUB_LIST(2 + off,2) (l:byte list) =
                  SUB_LIST(off,2) (SUB_LIST(2,n) l)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SUB_LIST_SUB_LIST THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM APPEND_ASSOC] THEN
    W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(rand(lhand w),`tls_u16 t`))
      SUBST1_TAC) THENL
     [MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SUB_LIST_MID THEN
      ASM_REWRITE_TAC[LENGTH_TLS_U16];
      REWRITE_TAC[tls_u16; TLS_NUM_TLS_UINT] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `t:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
      ARITH_TAC];
    SUBGOAL_THEN
     `SUB_LIST(2 + off + 2,2) (l:byte list) =
      SUB_LIST(off + 2,2) (SUB_LIST(2,n) l)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      REWRITE_TAC[ARITH_RULE `2 + off + 2 = 2 + (off + 2)`] THEN
      MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SUB_LIST_SUB_LIST THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM APPEND_ASSOC] THEN
    ONCE_REWRITE_TAC[APPEND_ASSOC] THEN
    W(fun (asl,w) -> SUBGOAL_THEN
      (mk_eq(rand(lhand w),`tls_uint 2 (LENGTH(d:byte list))`))
      SUBST1_TAC) THENL
     [MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SUB_LIST_MID THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_UINT];
      REWRITE_TAC[TLS_NUM_TLS_UINT] THEN MATCH_MP_TAC MOD_LT THEN
      ASM_ARITH_TAC]]);;

let S2N_EXTENSION_LIST_PARSE_SIM_TAC (lenth,execth,subth) extra =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC([C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] @ extra) THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    (fun (asl,w as gl) ->
       if is_imp w && is_imp(lhand w) then
        (ANTS_TAC THENL
          [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
           ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
           TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
           (NONOVERLAPPING_TAC ORELSE
            DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
            DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
            (ASM_REWRITE_TAC extra THEN S2N_VAL_ARITH_TAC) ORELSE
            (PRINT_GOAL_TAC THEN
             FAIL_TAC "S2N_EXTENSION_LIST_PARSE_SIM_TAC: side condition"));
           ALL_TAC]) gl
       else ALL_TAC gl) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC extra THEN
    ARM_BIGSTEP_TAC execth sname' THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
       (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
      (PRINT_GOAL_TAC THEN FAIL_TAC
        "S2N_EXTENSION_LIST_PARSE_SIM_TAC: precondition not discharged");
      RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))];;

let S2N_EXTENSION_LIST_PARSE_SP_NONZERO = prove
 (`!sp:int64.
     aligned 16 (word_add sp (word 256))
     ==> ~(word_add sp (word 209) = word 0) /\
         ~(word_add sp (word 212) = word 0) /\
         ~(word_add sp (word 214) = word 0) /\
         ~(word_add sp (word 216) = word 0) /\
         ~(word_add sp (word 210) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (sp:int64) (word k) = word 0 <=>
                         sp = word_neg(word k)`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_READ16 = prove
 (`!(bdata:int64) rc m l k s.
     read (memory :> bytelist(word_add bdata (word rc),m)) s = l /\ k + 2 <= m
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add bdata (word(rc + k)))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(rc + k)) =
                         word_add (word_add bdata (word rc)) (word k)`] THEN
  MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_BYTES16 THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_BLOCK_READ16 = prove
 (`!(bdata:int64) rc m l k s.
     read (memory :> bytelist(word_add bdata (word rc),m)) s = l /\
     2 + k + 2 <= m
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add bdata (word((rc + 2) + k))))
                    s)) =
         tls_num(SUB_LIST(2 + k,2) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN
  MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_READ16 THEN EXISTS_TAC `m:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_BYTEREVERSE_VAL = prove
 (`!(x:int16) m. val(word_bytereverse x) = m ==> x = word_bytereverse(word m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL; WORD_BYTEREVERSE_BYTEREVERSE]);;

let S2N_EXTENSION_LIST_PARSE_BLOCK16_TAC sname k =
  let s = mk_var(sname,`:armstate`) in
  MP_TAC(SPECL [`bdata:int64`; `val(rc:int32)`;
                `val(wc:int32) - val(rc:int32)`; `l:byte list`; k; s]
    S2N_EXTENSION_LIST_PARSE_BLOCK_READ16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th' = REWRITE_RULE[WORD_VAL]
     (MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTEREVERSE_VAL th) in
    RULE_ASSUM_TAC(REWRITE_RULE[th'; WORD_BYTEREVERSE_BYTEREVERSE]) THEN
    ASSUME_TAC th');;

let S2N_EXTENSION_LIST_PARSE_ZX16 = prove
 (`!m. m < 65536 ==> word_zx(word m:int16):int32 = word m /\
                     word_zx(word m:int16):int64 = word m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_IDS_BYTE = prove
 (`!pc d i s.
     i < 60
     ==> read (memory :> bytes8(word(pc + d + i))) s =
         word((read (memory :> bytes(word(pc + d),60)) s DIV 2 EXP (8 * i)) MOD
              2 EXP 8)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2
    S2N_EXTENSION_LIST_PARSE_READ_BYTESN))]
  THEN REWRITE_TAC[ADD_ASSOC] THEN
  SUBST1_TAC(ISPECL [`pc + d:num`; `i:num`] (INST_TYPE [`:64`,`:N`] WORD_ADD))
  THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`word(pc + d):int64`; `60`; `i:num`; `1`; `s:armstate`]
    S2N_EXTENSION_LIST_PARSE_READ_SUB) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 60 ==> i + 1 <= 60`; MULT_CLAUSES]);;

let S2N_EXTENSION_LIST_PARSE_IDS = prove
 (`!pc s IDS.
     read (memory :> bytes(word(pc + data_s2n_extension_ianas_to_ids),60)) s =
     IDS /\
     (!i. i < 60 ==> word((IDS DIV 2 EXP (8 * i)) MOD 2 EXP 8):byte =
                     word(s2n_extension_id_gcc13_O2(word i)))
     ==> !i. i < 60
             ==> read (memory :> bytes8
                        (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
                 word(s2n_extension_id_gcc13_O2(word i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_IDS_BYTE]);;

let S2N_EXTENSION_LIST_PARSE_IDS_PURE = prove
 (`!pc s.
     (!i. i < 60
          ==> read (memory :> bytes8(word(pc + data_s2n_extension_ianas_to_ids
                                          + i))) s =
              word(s2n_extension_id_gcc13_O2(word i)))
     ==> !i. i < 60
             ==> word((read (memory :> bytes(word(pc +
                         data_s2n_extension_ianas_to_ids),60)) s
                       DIV 2 EXP (8 * i)) MOD 2 EXP 8):byte =
                 word(s2n_extension_id_gcc13_O2(word i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM S2N_EXTENSION_LIST_PARSE_IDS_BYTE]);;

let S2N_EXTENSION_LIST_PARSE_NONZERO = prove
 (`!(b:int64) k. val b + k < 2 EXP 64 /\ ~(b = word 0)
                 ==> ~(word_add b (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
    DIMINDEX_64] THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_W0_16 = prove
 (`!s (t:int16).
     read X0 s = word_zx(word_zx t:int32) ==> read (W0 :> bottom_16) s = t`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
  CONV_TAC WORD_BLAST);;

let S2N_EXTENSION_LIST_PARSE_SLOTS_EQ = prove
 (`!list k0 s s'.
     k0 <= 21 /\
     read (memory :> bytes(list,32 * k0)) s' =
     read (memory :> bytes(list,32 * k0)) s /\
     read (memory :> bytes(word_add list (word(32 * k0 + 32)),640 - 32 * k0))
          s' =
     read (memory :> bytes(word_add list (word(32 * k0 + 32)),640 - 32 * k0))
          s
     ==> !k. k < 21 /\ ~(k = k0)
             ==> read (memory :> bytes(word_add list (word(32 * k)),32)) s' =
                 read (memory :> bytes(word_add list (word(32 * k)),32)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `k < k0` THENL
   [MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_READ_SUB_EQ THEN
    EXISTS_TAC `32 * k0` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_add (list:int64) (word(32 * k)) =
                word_add (word_add list (word(32 * k0 + 32)))
                         (word(32 * k - (32 * k0 + 32)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_READ_SUB_EQ THEN
  EXISTS_TAC `640 - 32 * k0` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_ENTRIES_FORWARD = prove
 (`!list base es i s TB TA.
     i < LENGTH es /\ s2n_extensions_distinct_gcc13_O2 es /\
     s2n_extension_list_parse_entries list base es i s /\
     read (memory :> bytes(list,32 * s2n_extension_id_gcc13_O2(FST(EL i es))))
          s = TB /\
     read (memory :> bytes(word_add list
            (word(32 * s2n_extension_id_gcc13_O2(FST(EL i es)) + 32)),
            640 - 32 * s2n_extension_id_gcc13_O2(FST(EL i es)))) s = TA
     ==> !s'. read (memory :> bytes(list,
                32 * s2n_extension_id_gcc13_O2(FST(EL i es)))) s' = TB /\
              read (memory :> bytes(word_add list
                (word(32 * s2n_extension_id_gcc13_O2(FST(EL i es)) + 32)),
                640 - 32 * s2n_extension_id_gcc13_O2(FST(EL i es)))) s' = TA /\
              (MEM (FST(EL i es)) s2n_supported_extensions_gcc13_O2
               ==> s2n_parsed_extension_gcc13_O2
                    (word_add list
                      (word(32 * s2n_extension_id_gcc13_O2(FST(EL i es)))))
                    (word_add base
                      (word(LENGTH(tls_list tls_extension (SUB_LIST(0,i) es)) +
                            4)))
                    (EL i es)
                    (LENGTH(FILTER
                      (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                      (SUB_LIST(0,i) es)))
                    s')
              ==> s2n_extension_list_parse_entries list base es (i + 1) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s':armstate` THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_ENTRIES_STEP THEN
  EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SLOTS_EQ THEN
  ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_ID]);;

let S2N_EXTENSION_LIST_PARSE_SHL5 = prove
 (`!k. k < 256
       ==> word_shl (word_zx (word_zx (word k:byte):int32):int64) 5 =
           word(32 * k):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `k MOD 256 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k MOD 4294967296 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `k MOD 18446744073709551616 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REFL_TAC);;

let S2N_EXTENSION_LIST_PARSE_ZERO_SLOT = prove
 (`!(p:int64) s.
     read (memory :> bytes(p,32)) s = 0
     ==> read (memory :> bytes64 p) s = word 0 /\
         read (memory :> bytes(word_add p (word 28),4)) s = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_READ_BYTESN] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_READ_SUB; ARITH_RULE `0 + 8 <= 32`;
               ARITH_RULE `28 + 4 <= 32`] THEN
  REWRITE_TAC[DIV_0; MOD_0]);;

let S2N_EXTENSION_LIST_PARSE_BYTE_OF_ZERO4 = prove
 (`!(a:int64) s. read (memory :> bytes(a,4)) s = 0
                 ==> read (memory :> bytes8 a) s = word 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_READ_BYTESN] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,1) = bytes(word_add p (word 0),1)`] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_READ_SUB; ARITH_RULE `0 + 1 <= 4`] THEN
  REWRITE_TAC[DIV_0; MOD_0]);;

let S2N_EXTENSION_LIST_PARSE_LENGTH_BOUND = prove
 (`!es. 4 * LENGTH es <= LENGTH(tls_list tls_extension es)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; TLS_LIST_CLAUSES; LENGTH_APPEND;
                  S2N_EXTENSION_LIST_PARSE_LENGTH_EXTENSION] THEN
  ASM_ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_NSUP_LE = prove
 (`!es i. LENGTH(FILTER (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                        (SUB_LIST(0,i) (es:tls_exts))) <= i`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `LENGTH(SUB_LIST(0,i) (es:tls_exts))` THEN
  REWRITE_TAC[LENGTH_FILTER; LENGTH_SUB_LIST] THEN ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_X21 = prove
 (`!m. m + 1 < 65536
       ==> word_zx(word_and
                    (word_zx(word_zx(word_add (word_zx (word m:int64):int32)
                                              (word 1)):int64):int32)
                    (word 65535):int32):int64 = word(m + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_zx (word m:int64):int32 = word m` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_64] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD; WORD_ZX_ZX_32_64] THEN
  REWRITE_TAC[ARITH_RULE `65535 = 2 EXP 16 - 1`; WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `m + 1 < 2 EXP 16 /\ m + 1 < 2 EXP 32` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

let S2N_EXTENSION_LIST_PARSE_ZX4 = prove
 (`!t:int16. word_zx(word_zx(word_zx(word_zx t:int32):int64):int32):int16 = t`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_EXTENSION_LIST_PARSE_ZX_WIRE = prove
 (`!m. m < 65536 ==> word_zx(word_zx(word m:int64):int32):int16 = word m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16;
    DIMINDEX_32; DIMINDEX_64] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `m < 2 EXP 16 /\ m < 2 EXP 32 /\ m < 2 EXP 64` STRIP_ASSUME_TAC
  THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The loop invariant at the loop head (pc + 0x44c30) for i extensions read: *)
(* the callee-saved registers in the frame, the local stuffer over the block *)
(* at stackpointer + 216 with the read cursor after the encodings of the     *)
(* first i extensions, the counter of supported extensions in W21, the outer *)
(* stuffer after the block, and the entries of the first i extensions. The   *)
(* body of an iteration (BODY) goes from the loop head to the test of the    *)
(* loop (pc + 0x44cc0) for an extension that is there and is accepted.       *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_list_parse_inv = `\i s.
  read SP s = word_add stackpointer (word 128) /\
  read X29 s = word_add stackpointer (word 128) /\
  read X20 s = word_add stackpointer (word 216) /\
  read X22 s = list /\
  read X23 s = word_add stackpointer (word 212) /\
  read X24 s = word_add stackpointer (word 214) /\
  read X25 s = word_add stackpointer (word 209) /\
  read X21 s =
  word(LENGTH(FILTER (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                     (SUB_LIST(0,i) es))) /\
  read (memory :> bytes64(word_add stackpointer (word 128))) s = x29_init /\
  read (memory :> bytes64(word_add stackpointer (word 136))) s =
  returnaddress /\
  read (memory :> bytes64(word_add stackpointer (word 144))) s = x19_init /\
  read (memory :> bytes64(word_add stackpointer (word 152))) s = x20_init /\
  read (memory :> bytes64(word_add stackpointer (word 160))) s = x21_init /\
  read (memory :> bytes64(word_add stackpointer (word 168))) s = x22_init /\
  read (memory :> bytes64(word_add stackpointer (word 176))) s = x23_init /\
  read (memory :> bytes64(word_add stackpointer (word 184))) s = x24_init /\
  read (memory :> bytes64(word_add stackpointer (word 192))) s = x25_init /\
  read (memory :> bytes64(word_add stackpointer (word 216))) s =
  word_add bdata (word(val(rc:int32) + 2)) /\
  read (memory :> bytes32(word_add stackpointer (word 224))) s = word n /\
  read (memory :> bytes32(word_add stackpointer (word 240))) s =
  word(LENGTH(tls_list tls_extension (SUB_LIST(0,i) es))) /\
  read (memory :> bytes32(word_add stackpointer (word 244))) s = word n /\
  read (memory :> bytes32(word_add stuffer (word 24))) s =
  word(val rc + 2 + n) /\
  read (memory :> bytes8(word_add stuffer (word 36))) s =
  word_or fl (word 4) /\
  read (memory :> bytes64(word_add list (word 672))) s =
  word_add bdata (word(val rc + 2)) /\
  read (memory :> bytes32(word_add list (word 680))) s = word n /\
  read (memory :> bytes32(word_add list (word 684))) s = word 0 /\
  ~bit 0 (read (memory :> bytes8(word_add list (word 688))) s) /\
  s2n_extension_list_parse_entries list (word_add bdata (word(val rc + 2)))
    es i s /\
  read (memory :> bytelist(word_add bdata (word(val rc)),
                           val(wc:int32) - val rc)) s = l /\
  read (memory :> bytes(word(pc + data_s2n_extension_ianas_to_ids),60)) s =
  IDS /\
  read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
  read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
  read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
  word 0 /\
  read (memory :> bytes(ea,el)) s = ev`;;

let s2n_extension_list_parse_beta f x = rhs(concl(BETA_CONV(mk_comb(f,x))));;

let s2n_extension_list_parse_hyps =
 `aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
  aligned 16 (word_add stackpointer (word 256):int64) /\
  tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
  memmove_contract mmf ea el ev /\
  ALL (nonoverlapping (stackpointer,256))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_extension_ianas_to_ids),60;
       tlsb,libs2n_tls_size; ea,el] /\
  ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_extension_ianas_to_ids),60; ea,el] /\
  ~(stuffer = word 0) /\ ~(list = word 0) /\
  ~(bdata = word 0) /\ val(rc:int32) <= val(wc:int32) /\
  val wc <= val(bsize:int32) /\
  val bdata + val bsize < 2 EXP 64 /\ val list + 704 <= 2 EXP 64 /\
  ALL (nonoverlapping (stuffer,40))
   [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
    word(pc + got_memmove),8; word(pc + got_memset),8;
    word(pc + data_s_s2n_stack_traces_enabled),1;
    word(pc + data_s2n_extension_ianas_to_ids),60;
    stackpointer,256; tlsb,libs2n_tls_size;
    ea,el; bdata,val bsize; list,704] /\
  ALL (nonoverlapping (list,704))
   [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
    word(pc + got_memmove),8; word(pc + got_memset),8;
    word(pc + data_s_s2n_stack_traces_enabled),1;
    word(pc + data_s2n_extension_ianas_to_ids),60;
    stackpointer,256; tlsb,libs2n_tls_size;
    ea,el; bdata,val bsize] /\
  ALL (nonoverlapping (bdata,val bsize))
   [stackpointer,256; tlsb,libs2n_tls_size] /\
  LENGTH(l:byte list) = val wc - val rc /\ 2 + n <= LENGTH l /\
  n < 65536 /\
  SUB_LIST(2,n) l = APPEND (tls_list tls_extension es) tail /\
  ALL tls_extension_wf es /\ s2n_extensions_distinct_gcc13_O2 es /\
  (!i. i < 60 ==> word((IDS DIV 2 EXP (8 * i)) MOD 2 EXP 8):byte =
                  word(s2n_extension_id_gcc13_O2(word i)))`;;

let s2n_extension_list_parse_frame =
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X21; X30] ,,
   MAYCHANGE [memory :> bytes(list,704);
              memory :> bytes(tlsb,libs2n_tls_size);
              memory :> bytes(stackpointer,256)]`;;

let s2n_extension_list_parse_ensures pc1 pre pc2 post =
  let mk_pre pcn p =
    let s = `s:armstate` in
    mk_abs(s, list_mk_conj
      [`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`;
       mk_eq(`read PC s`,
             mk_comb(`word:num->int64`,
               mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral pcn)));
       s2n_extension_list_parse_beta p s]) in
  list_mk_comb(`ensures arm`,
   [mk_pre pc1 pre; mk_pre pc2 post; s2n_extension_list_parse_frame]);;

let s2n_extension_list_parse_inv_at itm =
  s2n_extension_list_parse_beta s2n_extension_list_parse_inv itm;;

let S2N_EXTENSION_LIST_PARSE_BODY_STMT =
  mk_imp(s2n_extension_list_parse_hyps,
   mk_forall(`i:num`, mk_imp(`i < LENGTH(es:tls_exts)`,
     s2n_extension_list_parse_ensures
      0x44c30 (s2n_extension_list_parse_inv_at `i:num`)
      0x44cc0 (s2n_extension_list_parse_inv_at `i + 1`))));;

let s2n_extension_list_parse_ru16_args st u bd bs rcv wcv =
 [st; u; bd; bs; rcv; wcv;
  mk_comb(mk_comb(`read:(armstate,int16)component->armstate->int16`,
    mk_binop
     `(:>):(armstate,int64->byte)component->(int64->byte,int16)component->
           (armstate,int16)component` `memory`
      (mk_comb(`bytes16:int64->(int64->byte,int16)component`,
        mk_binop `word_add:int64->int64->int64` bd
          (mk_comb(`word:num->int64`, mk_comb(`val:int32->num`, rcv)))))),
    `s:armstate`);
  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_EXTENSION_LIST_PARSE_BODY_TAC =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  let sim th = S2N_EXTENSION_LIST_PARSE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let ru16 = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rraw = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and iana = sim S2N_EXTENSION_LIST_PARSE_IANA
  and binit = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let mem_t = `MEM (t:int16) s2n_supported_extensions_gcc13_O2` in
  let x0_rewrite th0 =
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `read X0 s24`
      then ASSUME_TAC(REWRITE_RULE[th0] th) else NO_TAC) in
  let forward_tac =
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `TB:num`)) (concl th))) THEN
    ASM_REWRITE_TAC[] in
  let nsup_tm =
   `LENGTH(FILTER (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                  (SUB_LIST(0,i) (es:tls_exts)))` in
  let supported =
    x0_rewrite (ASSUME mem_t) THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) && rand(concl th) = `TS = 0`
      then ASSUME_TAC(MP th (ASSUME mem_t)) else NO_TAC) THEN
    ARM_STEPS_TAC ex (25--29) THEN
    SUBGOAL_THEN `s2n_extension_id_gcc13_O2 t < 256 /\
                  s2n_extension_id_gcc13_O2 t < 21`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[S2N_EXTENSION_LIST_PARSE_ID;
                    ARITH_RULE `x < 21 ==> x < 256`];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_LIST_PARSE_SHL5
      (ASSUME `s2n_extension_id_gcc13_O2 t < 256`)]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `TS:num`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP S2N_EXTENSION_LIST_PARSE_ZERO_SLOT) THEN
    ARM_STEPS_TAC ex (30--38) THEN
    SUBGOAL_THEN `read W2 s38 = word(LENGTH(d:byte list))` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
      ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_ZX16];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(word_add list (word(32 * s2n_extension_id_gcc13_O2 t)):int64 =
        word 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_NONZERO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(list:int64) + 704 <= 2 EXP 64` THEN
      UNDISCH_TAC `s2n_extension_id_gcc13_O2 t < 21` THEN ARITH_TAC;
      ALL_TAC] THEN
    binit []
     [`word_add list (word(32 * s2n_extension_id_gcc13_O2 t)):int64`;
      `word_add bdata (word ((val(rc:int32) + 2) + off + 4)):int64`;
      `word(LENGTH(d:byte list)):int32`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] 39 THEN
    ARM_STEPS_TAC ex (40--41) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     (mk_conj(mk_eq(`LENGTH(FILTER
                       (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                       (SUB_LIST(0,i + 1) (es:tls_exts)))`,
                    mk_binop `(+):num->num->num` nsup_tm `1`),
              mk_binop `(<):num->num->bool`
               (mk_binop `(+):num->num->num` nsup_tm `1`) `65536`))
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_SUB_LIST_SNOC;
                     FILTER_APPEND] THEN
        ASM_REWRITE_TAC[FILTER; LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
        MP_TAC(SPECL [`es:tls_exts`; `i:num`]
          S2N_EXTENSION_LIST_PARSE_NSUP_LE) THEN
        MP_TAC(SPEC `es:tls_exts` S2N_EXTENSION_LIST_PARSE_LENGTH_BOUND) THEN
        MP_TAC(AP_TERM `LENGTH:byte list->num` (ASSUME
          `SUB_LIST(2,n) l = APPEND (tls_list tls_extension es) tail`)) THEN
        REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN
        UNDISCH_TAC `i < LENGTH(es:tls_exts)` THEN
        UNDISCH_TAC `n < 65536` THEN
        UNDISCH_TAC `2 + n <= LENGTH(l:byte list)` THEN
        ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_X21; ADD_ASSOC] THEN
    forward_tac THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTE_OF_ZERO4 o check (fun th ->
      is_eq(concl th) && rand(concl th) = `0` &&
      can (find_term ((=) `word 28:int64`)) (lhand(concl th)))) THEN
    REWRITE_TAC[s2n_parsed_extension_gcc13_O2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_ZX4] THEN
    MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_ZX_WIRE THEN ASM_ARITH_TAC
  and unsupported =
    x0_rewrite (ASSUME(mk_neg mem_t)) THEN
    ARM_STEPS_TAC ex (25--26) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_SUB_LIST_SNOC; FILTER_APPEND] THEN
      ASM_REWRITE_TAC[FILTER; APPEND_NIL];
      REWRITE_TAC[ADD_ASSOC];
      forward_tac] in
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `t:int16` (X_CHOOSE_THEN `d:byte list` ASSUME_TAC)
   (ISPEC `EL i (es:tls_exts)` PAIR_SURJECTIVE) THEN
  ABBREV_TAC `off = LENGTH(tls_list tls_extension (SUB_LIST(0,i) es))` THEN
  MP_TAC(SPECL [`l:byte list`; `n:num`; `es:tls_exts`; `tail:byte list`;
                `i:num`; `t:int16`; `d:byte list`; `off:num`]
    S2N_EXTENSION_LIST_PARSE_ITER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP S2N_EXTENSION_LIST_PARSE_SP_NONZERO) THEN
  SUBGOAL_THEN
   `n < 2 EXP 32 /\ val(rc:int32) + 2 + n <= val(wc:int32) /\
    val rc + 2 + n <= val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add bdata (word(val(rc:int32) + 2)):int64) =
    val bdata + val rc + 2 /\
    ~(word_add bdata (word(val(rc:int32) + 2)):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(val(bdata:int64) + (val(rc:int32) + 2) MOD 2 EXP 64)
                  MOD 2 EXP 64 = val bdata + val rc + 2` SUBST1_TAC THENL
     [SUBGOAL_THEN `(val(rc:int32) + 2) MOD 2 EXP 64 = val rc + 2`
      SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ADD_ASSOC] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word off:int32) = off /\ val(word n:int32) = n /\
    val(word(off + 2):int32) = off + 2 /\
    val(word(off + 4):int32) = off + 4 /\
    val(word(LENGTH(d:byte list)):int32) = LENGTH d /\
    ~(n < off + 2) /\ ~(n < (off + 2) + 2) /\ ~(n < (off + 4) + LENGTH d)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add bdata (word ((val(rc:int32) + 2) + off + 4)):int64 =
                  word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_NONZERO THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `val(bdata:int64) + val(bsize:int32) < 2 EXP 64` THEN
    UNDISCH_TAC `val(rc:int32) + 2 + n <= val(bsize:int32)` THEN
    UNDISCH_TAC `off + 4 + LENGTH(d:byte list) <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0] o check (fun th ->
    is_neg(concl th) &&
    can (term_match []
      `word_add bdata (word ((val(rc:int32) + 2) + off + 4)):int64 = word 0`)
        (dest_neg(concl th)))) THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 t <= 21` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_ID]; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC
   `TB = read (memory :> bytes(list,32 * s2n_extension_id_gcc13_O2 t)) s0`
  THEN
  ABBREV_TAC `TA = read (memory :> bytes(word_add list
    (word(32 * s2n_extension_id_gcc13_O2 t + 32)),
     640 - 32 * s2n_extension_id_gcc13_O2 t)) s0` THEN
  ABBREV_TAC `TS = read (memory :> bytes(word_add list
    (word(32 * s2n_extension_id_gcc13_O2 t)),32)) s0` THEN
  MP_TAC(SPECL [`list:int64`; `word_add bdata (word(val(rc:int32) + 2)):int64`;
                `es:tls_exts`; `i:num`; `s0:armstate`; `TB:num`; `TA:num`]
    S2N_EXTENSION_LIST_PARSE_ENTRIES_FORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`list:int64`; `word_add bdata (word(val(rc:int32) + 2)):int64`;
                `es:tls_exts`; `i:num`; `s0:armstate`]
    S2N_EXTENSION_LIST_PARSE_ENTRIES_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC ex (1--4) THEN
  ru16 [] (s2n_extension_list_parse_ru16_args
    `word_add stackpointer (word 216):int64`
    `word_add stackpointer (word 212):int64`
    `word_add bdata (word(val(rc:int32) + 2)):int64` `word n:int32`
    `word off:int32` `word n:int32`) 5 THEN
  S2N_EXTENSION_LIST_PARSE_BLOCK16_TAC "s5" `off:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]) THEN
  ARM_STEPS_TAC ex (6--10) THEN
  ru16 [] (s2n_extension_list_parse_ru16_args
    `word_add stackpointer (word 216):int64`
    `word_add stackpointer (word 214):int64`
    `word_add bdata (word(val(rc:int32) + 2)):int64` `word n:int32`
    `word(off + 2):int32` `word n:int32`) 11 THEN
  S2N_EXTENSION_LIST_PARSE_BLOCK16_TAC "s11" `off + 2` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD;
    ARITH_RULE `(off + 2) + 2 = off + 4`]) THEN
  ARM_STEPS_TAC ex (12--16) THEN
  SUBGOAL_THEN `read W1 s16 = word(LENGTH(d:byte list))` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_ZX16];
    ALL_TAC] THEN
  rraw []
   [`word_add stackpointer (word 216):int64`;
    `word(LENGTH(d:byte list)):int32`;
    `word_add bdata (word(val(rc:int32) + 2)):int64`; `word(off + 4):int32`;
    `word n:int32`;
    `read (memory :> bytes8(word_add stackpointer (word 252))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 17 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]) THEN
  ARM_STEPS_TAC ex (18--23) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_EXTENSION_LIST_PARSE_W0_16 o
    check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read X0 s23`)) THEN
  MP_TAC(SPECL [`pc:num`; `s23:armstate`; `IDS:num`]
    S2N_EXTENSION_LIST_PARSE_IDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  iana [] [`t:int16`; `word_add stackpointer (word 209):int64`; `pc:num`;
           `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
           `ea:int64`; `el:num`; `ev:num`] 24 THEN
  ASM_CASES_TAC mem_t THENL [supported; unsupported];;

let S2N_EXTENSION_LIST_PARSE_BODY = prove
 (S2N_EXTENSION_LIST_PARSE_BODY_STMT, S2N_EXTENSION_LIST_PARSE_BODY_TAC);;

(* ------------------------------------------------------------------------- *)
(* The iteration that fails (FAIL): from the loop head after the extensions  *)
(* es, with a nonempty tail that is not an extension (too short for the 4    *)
(* bytes of the type and the length, or for the data) or is an extension     *)
(* whose supported type is in es, to the return of -1 with the error code.   *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_TLS_UINT2 = prove
 (`!h. LENGTH h = 2 ==> tls_uint 2 (tls_num h) = h`,
  MESON_TAC[TLS_UINT_TLS_NUM]);;

let S2N_EXTENSION_LIST_PARSE_SPLIT4 = prove
 (`!(l:A list) a b c.
     a + b + c <= LENGTH l
     ==> l = APPEND (SUB_LIST(0,a) l)
              (APPEND (SUB_LIST(a,b) l)
               (APPEND (SUB_LIST(a + b,c) l)
                (SUB_LIST(a + b + c,LENGTH l - (a + b + c)) l)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUB_LIST_LENGTH] THEN
  SUBGOAL_THEN `LENGTH(l:A list) = a + (b + (c + (LENGTH l - (a + b + c))))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES; ADD_ASSOC]);;

let S2N_EXTENSION_LIST_PARSE_GET_EXT_OK = prove
 (`!tail:byte list.
     4 + tls_num(SUB_LIST(2,2) tail) <= LENGTH tail
     ==> ?e r0. tls_get_extension tail = SOME(e,r0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `sz = tls_num(SUB_LIST(2,2) (tail:byte list))` THEN
  MAP_EVERY EXISTS_TAC
   [`(word(tls_num(SUB_LIST(0,2) tail)):int16,
      SUB_LIST(4,sz) (tail:byte list))`;
    `SUB_LIST(4 + sz,LENGTH tail - (4 + sz)) (tail:byte list)`] THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_GET_EXTENSION] THEN
  REWRITE_TAC[tls_extension_wf; tls_bounded;
              S2N_EXTENSION_LIST_PARSE_EXTENSION; LENGTH_SUB_LIST; tls_u16]
  THEN
  SUBGOAL_THEN `MIN sz (LENGTH(tail:byte list) - 4) = sz` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(2,2) (tail:byte list)) = 2 /\
                LENGTH(SUB_LIST(0,2) (tail:byte list)) = 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sz < 65536 /\ tls_num(SUB_LIST(0,2) (tail:byte list)) < 65536`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sz" THEN CONJ_TAC THEN
    W(MP_TAC o PART_MATCH lhand TLS_NUM_BOUND o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_16; MOD_LT;
               ARITH_RULE `2 EXP 16 = 65536`] THEN
  SUBGOAL_THEN `tls_uint 2 (tls_num(SUB_LIST(0,2) (tail:byte list))) =
                SUB_LIST(0,2) tail /\
                tls_uint 2 sz = SUB_LIST(2,2) (tail:byte list)`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "sz" THEN CONJ_TAC THEN
    MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_TLS_UINT2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tail:byte list`; `2`; `2`; `sz:num`]
    S2N_EXTENSION_LIST_PARSE_SPLIT4) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_ASSOC; GSYM APPEND_ASSOC] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SIMP_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_TAIL_SUB = prove
 (`!(l:byte list) n P tail off k m.
     SUB_LIST(2,n) l = APPEND P tail /\ LENGTH P = off /\
     2 + n <= LENGTH l /\ k + m <= LENGTH tail
     ==> SUB_LIST(k,m) tail = SUB_LIST(2 + off + k,m) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `off + LENGTH(tail:byte list) = n` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:byte list->num` (ASSUME
     `SUB_LIST(2,n) l = APPEND P (tail:byte list)`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:byte list`; `tail:byte list`; `k:num`; `m:num`]
    S2N_EXTENSION_LIST_PARSE_SUB_LIST_APPEND_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    can (term_match [] `SUB_LIST(2,n) (l:byte list)`) (lhand(concl th)))) THEN
  MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SUB_LIST_SUB_LIST THEN
  ASM_ARITH_TAC);;

let s2n_extension_list_parse_full_frame =
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(list,704);
              memory :> bytes(tlsb,libs2n_tls_size);
              memory :> bytes(stackpointer,256)]`;;

let s2n_extension_list_parse_ret =
  `read SP s = word_add stackpointer (word 256) /\
   read X29 s = x29_init /\ read X30 s = returnaddress /\
   read X19 s = x19_init /\ read X20 s = x20_init /\ read X21 s = x21_init /\
   read X22 s = x22_init /\ read X23 s = x23_init /\ read X24 s = x24_init /\
   read X25 s = x25_init`;;

let s2n_extension_list_parse_bad = `~(tail:byte list = []) /\
   (tls_get_extension tail = NONE \/
    ?e r0. tls_get_extension tail = SOME(e,r0) /\
           ~s2n_extensions_distinct_gcc13_O2 (APPEND es [e]))`;;

let S2N_EXTENSION_LIST_PARSE_FAIL_STMT =
  let s = `s:armstate` in
  let pre = mk_abs(s, list_mk_conj
      [`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`;
       `read PC s = word(pc + 0x44c30)`;
       s2n_extension_list_parse_beta
        (s2n_extension_list_parse_inv_at `LENGTH(es:tls_exts)`) s])
  and post = mk_abs(s, list_mk_conj
      [`read PC s = returnaddress`;
       `read X0 s = word 0xffffffff`;
       `read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
        word(if ?e r0. tls_get_extension tail = SOME(e,r0) /\
                       ~s2n_extensions_distinct_gcc13_O2 (APPEND es [e])
             then S2N_ERR_DUPLICATE_EXTENSION else S2N_ERR_BAD_MESSAGE)`;
       s2n_extension_list_parse_ret]) in
  mk_imp(list_mk_conj(conjuncts s2n_extension_list_parse_hyps @
                      conjuncts s2n_extension_list_parse_bad),
         list_mk_comb(`ensures arm`,
                      [pre; post; s2n_extension_list_parse_full_frame]));;

let S2N_EXTENSION_LIST_PARSE_FAIL_TAC =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  let sim th = S2N_EXTENSION_LIST_PARSE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let ru16 = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rraw = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and iana = sim S2N_EXTENSION_LIST_PARSE_IANA in
  let cs = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
             S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
      (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let word_add32 = GSYM(INST_TYPE [`:32`,`:N`] WORD_ADD) in
  let finish = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] in
  let read1_steps =
    ARM_STEPS_TAC ex (1--4) THEN
    ru16 [] (s2n_extension_list_parse_ru16_args
      `word_add stackpointer (word 216):int64`
      `word_add stackpointer (word 212):int64`
      `word_add bdata (word(val(rc:int32) + 2)):int64` `word n:int32`
      `word off:int32` `word n:int32`) 5 in
  let read1 =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN read1_steps in
  let read2 =
    RULE_ASSUM_TAC(REWRITE_RULE[word_add32]) THEN ARM_STEPS_TAC ex (6--10) THEN
    ru16 [] (s2n_extension_list_parse_ru16_args
      `word_add stackpointer (word 216):int64`
      `word_add stackpointer (word 214):int64`
      `word_add bdata (word(val(rc:int32) + 2)):int64` `word n:int32`
      `word(off + 2):int32` `word n:int32`) 11 in
  let size_tac sz =
    S2N_EXTENSION_LIST_PARSE_BLOCK16_TAC "s11" `off + 2` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[word_add32;
      ARITH_RULE `(off + 2) + 2 = off + 4`]) THEN
    ARM_STEPS_TAC ex (12--16) THEN
    SUBGOAL_THEN (mk_eq(`read W1 s16`,mk_comb(`word:num->int32`,sz)))
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
      THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
      ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_ZX16];
      ALL_TAC] THEN
    rraw []
     [`word_add stackpointer (word 216):int64`; mk_comb(`word:num->int32`,sz);
      `word_add bdata (word(val(rc:int32) + 2)):int64`; `word(off + 4):int32`;
      `word n:int32`;
      `read (memory :> bytes8(word_add stackpointer (word 252))) s`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] 17 in
  (* (i): fewer than 2 bytes left for the type *)
  let case1 =
    SUBGOAL_THEN `n < off + 2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    read1 THEN ARM_STEPS_TAC ex [6] THEN run THEN finish
  (* (ii): fewer than 2 bytes left for the length *)
  and case2 =
    SUBGOAL_THEN `~(n < off + 2) /\ n < (off + 2) + 2` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    read1 THEN read2 THEN ARM_STEPS_TAC ex (12--14) THEN run THEN finish
  (* (iii): fewer bytes left than the length of the data *)
  and case3 =
    ABBREV_TAC `sz = tls_num(SUB_LIST(2,2) (tail:byte list))` THEN
    SUBGOAL_THEN `LENGTH(tail:byte list) < 4 + sz` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `tls_get_extension tail = NONE`)) THEN
      MP_TAC(SPEC `tail:byte list` S2N_EXTENSION_LIST_PARSE_GET_EXT_OK) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[option_DISTINCT; NOT_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(n < off + 2) /\ ~(n < (off + 2) + 2) /\ n < (off + 4) + sz /\
      sz < 65536 /\ val(word sz:int32) = sz /\
      tls_num(SUB_LIST(2 + off + 2,2) l) = sz`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC;
        EXPAND_TAC "sz" THEN
        W(MP_TAC o PART_MATCH lhand TLS_NUM_BOUND o lhand o snd) THEN
        REWRITE_TAC[LENGTH_SUB_LIST] THEN
        SUBGOAL_THEN `MIN 2 (LENGTH(tail:byte list) - 2) = 2` SUBST1_TAC THENL
         [ASM_ARITH_TAC; ARITH_TAC];
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
        EXPAND_TAC "sz" THEN
        W(MP_TAC o PART_MATCH lhand TLS_NUM_BOUND o lhand o snd) THEN
        REWRITE_TAC[LENGTH_SUB_LIST] THEN
        SUBGOAL_THEN `MIN 2 (LENGTH(tail:byte list) - 2) = 2` SUBST1_TAC THENL
         [ASM_ARITH_TAC; ARITH_TAC];
        EXPAND_TAC "sz" THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_TAIL_SUB THEN
        EXISTS_TAC `n:num` THEN
        EXISTS_TAC `tls_list tls_extension es` THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    read1 THEN read2 THEN size_tac `sz:num` THEN
    ARM_STEPS_TAC ex (18--19) THEN run THEN finish
  (* (iv): a well-formed extension of a supported type that is already there *)
  and case4 =
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `tls_get_extension tail`)) THEN
    X_CHOOSE_THEN `t:int16` (X_CHOOSE_THEN `d:byte list` SUBST_ALL_TAC)
     (ISPEC `e:tls_ext` PAIR_SURJECTIVE) THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_GET_EXTENSION] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`l:byte list`; `n:num`; `APPEND es [t:int16,d:byte list]`;
                  `r0:byte list`; `LENGTH(es:tls_exts)`; `t:int16`;
                  `d:byte list`; `off:num`]
      S2N_EXTENSION_LIST_PARSE_ITER_FACTS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_TLS_LIST_APPEND; TLS_LIST_CLAUSES;
        APPEND_NIL; ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; EL_APPEND; LT_REFL;
        SUB_REFL; EL; HD] THEN
      SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH] THEN
      ASM_REWRITE_TAC[GSYM APPEND_ASSOC] THEN ARITH_TAC;
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `val(word(LENGTH(d:byte list)):int32) = LENGTH d /\
      ~(n < off + 2) /\ ~(n < (off + 2) + 2) /\ ~(n < (off + 4) + LENGTH d)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(word_add bdata (word ((val(rc:int32) + 2) + off + 4)):int64 = word 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_NONZERO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(bdata:int64) + val(bsize:int32) < 2 EXP 64` THEN
      UNDISCH_TAC `val(rc:int32) + 2 + n <= val(bsize:int32)` THEN
      UNDISCH_TAC `off + 4 + LENGTH(d:byte list) <= n` THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0] o check (fun th ->
      is_neg(concl th) &&
      can (term_match []
        `word_add bdata (word ((val(rc:int32) + 2) + off + 4)):int64 = word 0`)
          (dest_neg(concl th)))) THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MP_TAC(SPECL [`list:int64`;
                  `word_add bdata (word(val(rc:int32) + 2)):int64`;
                  `es:tls_exts`; `s0:armstate`; `t:int16,d:byte list`]
      S2N_EXTENSION_LIST_PARSE_ENTRIES_DUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `s2n_extension_id_gcc13_O2 t < 21 /\
                  s2n_extension_id_gcc13_O2 t < 256`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[S2N_EXTENSION_LIST_PARSE_ID;
                    ARITH_RULE `x < 21 ==> x < 256`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(val(word_add (word_add bdata (word(val(rc:int32) + 2)))
          (word (LENGTH (tls_list tls_extension (SUB_LIST (0,j) es)) + 4))
          :int64) = 0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_EQ_0] THEN
      MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_NONZERO THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(bdata:int64) + val(bsize:int32) < 2 EXP 64` THEN
      UNDISCH_TAC `val(rc:int32) + 2 + n <= val(bsize:int32)` THEN
      UNDISCH_TAC
       `LENGTH (tls_list tls_extension (SUB_LIST (0,j) es)) + 4 <= off` THEN
      UNDISCH_TAC `off + LENGTH(tail:byte list) = n` THEN ARITH_TAC;
      ALL_TAC] THEN
    read1_steps THEN S2N_EXTENSION_LIST_PARSE_BLOCK16_TAC "s5" `off:num` THEN
    read2 THEN
    size_tac `LENGTH(d:byte list)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[word_add32]) THEN
    ARM_STEPS_TAC ex (18--23) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_EXTENSION_LIST_PARSE_W0_16 o
      check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read X0 s23`)) THEN
    MP_TAC(SPECL [`pc:num`; `s23:armstate`; `IDS:num`]
      S2N_EXTENSION_LIST_PARSE_IDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    iana [] [`t:int16`; `word_add stackpointer (word 209):int64`; `pc:num`;
             `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
             `ea:int64`; `el:num`; `ev:num`] 24 THEN
    ARM_STEPS_TAC ex (25--29) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_LIST_PARSE_SHL5
      (ASSUME `s2n_extension_id_gcc13_O2 t < 256`)]) THEN
    ARM_STEPS_TAC ex (30--32) THEN
    run THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `p ==> (word a:int32 = word(if p then a else b))`)
    THEN MAP_EVERY EXISTS_TAC [`t:int16,d:byte list`; `r0:byte list`] THEN
    ASM_REWRITE_TAC[] in
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[SUB_LIST_LENGTH] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ABBREV_TAC `off = LENGTH(tls_list tls_extension es)` THEN
  SUBGOAL_THEN `off + LENGTH(tail:byte list) = n` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:byte list->num` (ASSUME
     `SUB_LIST(2,n) l = APPEND (tls_list tls_extension es) tail`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP S2N_EXTENSION_LIST_PARSE_SP_NONZERO) THEN
  SUBGOAL_THEN
   `n < 2 EXP 32 /\ val(rc:int32) + 2 + n <= val(wc:int32) /\
    val rc + 2 + n <= val(bsize:int32) /\ ~(LENGTH(tail:byte list) = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_REWRITE_TAC[LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add bdata (word(val(rc:int32) + 2)):int64) =
    val bdata + val rc + 2 /\
    ~(word_add bdata (word(val(rc:int32) + 2)):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(val(bdata:int64) + (val(rc:int32) + 2) MOD 2 EXP 64)
                  MOD 2 EXP 64 = val bdata + val rc + 2` SUBST1_TAC THENL
     [SUBGOAL_THEN `(val(rc:int32) + 2) MOD 2 EXP 64 = val rc + 2`
      SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ADD_ASSOC] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word off:int32) = off /\ val(word n:int32) = n /\
    val(word(off + 2):int32) = off + 2 /\ val(word(off + 4):int32) = off + 4`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e:tls_ext` (X_CHOOSE_THEN `r0:byte list`
     STRIP_ASSUME_TAC)) o check (is_disj o concl)) THENL
   [ASM_CASES_TAC `LENGTH(tail:byte list) < 2` THENL
     [case1;
      ASM_CASES_TAC `LENGTH(tail:byte list) < 4` THENL [case2; case3]];
    case4];;

let S2N_EXTENSION_LIST_PARSE_FAIL = prove
 (S2N_EXTENSION_LIST_PARSE_FAIL_STMT, S2N_EXTENSION_LIST_PARSE_FAIL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The back edge of the loop (BACK, from the test to the loop head while     *)
(* bytes are left) and its exit (EXIT, from the test to the return of 0 when *)
(* the block is used up), with the entries of the table kept by the steps    *)
(* that do not write them.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_ENTRIES_KEEP = prove
 (`!list base es i s T.
     s2n_extension_list_parse_entries list base es i s /\
     read (memory :> bytes(list,672)) s = T
     ==> !s'. read (memory :> bytes(list,672)) s' = T
              ==> s2n_extension_list_parse_entries list base es i s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s':armstate` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `i:num`;
                `s:armstate`; `s':armstate`]
    S2N_EXTENSION_LIST_PARSE_ENTRIES_EQ) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_READ_SUB_EQ THEN
    EXISTS_TAC `672` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

let S2N_EXTENSION_LIST_PARSE_KEEP_TAC =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) ->
      try fst(dest_const(fst(strip_comb(concl th)))) =
          "s2n_extension_list_parse_entries"
      with Failure _ -> false) asl) in
    let args = snd(strip_comb(concl th)) in
    let list = el 0 args and s = el 4 args in
    let tm = list_mk_comb(`read:(armstate,num)component->armstate->num`,
      [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                          (int64->byte,num)component->(armstate,num)component`,
                       `memory`),
        mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                mk_pair(list,`672`))); s]) in
    let tv = mk_var("TALL",`:num`) in
    ABBREV_TAC (mk_eq(tv,tm)) THEN
    MP_TAC(SPECL (args @ [tv]) S2N_EXTENSION_LIST_PARSE_ENTRIES_KEEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_EXTENSION_LIST_PARSE_KEPT_TAC =
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `TALL:num`)) (concl th))) THEN
  ASM_REWRITE_TAC[];;

let S2N_EXTENSION_LIST_PARSE_NE32 = prove
 (`!a b. a < b /\ b < 2 EXP 32
         ==> ~(val(word_sub (word b:int32) (word a)) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `a MOD 2 EXP 32 = a /\ b MOD 2 EXP 32 = b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_EXTENSION_LIST_PARSE_BACK_STMT =
  mk_imp(s2n_extension_list_parse_hyps,
   mk_forall(`i:num`, mk_imp(
     `LENGTH(tls_list tls_extension (SUB_LIST(0,i) (es:tls_exts))) < n`,
     s2n_extension_list_parse_ensures
      0x44cc0 (s2n_extension_list_parse_inv_at `i:num`)
      0x44c30 (s2n_extension_list_parse_inv_at `i:num`))));;

let S2N_EXTENSION_LIST_PARSE_BACK = prove
 (S2N_EXTENSION_LIST_PARSE_BACK_STMT,
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_EXTENSION_LIST_PARSE_KEEP_TAC THEN
  ARM_STEPS_TAC ex (1--2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  SUBGOAL_THEN `n < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`LENGTH(tls_list tls_extension (SUB_LIST(0,i) (es:tls_exts)))`;
                `n:num`] S2N_EXTENSION_LIST_PARSE_NE32) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC ex [3] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_EXTENSION_LIST_PARSE_KEPT_TAC);;

let S2N_EXTENSION_LIST_PARSE_PARSED_LIST = prove
 (`!list base es s.
     s2n_parsed_extensions_list_gcc13_O2 list base es s <=>
     s2n_extension_list_parse_entries list base es (LENGTH es) s /\
     read (memory :> bytes64(word_add list (word 672))) s = base /\
     read (memory :> bytes32(word_add list (word 680))) s =
     word(LENGTH(tls_list tls_extension es)) /\
     read (memory :> bytes32(word_add list (word 684))) s = word 0 /\
     ~bit 0 (read (memory :> bytes8(word_add list (word 688))) s) /\
     read (memory :> bytes16(word_add list (word 696))) s =
     word(LENGTH(FILTER (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                        es))`,
  REWRITE_TAC[s2n_parsed_extensions_list_gcc13_O2;
              s2n_extension_list_parse_entries; CONJ_ASSOC]);;

let S2N_EXTENSION_LIST_PARSE_OK_POST =
 `\s. read PC s = returnaddress /\ read X0 s = word 0 /\
   read (memory :> bytes32(word_add stuffer (word 24))) s =
   word(val(rc:int32) + 2 + n) /\
   read (memory :> bytes8(word_add stuffer (word 36))) s =
   word_or fl (word 4) /\
   s2n_parsed_extensions_list_gcc13_O2 list (word_add bdata (word(val rc + 2)))
     es s /\
   read SP s = word_add stackpointer (word 256) /\
   read X29 s = x29_init /\ read X30 s = returnaddress /\
   read X19 s = x19_init /\ read X20 s = x20_init /\ read X21 s = x21_init /\
   read X22 s = x22_init /\ read X23 s = x23_init /\ read X24 s = x24_init /\
   read X25 s = x25_init`;;

let S2N_EXTENSION_LIST_PARSE_EXIT_STMT =
  let s = `s:armstate` in
  let pre = mk_abs(s, list_mk_conj
      [`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`;
       `read PC s = word(pc + 0x44cc0)`;
       s2n_extension_list_parse_beta
        (s2n_extension_list_parse_inv_at `LENGTH(es:tls_exts)`) s]) in
  mk_imp(list_mk_conj(conjuncts s2n_extension_list_parse_hyps @
                      [`tail:byte list = []`]),
         list_mk_comb(`ensures arm`,
                      [pre; S2N_EXTENSION_LIST_PARSE_OK_POST;
                       s2n_extension_list_parse_full_frame]));;

let S2N_EXTENSION_LIST_PARSE_EXIT = prove
 (S2N_EXTENSION_LIST_PARSE_EXIT_STMT,
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[SUB_LIST_LENGTH] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  SUBGOAL_THEN `LENGTH(tls_list tls_extension es) = n /\
                LENGTH(FILTER
                  (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                              (es:tls_exts)) < 65536 /\ n < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`es:tls_exts`; `LENGTH(es:tls_exts)`]
      S2N_EXTENSION_LIST_PARSE_NSUP_LE) THEN
    MP_TAC(SPEC `es:tls_exts` S2N_EXTENSION_LIST_PARSE_LENGTH_BOUND) THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    MP_TAC(AP_TERM `LENGTH:byte list->num` (ASSUME
      `SUB_LIST(2,n) l = APPEND (tls_list tls_extension es) tail`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_LIST_LENGTH; LENGTH;
                    DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_EXTENSION_LIST_PARSE_KEEP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ARM_STEPS_TAC ex (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_PARSED_LIST] THEN
  CONJ_TAC THENL
   [S2N_EXTENSION_LIST_PARSE_KEPT_TAC;
    ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_ZX_WIRE]]);;

(* ------------------------------------------------------------------------- *)
(* The assembly of the loop with ENSURES_WHILE_UP_TAC over the extensions es *)
(* of the block, for the two cases of the decomposition of the block: all    *)
(* the block is extensions (the loop ends with the result 0), or the         *)
(* extensions are followed by a bad tail (the loop is followed by the        *)
(* failing iteration, also when es is empty).                                *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_list_parse_inv0 =
  vsubst [`[]:tls_exts`,`es:tls_exts`]
   (rhs(concl(BETA_CONV(mk_comb(s2n_extension_list_parse_inv,`0`)))));;

let S2N_EXTENSION_LIST_PARSE_ENTRIES_0 = prove
 (`!list base es es' s.
     s2n_extension_list_parse_entries list base es 0 s <=>
     s2n_extension_list_parse_entries list base es' 0 s`,
  REWRITE_TAC[s2n_extension_list_parse_entries; LT]);;

let S2N_EXTENSION_LIST_PARSE_WEAKEN = prove
 (`!P Q Q' C C'.
     ensures arm P Q C /\ (!s. Q s ==> Q' s) /\ C subsumed C'
     ==> ensures arm P Q' C'`,
  REWRITE_TAC[subsumed] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM_GEN THEN
  MAP_EVERY EXISTS_TAC [`C:armstate->armstate->bool`; `Q:armstate->bool`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_OFF_LT = prove
 (`!es i. i < LENGTH es
          ==> LENGTH(tls_list tls_extension (SUB_LIST(0,i) es)) + 4 <=
              LENGTH(tls_list tls_extension es)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`es:tls_exts`; `i:num`] S2N_EXTENSION_LIST_PARSE_TLS_LIST_EL)
  THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_EXTENSION_LIST_PARSE_LENGTH_EXTENSION] THEN
  ARITH_TAC);;

let S2N_EXTENSION_LIST_PARSE_FAIL_APPLY_TAC th =
  MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_WEAKEN THEN
  MAP_EVERY EXISTS_TAC [rand(rator(rand(concl th)));
                        s2n_extension_list_parse_full_frame] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC th THEN
    REWRITE_TAC[ALL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC];;

let S2N_EXTENSION_LIST_PARSE_LIFT_TAC th tm =
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC s2n_extension_list_parse_frame THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC;
    MP_TAC th THEN REWRITE_TAC[ALL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MATCH_MP_TAC o SPEC tm)]];;

let s2n_extension_list_parse_invk =
  rhs(concl(BETA_CONV(mk_comb(s2n_extension_list_parse_inv,
                              `LENGTH(es:tls_exts)`))));;

let S2N_EXTENSION_LIST_PARSE_INIT_INV_TAC =
  ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUB_LIST_CLAUSES]) THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES] THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term ((=) `s2n_extension_list_parse_entries`)) (concl th)
    then MATCH_ACCEPT_TAC
          (ONCE_REWRITE_RULE[S2N_EXTENSION_LIST_PARSE_ENTRIES_0] th)
    else NO_TAC);;

let S2N_EXTENSION_LIST_PARSE_GOOD_LOOP_TAC =
  let body = REWRITE_RULE[APPEND_NIL]
    (INST [`[]:byte list`,`tail:byte list`] S2N_EXTENSION_LIST_PARSE_BODY)
  and back = REWRITE_RULE[APPEND_NIL]
    (INST [`[]:byte list`,`tail:byte list`] S2N_EXTENSION_LIST_PARSE_BACK)
  and exit = REWRITE_RULE[APPEND_NIL]
    (INST [`[]:byte list`,`tail:byte list`] S2N_EXTENSION_LIST_PARSE_EXIT) in
  SUBGOAL_THEN `s2n_get_extension_list_gcc13_O2 l =
                SOME(es,SUB_LIST(2 + n,LENGTH l - (2 + n)) l)` ASSUME_TAC
  THENL
   [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) o
      check (fun th -> is_eq(concl th) && lhand(concl th) = `l:byte list`))
    THEN MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_GOOD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `LENGTH(es:tls_exts)` `pc + 0x44c30` `pc + 0x44cc0`
    s2n_extension_list_parse_inv THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LENGTH_EQ_NIL] THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TLS_LIST_CLAUSES]) THEN
    UNDISCH_TAC `LENGTH(SUB_LIST(2,n) (l:byte list)) = n` THEN
    ASM_REWRITE_TAC[LENGTH];
    S2N_EXTENSION_LIST_PARSE_INIT_INV_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    S2N_EXTENSION_LIST_PARSE_LIFT_TAC body `i:num` THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    S2N_EXTENSION_LIST_PARSE_LIFT_TAC back `i:num` THEN
    MP_TAC(SPECL [`es:tls_exts`; `i:num`] S2N_EXTENSION_LIST_PARSE_OFF_LT) THEN
    MP_TAC(AP_TERM `LENGTH:byte list->num` (ASSUME
      `SUB_LIST(2,n) l = tls_list tls_extension es`)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_WEAKEN THEN
    MAP_EVERY EXISTS_TAC [S2N_EXTENSION_LIST_PARSE_OK_POST;
                          s2n_extension_list_parse_full_frame] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC exit THEN REWRITE_TAC[ALL] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
      X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      SUBSUMED_MAYCHANGE_TAC]];;

let S2N_EXTENSION_LIST_PARSE_BAD_LOOP_TAC =
  MP_TAC(SPECL [`SUB_LIST(0,2) (l:byte list)`; `SUB_LIST(2,n) (l:byte list)`;
                `SUB_LIST(2 + n,LENGTH l - (2 + n)) (l:byte list)`;
                `es:tls_exts`; `tail:byte list`]
    S2N_EXTENSION_LIST_PARSE_BAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o
    check (fun th -> is_eq(concl th) && lhand(concl th) = `l:byte list`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `es:tls_exts = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    S2N_EXTENSION_LIST_PARSE_FAIL_APPLY_TAC (REWRITE_RULE[LENGTH]
      (INST [`[]:tls_exts`,`es:tls_exts`] S2N_EXTENSION_LIST_PARSE_FAIL));
    ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `LENGTH(es:tls_exts)` `pc + 0x44c30` `pc + 0x44cc0`
    s2n_extension_list_parse_inv THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_EQ_NIL];
    S2N_EXTENSION_LIST_PARSE_INIT_INV_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    S2N_EXTENSION_LIST_PARSE_LIFT_TAC
      S2N_EXTENSION_LIST_PARSE_BODY `i:num` THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    S2N_EXTENSION_LIST_PARSE_LIFT_TAC
      S2N_EXTENSION_LIST_PARSE_BACK `i:num` THEN
    MP_TAC(SPECL [`es:tls_exts`; `i:num`] S2N_EXTENSION_LIST_PARSE_OFF_LT) THEN
    MP_TAC(AP_TERM `LENGTH:byte list->num` (ASSUME
      `SUB_LIST(2,n) l = APPEND (tls_list tls_extension es) tail`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
    ENSURES_SEQUENCE_TAC `pc + 0x44c30` s2n_extension_list_parse_invk THEN
    CONJ_TAC THENL
     [S2N_EXTENSION_LIST_PARSE_LIFT_TAC
        S2N_EXTENSION_LIST_PARSE_BACK `LENGTH(es:tls_exts)` THEN
      MP_TAC(AP_TERM `LENGTH:byte list->num` (ASSUME
        `SUB_LIST(2,n) l = APPEND (tls_list tls_extension es) tail`)) THEN
      MP_TAC(REWRITE_RULE[GSYM LENGTH_EQ_NIL]
        (ASSUME `~(tail:byte list = [])`)) THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; SUB_LIST_LENGTH] THEN ARITH_TAC;
      S2N_EXTENSION_LIST_PARSE_FAIL_APPLY_TAC S2N_EXTENSION_LIST_PARSE_FAIL]];;

let S2N_EXTENSION_LIST_PARSE_LOOP_TAC =
  MP_TAC(SPEC `SUB_LIST(2,n) (l:byte list)` S2N_EXTENSION_LIST_PARSE_DECOMPOSE)
  THEN DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `es:tls_exts` (MAP_EVERY ASSUME_TAC o CONJUNCTS))
    (X_CHOOSE_THEN `es:tls_exts` (X_CHOOSE_THEN `tail:byte list`
      (MAP_EVERY ASSUME_TAC o CONJUNCTS)))) THENL
   [S2N_EXTENSION_LIST_PARSE_GOOD_LOOP_TAC;
    S2N_EXTENSION_LIST_PARSE_BAD_LOOP_TAC];;

(* ------------------------------------------------------------------------- *)
(* The start of the proof (the hypotheses, the preserved registers and pure  *)
(* facts from the precondition), and the start of the code: the checks for   *)
(* NULL, memset of the 21 entries and the call of s2n_stuffer_read_uint16    *)
(* for the length of the block.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_EXTENSION_LIST_PARSE_MAIN_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `list:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`; `l:byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 256 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    MP_TAC rest);;

let S2N_EXTENSION_LIST_PARSE_MAIN_PRESERVE_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  GHOST_INTRO_TAC `IDS:num`
   `read (memory :> bytes(word(pc + data_s2n_extension_ianas_to_ids),60))` THEN
  S2N_EXTENSION_LIST_PARSE_PURE_TAC
   `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTELIST_LENGTH)) THEN
  S2N_EXTENSION_LIST_PARSE_PURE_TAC
   `!i. i < 60 ==> word((IDS DIV 2 EXP (8 * i)) MOD 2 EXP 8):byte =
                   word(s2n_extension_id_gcc13_O2(word i))`
   (FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `IDS:num`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_IDS_PURE THEN ASM_REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_READ16_0 = prove
 (`!(a:int64) m l s.
     read (memory :> bytelist(a,m)) s = l /\ 2 <= m
     ==> val(word_bytereverse(read (memory :> bytes16 a) s)) =
         tls_num(SUB_LIST(0,2) l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `m:num`; `l:byte list`; `0`; `s:armstate`]
    S2N_EXTENSION_LIST_PARSE_BYTES16) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

let S2N_EXTENSION_LIST_PARSE_MEMSET_ZERO = prove
 (`!(a:int64) n s.
      (!i. i < n
           ==> read (memory :> bytes8 (word_add a (word i))) s =
               word_zx(word 0:int64))
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[WORD_ZX_0; READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_EXTENSION_LIST_PARSE_COPY24 = prove
 (`!(a:int64) b s.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_READ_BYTESN] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  SIMP_TAC[S2N_EXTENSION_LIST_PARSE_READ_SUB; ARITH_RULE `0 + 8 <= 24`;
           ARITH_RULE `8 + 4 <= 24`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_CHAIN_TAC =
  let is_read t = match t with
      Comb(Comb(Const("read",_),_),_) -> true | _ -> false in
  let is_copy th =
    let c = concl th in is_eq c && is_read(rand c) in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_copy th then
      FIRST_ASSUM(fun th2 ->
        if is_eq(concl th2) && lhand(concl th2) = rand(concl th) &&
           not(is_read(rand(concl th2)))
        then ASSUME_TAC(TRANS th th2) else NO_TAC)
    else NO_TAC));;

let S2N_EXTENSION_LIST_PARSE_NE32B = prove
 (`!a b. a < b /\ b < 2 EXP 32
         ==> ~(val(word_sub (word a:int32) (word b)) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `a MOD 2 EXP 32 = a /\ b MOD 2 EXP 32 = b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_EXTENSION_LIST_PARSE_WREG_TAC sname reg v =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                       [reg; s]), v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    ASM_SIMP_TAC[S2N_EXTENSION_LIST_PARSE_ZX16];
    ALL_TAC];;

let S2N_EXTENSION_LIST_PARSE_START_TAC =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--12) THEN S2N_PLT_TAC ex 12 THEN
  S2N_CALL_TAC "memset" ex
   [`list:int64`; `word 0:int64`; `word 672:int64`; `read X30 s`] 17 THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_EXTENSION_LIST_PARSE_MEMSET_ZERO o
    check (fun th ->
    is_forall(concl th) && can (find_term ((=) `672`)) (concl th))) THEN
  ARM_STEPS_TAC ex (18--21);;

let S2N_EXTENSION_LIST_PARSE_PROLOGUE_FINISH_TAC =
  REWRITE_TAC[SUB_LIST_CLAUSES; FILTER; LENGTH; TLS_LIST_CLAUSES] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[s2n_extension_list_parse_entries; LT] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  W(fun (asl,w) ->
    let s = rand(lhand w) in
    MP_TAC(SPECL [`list:int64`; `672`; `32 * k`; `32`; s]
      S2N_EXTENSION_LIST_PARSE_READ_SUB)) THEN
  ANTS_TAC THENL [UNDISCH_TAC `k < 21` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[DIV_0; MOD_0; EXP_EQ_0; ARITH_EQ];;

(* ------------------------------------------------------------------------- *)
(* The paths other than the loop: the NULL stuffer and the NULL list (error  *)
(* reports), a block longer than the bytes left (s2n_stuffer_raw_read        *)
(* fails), the common part of the other paths with a block (up to the test   *)
(* of the bytes left in the local stuffer) followed by the empty block (the  *)
(* count 0 stored) or the entry into the loop (PROLOGUE), and fewer than 2   *)
(* bytes, where the code of s2n_stuffer_read_uint16 and                      *)
(* s2n_stuffer_read_bytes is simulated (their statements allow the read      *)
(* cursor to change when they fail, but here it does not, and the function   *)
(* goes on with it).                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_UNWIND = prove
 (`!P (a:tls_exts) (b:byte list).
     (!es r. SOME(a,b) = SOME(es,r) ==> P es r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_SP_NONZERO2 = prove
 (`!sp:int64.
     aligned 16 (word_add sp (word 256))
     ==> ~(val(word_add sp (word 120)) = 0) /\
         ~(val(word_add sp (word 210)) = 0)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN CONJ_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (sp:int64) (word k) = word 0 <=>
                         sp = word_neg(word k)`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_HI2 = prove
 (`!b:int32. (&2 - &(val b):int = &(val(word_sub (word 2) b)) /\
              ~(val(word_sub (word 2) b) = 0)) <=> val b < 2`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`word 2:int32`; `b:int32`] S2N_WORD_HI_LEMMA) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let S2N_EXTENSION_LIST_PARSE_WREG0_TAC sname reg =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                       [reg; s]), `word 0:int32`)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_ZX_0];
    ALL_TAC];;

let S2N_EXTENSION_LIST_PARSE_COPY24_TAC =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
              DEPTH_CONV NUM_ADD_CONV) o
    MATCH_MP S2N_EXTENSION_LIST_PARSE_COPY24 o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    can (find_term ((=) `24`)) (rand(concl th)))) THEN
  S2N_EXTENSION_LIST_PARSE_CHAIN_TAC;;

let S2N_EXTENSION_LIST_PARSE_RUN_ALL_TAC run ths =
  let pcr = `read PC:armstate->int64` in
  let rec loop n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(pcr,rand w) in
      let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      if rand(concl th) = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC ths THEN loop (n - 1)) in
  loop 8;;

let S2N_EXTENSION_LIST_PARSE_NULL_TAC regs =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  MAP_EVERY (fun (n,r) -> ENSURES_PRESERVED_TAC n r) regs THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_EXTENSION_LIST_PARSE_SHORT_TAC =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  let sim th = S2N_EXTENSION_LIST_PARSE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let ru16 = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rraw = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  SUBGOAL_THEN `s2n_get_extension_list_gcc13_O2 l = NONE /\
                ~s2n_extension_list_duplicate_gcc13_O2 l` STRIP_ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`l:byte list`; `2`] SUB_LIST_TOPSPLIT) THEN
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SHORT THEN
    ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(LENGTH(l:byte list) < 2)`; `LENGTH(l:byte list) < 2 + n`;
      `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP S2N_EXTENSION_LIST_PARSE_SP_NONZERO) THEN
  SUBGOAL_THEN
   `~(val(wc:int32) < val(rc:int32) + 2) /\
    val(word_add (rc:int32) (word 2)) = val rc + 2 /\
    val(word n:int32) = n /\ val(wc:int32) < (val rc + 2) + n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(val(rc:int32) + 2 MOD 2 EXP 32) MOD 2 EXP 32 = val rc + 2 /\
                  n MOD 2 EXP 32 = n`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN CONJ_TAC THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  S2N_EXTENSION_LIST_PARSE_START_TAC THEN
  ru16 [] (s2n_extension_list_parse_ru16_args
    `stuffer:int64` `word_add stackpointer (word 210):int64`
    `bdata:int64` `bsize:int32` `rc:int32` `wc:int32`) 22 THEN
  MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                `val(wc:int32) - val(rc:int32)`; `l:byte list`; `s22:armstate`]
    S2N_EXTENSION_LIST_PARSE_READ16_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th' = REWRITE_RULE[WORD_VAL]
     (MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTEREVERSE_VAL th) in
    RULE_ASSUM_TAC(REWRITE_RULE[th'; WORD_BYTEREVERSE_BYTEREVERSE])) THEN
  ARM_STEPS_TAC ex (23--26) THEN
  S2N_EXTENSION_LIST_PARSE_WREG_TAC "s26" `W1` `word n:int32` THEN
  rraw []
   [`stuffer:int64`; `word n:int32`; `bdata:int64`;
    `word_add (rc:int32) (word 2)`; `wc:int32`;
    `read (memory :> bytes8(word_add stuffer (word 36))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 27 THEN
  run THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_EXTENSION_LIST_PARSE_TO_SKIP_TAC =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  let sim th = S2N_EXTENSION_LIST_PARSE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let ru16 = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rraw = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and binit = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sinit = sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sskip = sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP S2N_EXTENSION_LIST_PARSE_SP_NONZERO) THEN
  SUBGOAL_THEN
   `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64 /\
    ~(val(wc:int32) < val(rc:int32) + 2) /\
    val(word_add (rc:int32) (word 2)) = val rc + 2 /\
    val(word n:int32) = n /\ ~(val(wc:int32) < (val rc + 2) + n) /\
    n < 2 EXP 32 /\
    val(word 0:int32) <= val(word n:int32) /\
    ~(val(word n:int32) < val(word 0:int32) + val(word n:int32))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; VAL_WORD_0; DIMINDEX_32; ADD_CLAUSES;
                LT_REFL; LE_0] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(val(rc:int32) + 2 MOD 2 EXP 32) MOD 2 EXP 32 = val rc + 2 /\
                  n MOD 2 EXP 32 = n`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN CONJ_TAC THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add bdata (word(val(rc:int32) + 2)):int64 = word 0) /\
                ~(word_add list (word 672):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_NONZERO THEN
    ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0] o check (fun th ->
    concl th =
    `~(word_add bdata (word(val(rc:int32) + 2)):int64 = word 0)`)) THEN
  S2N_EXTENSION_LIST_PARSE_START_TAC THEN
  ru16 [] (s2n_extension_list_parse_ru16_args
    `stuffer:int64` `word_add stackpointer (word 210):int64`
    `bdata:int64` `bsize:int32` `rc:int32` `wc:int32`) 22 THEN
  MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                `val(wc:int32) - val(rc:int32)`; `l:byte list`; `s22:armstate`]
    S2N_EXTENSION_LIST_PARSE_READ16_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th' = REWRITE_RULE[WORD_VAL]
     (MATCH_MP S2N_EXTENSION_LIST_PARSE_BYTEREVERSE_VAL th) in
    RULE_ASSUM_TAC(REWRITE_RULE[th'; WORD_BYTEREVERSE_BYTEREVERSE])) THEN
  ARM_STEPS_TAC ex (23--26) THEN
  S2N_EXTENSION_LIST_PARSE_WREG_TAC "s26" `W1` `word n:int32` THEN
  rraw []
   [`stuffer:int64`; `word n:int32`; `bdata:int64`;
    `word_add (rc:int32) (word 2)`; `wc:int32`;
    `read (memory :> bytes8(word_add stuffer (word 36))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 27 THEN
  ARM_STEPS_TAC ex (28--33) THEN
  S2N_EXTENSION_LIST_PARSE_WREG_TAC "s33" `W2` `word n:int32` THEN
  binit []
   [`word_add list (word 672):int64`;
    `word_add bdata (word(val(rc:int32) + 2)):int64`; `word n:int32`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 34 THEN
  ARM_STEPS_TAC ex (35--42) THEN
  sinit []
   [`word_add stackpointer (word 216):int64`; `word_add list (word 672):int64`;
    `read (memory :> bytes(word_add list (word 672),24)) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 43 THEN
  S2N_EXTENSION_LIST_PARSE_COPY24_TAC THEN
  ARM_STEPS_TAC ex (44--47) THEN
  S2N_EXTENSION_LIST_PARSE_WREG_TAC "s47" `W1` `word n:int32` THEN
  sskip []
   [`word_add stackpointer (word 216):int64`; `word n:int32`; `word n:int32`;
    `word 0:int32`; `word 0:int32`;
    `read (memory :> bytes8(word_add stackpointer (word 252))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 48 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  ARM_STEPS_TAC ex (49--51) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]);;

let S2N_EXTENSION_LIST_PARSE_PROLOGUE_TAC =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  S2N_EXTENSION_LIST_PARSE_TO_SKIP_TAC THEN
  MP_TAC(SPECL [`0`; `n:num`] S2N_EXTENSION_LIST_PARSE_NE32B) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `n < 65536` THEN ARITH_TAC;
    DISCH_TAC] THEN
  ARM_STEPS_TAC ex (52--58) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_EXTENSION_LIST_PARSE_PROLOGUE_FINISH_TAC;;

let S2N_EXTENSION_LIST_PARSE_ENTRIES_NIL_TAC =
  REWRITE_TAC[s2n_extension_list_parse_entries; LT; LENGTH] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  W(fun (asl,w) ->
    let s = rand(lhand w) in
    MP_TAC(SPECL [`list:int64`; `672`; `32 * k`; `32`; s]
      S2N_EXTENSION_LIST_PARSE_READ_SUB)) THEN
  ANTS_TAC THENL [UNDISCH_TAC `k < 21` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[DIV_0; MOD_0; EXP_EQ_0; ARITH_EQ];;

let S2N_EXTENSION_LIST_PARSE_EMPTY_TAC =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_EXEC in
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (ARITH_RULE `n = 0 ==> n < 1`) o
    check (fun th -> concl th = `n = 0`)) THEN
  SUBGOAL_THEN `SUB_LIST(2,n) (l:byte list) = []` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `n < 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_get_extension_list_gcc13_O2 l =
                SOME([]:tls_exts,SUB_LIST(2 + n,LENGTH l - (2 + n)) l)`
  (LABEL_TAC "get") THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) o
      check (fun th -> is_eq(concl th) && lhand(concl th) = `l:byte list`))
    THEN MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_GOOD THEN
    ASM_REWRITE_TAC[ALL; CONJUNCT1 S2N_EXTENSION_LIST_PARSE_DISTINCT;
                    TLS_LIST_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) - LENGTH(SUB_LIST(2 + n,LENGTH l - (2 + n))
                                    (l:byte list)) = val(rc:int32) + 2 + n`
  (LABEL_TAC "rest") THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN
    MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `2 + n <= LENGTH(l:byte list)`; `val(rc:int32) <= val(wc:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "get" (fun th ->
    REWRITE_TAC[th; option_DISTINCT; S2N_EXTENSION_LIST_PARSE_UNWIND]) THEN
  USE_THEN "rest" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[S2N_EXTENSION_LIST_PARSE_PARSED_LIST; LENGTH;
                  TLS_LIST_CLAUSES; FILTER] THEN
  S2N_EXTENSION_LIST_PARSE_TO_SKIP_TAC THEN
  SUBGOAL_THEN `val(word_sub (word 0:int32) (word n)) = 0` ASSUME_TAC THENL
   [SUBGOAL_THEN `n = 0` SUBST1_TAC THENL
     [UNDISCH_TAC `n < 1` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (52--60) THEN
  ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN `n = 0` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `n < 1` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  S2N_EXTENSION_LIST_PARSE_ENTRIES_NIL_TAC;;

let S2N_EXTENSION_LIST_PARSE_NOLEN_PRE_TAC =
  SUBGOAL_THEN `s2n_get_extension_list_gcc13_O2 l = SOME([]:tls_exts,l)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_get_extension_list_gcc13_O2]; ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) - LENGTH(l:byte list) = val(rc:int32)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) <= val(wc:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[option_DISTINCT; S2N_EXTENSION_LIST_PARSE_UNWIND;
                  S2N_EXTENSION_LIST_PARSE_PARSED_LIST; LENGTH;
                  TLS_LIST_CLAUSES; FILTER; ADD_CLAUSES; WORD_VAL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP S2N_EXTENSION_LIST_PARSE_SP_NONZERO) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP S2N_EXTENSION_LIST_PARSE_SP_NONZERO2) THEN
  SUBGOAL_THEN
   `val(word_sub (wc:int32) rc) < 2 /\
    ~(val(wc:int32) < val(rc:int32) + val(word 0:int32)) /\
    val(word 0:int32) <= val(word 0:int32) /\
    ~(val(word 0:int32) < val(word 0:int32) + val(word 0:int32))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES; LT_REFL; LE_REFL] THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MAP_EVERY UNDISCH_TAC
     [`LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) <= val(wc:int32)`; `LENGTH(l:byte list) < 2`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add bdata (word(val(rc:int32))):int64 = word 0) /\
                ~(word_add list (word 672):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_NONZERO THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0] o check (fun th ->
    concl th = `~(word_add bdata (word(val(rc:int32))):int64 = word 0)`));;

let s2n_extension_list_parse_nolen_run =
  let ex = S2N_EXTENSION_LIST_PARSE_GCC13_O2_INLINE_EXEC in
  let sim th = S2N_EXTENSION_LIST_PARSE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rraw = sim S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and binit = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sinit = sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sskip = sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let sname k = "s"^string_of_int(k - 1) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [] [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [] [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                     `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                     `ev:num`] k);
    layout "s2n_stuffer_raw_read",
    (fun k -> S2N_EXTENSION_LIST_PARSE_WREG0_TAC (sname k) `W1` THEN
      rraw []
       [`stuffer:int64`; `word 0:int32`; `bdata:int64`; `rc:int32`;
        `wc:int32`; `read (memory :> bytes8(word_add stuffer (word 36))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_blob_init",
    (fun k -> S2N_EXTENSION_LIST_PARSE_WREG0_TAC (sname k) `W2` THEN
      binit []
       [`word_add list (word 672):int64`;
        `word_add bdata (word(val(rc:int32))):int64`; `word 0:int32`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_stuffer_init",
    (fun k ->
      sinit []
       [`word_add stackpointer (word 216):int64`;
        `word_add list (word 672):int64`;
        `read (memory :> bytes(word_add list (word 672),24)) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k THEN
      S2N_EXTENSION_LIST_PARSE_COPY24_TAC);
    layout "s2n_stuffer_skip_write",
    (fun k -> S2N_EXTENSION_LIST_PARSE_WREG0_TAC (sname k) `W1` THEN
      sskip []
       [`word_add stackpointer (word 216):int64`; `word 0:int32`;
        `word 0:int32`; `word 0:int32`; `word 0:int32`;
        `read (memory :> bytes8(word_add stackpointer (word 252))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k THEN
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]))]) in
  run;;

let S2N_EXTENSION_LIST_PARSE_NOLEN_RUN_TAC =
  S2N_EXTENSION_LIST_PARSE_START_TAC THEN
  S2N_EXTENSION_LIST_PARSE_RUN_ALL_TAC s2n_extension_list_parse_nolen_run
   [WORD_ZX_ZX_32_64; S2N_EXTENSION_LIST_PARSE_HI2];;

let S2N_EXTENSION_LIST_PARSE_NOLEN_TAC =
  S2N_EXTENSION_LIST_PARSE_NOLEN_PRE_TAC THEN
  S2N_EXTENSION_LIST_PARSE_NOLEN_RUN_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_EXTENSION_LIST_PARSE_ENTRIES_NIL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof: the case splits on the NULL pointers, on fewer than 2 bytes,   *)
(* on a block longer than the bytes left and on an empty block, and the      *)
(* sequence of the start of the code and the loop.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_MAIN_TAC
     (null0,null1,nolen,short,empty,prologue,loop) =
  let block_tac =
    SUBGOAL_THEN `2 + n <= LENGTH(l:byte list)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(LENGTH(l:byte list) < 2 + n)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `l = APPEND (SUB_LIST(0,2) l)
                   (APPEND (SUB_LIST(2,n) l)
                     (SUB_LIST(2 + n,LENGTH l - (2 + n)) (l:byte list))) /\
                  LENGTH(SUB_LIST(0,2) l) = 2 /\ LENGTH(SUB_LIST(2,n) l) = n`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_SUB_LIST] THEN
      CONJ_TAC THENL [MATCH_MP_TAC S2N_EXTENSION_LIST_PARSE_SPLIT3; ALL_TAC]
      THEN UNDISCH_TAC `2 + n <= LENGTH(l:byte list)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `n = 0` THENL
     [empty;
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x44c30` s2n_extension_list_parse_inv0 THEN
      CONJ_TAC THENL
       [prologue; loop]] in
  let length_tac =
    ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
    SUBGOAL_THEN `n < 65536` ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN
      W(MP_TAC o PART_MATCH lhand TLS_NUM_BOUND o lhand o snd) THEN
      REWRITE_TAC[LENGTH_SUB_LIST] THEN
      SUBGOAL_THEN `MIN 2 (LENGTH(l:byte list) - 0) = 2` SUBST1_TAC THENL
       [UNDISCH_TAC `~(LENGTH(l:byte list) < 2)` THEN ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `LENGTH(l:byte list) < 2 + n` THENL [short; block_tac] in
  let nonnull_tac =
    STRIP_TAC THEN
    SUBGOAL_THEN `~(val(list:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    S2N_EXTENSION_LIST_PARSE_MAIN_PRESERVE_TAC THEN
    ASM_CASES_TAC `LENGTH(l:byte list) < 2` THENL [nolen; length_tac] in
  S2N_EXTENSION_LIST_PARSE_MAIN_SETUP_TAC THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [null0;
    SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ASM_CASES_TAC `list:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [null1; nonnull_tac]];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_EXTENSION_LIST_PARSE_MAIN_TAC
   (S2N_EXTENSION_LIST_PARSE_NULL_TAC [],
    S2N_EXTENSION_LIST_PARSE_NULL_TAC ["x21_init",`X21`; "x22_init",`X22`],
    S2N_EXTENSION_LIST_PARSE_NOLEN_TAC, S2N_EXTENSION_LIST_PARSE_SHORT_TAC,
    S2N_EXTENSION_LIST_PARSE_EMPTY_TAC, S2N_EXTENSION_LIST_PARSE_PROLOGUE_TAC,
    S2N_EXTENSION_LIST_PARSE_LOOP_TAC));;
