(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_supported_groups_parse_count(extension, count) in the image: the      *)
(* number of named groups in the data of a supported_groups extension (RFC   *)
(* 8446, 4.2.7: a vector of 16-bit codes with a length of 2 bytes) in the    *)
(* struct s2n_stuffer at extension (as in s2n_stuffer_read_bytes_spec.ml).   *)
(* If count is NULL, the error S2N_ERR_NULL is reported. Otherwise it sets   *)
(* the 16-bit number at count to 0, reports S2N_ERR_NULL for a NULL          *)
(* extension, and reads the 2-byte length n of the vector with               *)
(* s2n_stuffer_read_uint16 (which fails with S2N_ERR_STUFFER_OUT_OF_DATA if  *)
(* fewer than 2 bytes are left). If n is larger than the bytes left after    *)
(* it, or odd, it reports S2N_ERR_INVALID_PARSED_EXTENSIONS; otherwise it    *)
(* stores n DIV 2 at count, and the result is 0. The codes themselves are    *)
(* not read: the read cursor is left after the length. With l the bytes of   *)
(* the stuffer between its read and write cursors, the decoder               *)
(* s2n_get_supported_groups_count_gcc13_O2 below gives the outcome:          *)
(* SOME(k,r) for a count k, with the bytes r after the length (which start   *)
(* with the 2 * k bytes of the codes), and NONE for the errors. The lemmas   *)
(* after it relate it to the decoder tls_get_named_group_list of RFC 8446    *)
(* (in common/tls13.ml): every list that the RFC accepts is counted, and a   *)
(* count k is that of a list of k codes in the RFC's encoding, which the RFC *)
(* accepts unless k is 0 (the RFC requires at least one group).              *)
(*                                                                           *)
(* The result is -1 on errors. The function uses 48 bytes of stack for its   *)
(* frame and 112 more for its callees. The statement assumes the invariants  *)
(* of a valid stuffer that s2n_stuffer_read_uint16 needs, and that the data  *)
(* of its blob are not NULL (otherwise s2n_stuffer_read_uint16 fails after   *)
(* advancing the cursor).                                                    *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* What the function computes, as a decoder in the style of common/tls13.ml. *)
(* ------------------------------------------------------------------------- *)

let s2n_get_supported_groups_count_gcc13_O2 = new_definition
 `s2n_get_supported_groups_count_gcc13_O2 l =
    tls_bind (tls_get_uint 2 l)
     (\n r. if LENGTH r < n \/ ODD n then NONE else SOME(n DIV 2,r))`;;

(* ------------------------------------------------------------------------- *)
(* The relation with the decoder of RFC 8446. RFC: the count of a list that *)
(* the RFC's decoder accepts is its length, and the bytes after the length  *)
(* of the vector are the codes and the rest. COUNTED: a count k is that of  *)
(* a list gs of k codes, encoded as in the RFC; the RFC's decoder accepts it *)
(* (with the same rest) if k is not 0. NONE: the lists that the function     *)
(* rejects, the RFC's decoder rejects too.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_LENGTH_U16S = prove
 (`!gs. LENGTH(tls_list tls_u16 gs) = 2 * LENGTH gs`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16]
  THEN ARITH_TAC);;

let S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_RFC = prove
 (`!l gs r. tls_get_named_group_list l = SOME(gs,r)
            ==> s2n_get_supported_groups_count_gcc13_O2 l =
                SOME(LENGTH gs,APPEND (tls_list tls_u16 gs) r)`,
  let nth = S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_LENGTH_U16S in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_NAMED_GROUP_LIST] THEN
  REWRITE_TAC[tls_named_group_list_wf; tls_bounded; nth] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_get_supported_groups_count_gcc13_O2;
                  tls_named_group_list; tls_vector; GSYM APPEND_ASSOC] THEN
  SUBGOAL_THEN
   `tls_get_uint 2 (APPEND (tls_uint 2 (2 * LENGTH gs))
                   (APPEND (tls_list tls_u16 gs) r)) =
    SOME(2 * LENGTH(gs:int16 list),APPEND (tls_list tls_u16 gs) r)`
   (fun th -> REWRITE_TAC[th; tls_bind; nth]) THENL
   [REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_UINT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH_APPEND; nth; ODD_MULT; ARITH_ODD;
              ARITH_RULE `~(a + b < a)`] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ]);;

let S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_U16S = prove
 (`!b:byte list. EVEN(LENGTH b) ==> ?gs. b = tls_list tls_u16 gs`,
  let tth = prove
   (`!x:byte list. LENGTH x = 2 ==> tls_u16(word(tls_num x)) = x`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[tls_u16; VAL_WORD; DIMINDEX_16] THEN
    MP_TAC(SPEC `x:byte list` TLS_NUM_BOUND) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[TLS_UINT_TLS_NUM])
  and ath = prove
   (`!xs ys. tls_list tls_u16 (APPEND xs ys) =
             APPEND (tls_list tls_u16 xs) (tls_list tls_u16 ys)`,
    LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]) in
  let sth = prove
   (`!(b:byte list) m k.
       m + 2 * k <= LENGTH b
       ==> tls_list tls_u16
            (list_of_seq (\j. word(tls_num(SUB_LIST(m + 2 * j,2) b))) k) =
           SUB_LIST(m,2 * k) b`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[list_of_seq; TLS_LIST_CLAUSES; MULT_CLAUSES;
                SUB_LIST_CLAUSES] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[ath; TLS_LIST_CLAUSES; APPEND_NIL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) tth o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM SUB_LIST_SPLIT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:num` o REWRITE_RULE[EVEN_EXISTS]) THEN
  EXISTS_TAC `list_of_seq (\j. word(tls_num(SUB_LIST(0 + 2 * j,2) b))) k:
              int16 list` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) sth o rand o snd) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]);;

let S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_COUNTED = prove
 (`!l k r. s2n_get_supported_groups_count_gcc13_O2 l = SOME(k,r)
           ==> ?gs r'. LENGTH gs = k /\
                       r = APPEND (tls_list tls_u16 gs) r' /\
                       l = APPEND (tls_named_group_list gs) r' /\
                       (~(k = 0)
                        ==> tls_get_named_group_list l = SOME(gs,r'))`,
  let nth = S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_LENGTH_U16S in
  let is_sub_list th =
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    fst(strip_comb(lhand(concl th))) = `SUB_LIST:num#num->byte list->byte list`
  in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_get_supported_groups_count_gcc13_O2; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `r0:byte list`] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_UINT] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ; DE_MORGAN_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM; NOT_LT; NOT_ODD]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o REWRITE_RULE[EVEN_EXISTS])) THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)
    (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `SUB_LIST(0,2 * k) (r:byte list)`
    S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_U16S) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST; EVEN_EXISTS] THEN EXISTS_TAC `k:num` THEN
    ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `gs:int16 list`)] THEN
  SUBGOAL_THEN `LENGTH(gs:int16 list) = k` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `2 * a = 2 * b ==> a = b`) THEN
    REWRITE_TAC[GSYM nth] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check is_sub_list) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `r = APPEND (tls_list tls_u16 gs)
                          (SUB_LIST(2 * k,LENGTH r - 2 * k) (r:byte list))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check is_sub_list) THEN
    REWRITE_TAC[SUB_LIST_TOPSPLIT];
    ALL_TAC] THEN
  ABBREV_TAC `r' = SUB_LIST(2 * k,LENGTH r - 2 * k) (r:byte list)` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `r:byte list`)) THEN
  MAP_EVERY EXISTS_TAC [`gs:int16 list`; `r':byte list`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tls_named_group_list; tls_vector; GSYM APPEND_ASSOC; nth] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_NAMED_GROUP_LIST] THEN
  REWRITE_TAC[tls_named_group_list_wf; tls_bounded; nth] THEN
  REWRITE_TAC[tls_named_group_list; tls_vector; GSYM APPEND_ASSOC; nth] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_NONE = prove
 (`!l. s2n_get_supported_groups_count_gcc13_O2 l = NONE
       ==> tls_get_named_group_list l = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `tls_get_named_group_list l` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_RFC)
  THEN ASM_REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!extension count bdata bsize rc wc l pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(count = word 0)
      ==> ALL (nonoverlapping (count,2))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size;
            ea,el]) /\
     (~(count = word 0) /\ ~(extension = word 0)
      ==> ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (extension,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; count,2] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size;
            count,2])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_supported_groups_parse_count) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = extension /\ read X1 s = count /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if count = word 0 \/ extension = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if LENGTH l < 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read (memory :> bytes32(word_add extension (word 24))) s =
                  word_add rc (word 2) /\
                  (if s2n_get_supported_groups_count_gcc13_O2 l = NONE then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_INVALID_PARSED_EXTENSIONS
                   else
                     read X0 s = word 0 /\
                     !k r. s2n_get_supported_groups_count_gcc13_O2 l =
                           SOME(k,r)
                           ==> read (memory :> bytes16 count) s = word k)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160)] ,,
           (if count = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(count,2);
                            memory :> bytes(word_add extension (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
