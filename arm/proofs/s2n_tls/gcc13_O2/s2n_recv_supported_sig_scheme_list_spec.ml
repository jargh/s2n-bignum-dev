(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_recv_supported_sig_scheme_list(stuffer, list) in the image: the       *)
(* decoding of a list of signature schemes (the data of a                    *)
(* signature_algorithms extension, RFC 8446, 4.2.3: a vector of 16-bit codes *)
(* with a length of 2 bytes) from the struct s2n_stuffer at stuffer (as in   *)
(* s2n_stuffer_init_spec.ml) into the struct s2n_sig_scheme_list at list     *)
(* (257 bytes used: an array of 128 16-bit entries, and their number in the  *)
(* byte at 256). With l the bytes of the stuffer between its read and write  *)
(* cursors, the function reads the 2-byte length n of the vector with        *)
(* s2n_stuffer_read_uint16; then, if n is larger than the bytes left, it     *)
(* ignores the vector (the result is 0 and nothing else is read); if n is    *)
(* odd, it skips the n bytes with s2n_stuffer_skip_read and ignores them; if *)
(* the vector has more than 128 schemes, it reports the error                *)
(* S2N_ERR_TOO_MANY_SIGNATURE_SCHEMES; otherwise it sets the number of       *)
(* entries to 0 and stores the n DIV 2 schemes one by one, each read with    *)
(* s2n_stuffer_read_uint16, and the result is 0. The list is left unchanged  *)
(* when the vector is ignored and on the errors, and the stores change only  *)
(* the entries of the schemes and their number (the 257 bytes are then       *)
(* s2n_sig_scheme_list_bytes_gcc13_O2 below). The decoder                    *)
(* s2n_get_sig_scheme_list_gcc13_O2 below gives these outcomes, in the style *)
(* of common/tls13.ml: SOME(SOME ss,r) for a list ss stored and the bytes r  *)
(* left after it, SOME(NONE,r) for a vector ignored, and NONE for an error   *)
(* (fewer than 2 bytes, or too many schemes); the read cursor is left before *)
(* r. The lemmas after it relate it to the decoder                           *)
(* tls_get_signature_scheme_list of RFC 8446: the lists stored are exactly   *)
(* the encoded lists of at most 128 schemes (the RFC's encoding, the empty   *)
(* list included, which the RFC excludes), every list that the RFC accepts   *)
(* is stored if it has at most 128 schemes and gives the error otherwise,    *)
(* and the vectors ignored are rejected by the RFC.                          *)
(*                                                                           *)
(* The result is -1 on errors, with s2n_errno S2N_ERR_NULL for a NULL        *)
(* stuffer, S2N_ERR_STUFFER_OUT_OF_DATA for fewer than 2 bytes and           *)
(* S2N_ERR_TOO_MANY_SIGNATURE_SCHEMES for too many schemes. The function     *)
(* uses 80 bytes of stack for its frame and 112 more for its callees. The    *)
(* statement assumes the invariants of a valid stuffer that                  *)
(* s2n_stuffer_read_uint16 needs, and that the data of the blob are not NULL *)
(* (otherwise s2n_stuffer_read_uint16 fails after advancing the cursor).     *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_read_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The decoder of what the function does, and the list in memory:            *)
(* s2n_sig_scheme_list_gcc13_O2 list ss s states that the struct at list     *)
(* holds the schemes ss (their number and the first LENGTH ss entries).      *)
(* ------------------------------------------------------------------------- *)

let s2n_get_sig_scheme_list_gcc13_O2 = new_definition
 `s2n_get_sig_scheme_list_gcc13_O2 l =
    tls_bind (tls_get_uint 2 l)
     (\n r. if LENGTH r < n then SOME(NONE,r)
            else tls_bind (tls_get_bytes n r)
                  (\b r. if ODD n then SOME(NONE,r)
                         else if 128 < n DIV 2 then NONE
                         else tls_bind (tls_get_list (LENGTH b) tls_get_u16 b)
                                (\ss r'. SOME(SOME ss,r))))`;;

let s2n_sig_scheme_list_gcc13_O2 = new_definition
 `s2n_sig_scheme_list_gcc13_O2 (list:int64) (ss:int16 list) s <=>
    read (memory :> bytes8(word_add list (word 256))) s = word(LENGTH ss) /\
    !i. i < LENGTH ss
        ==> read (memory :> bytes16(word_add list (word(2 * i)))) s =
            EL i ss`;;

(* ------------------------------------------------------------------------- *)
(* The relation with the decoder of RFC 8446. STORED: the lists stored are   *)
(* the encoded lists of at most 128 schemes. RFC: a list that the RFC's      *)
(* decoder accepts is stored if it has at most 128 schemes, and is an error  *)
(* otherwise. IGNORED: the vectors ignored are rejected by the RFC's decoder *)
(* (their length is odd or larger than the bytes left). NONE: the errors are *)
(* for fewer than 2 bytes and for the RFC's lists of more than 128 schemes.  *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_LENGTH_U16S = prove
 (`!ss. LENGTH(tls_list tls_u16 ss) = 2 * LENGTH ss`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16]
  THEN ARITH_TAC);;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_UINT =
  REWRITE_RULE[tls_decodes] TLS_DECODES_GET_UINT;;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_BYTES =
  REWRITE_RULE[tls_decodes; I_THM] TLS_DECODES_GET_BYTES;;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_LIST = prove
 (`!b ss r. tls_get_list (LENGTH b) tls_get_u16 b = SOME(ss,r) <=>
            b = tls_list tls_u16 ss /\ r = []`,
  MP_TAC(ISPECL [`tls_get_u16`; `tls_u16`; `\w:int16. T`] TLS_GET_LIST) THEN
  REWRITE_TAC[TLS_DECODES_GET_U16; ALL_T; GSYM LENGTH_EQ_NIL;
              LENGTH_TLS_U16; ARITH_EQ] THEN
  MESON_TAC[LE_REFL]);;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_LIST_EQ = prove
 (`!ss. tls_get_list (LENGTH(tls_list tls_u16 ss)) tls_get_u16
                     (tls_list tls_u16 ss) = SOME(ss,[])`,
  MESON_TAC[S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_LIST]);;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_SOME_INJ = prove
 (`!(x:A) (y:B) x' y'. SOME(x,y) = SOME(x',y') <=> x = x' /\ y = y'`,
  REWRITE_TAC[option_INJ; PAIR_EQ]);;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_STORED = prove
 (`!l ss r. s2n_get_sig_scheme_list_gcc13_O2 l = SOME(SOME ss,r) <=>
            LENGTH ss <= 128 /\ l = APPEND (tls_signature_scheme_list ss) r`,
  let uth = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_UINT
  and bth = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_BYTES
  and lth = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_LIST
  and nth = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_LENGTH_U16S
  and ith = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_SOME_INJ in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_get_sig_scheme_list_gcc13_O2; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[tls_signature_scheme_list; tls_vector; GSYM APPEND_ASSOC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `r0:byte list`] THEN
    REWRITE_TAC[uth] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[ith; option_DISTINCT; TLS_BIND_EQ_SOME] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; bth] THEN
    MAP_EVERY X_GEN_TAC [`b:byte list`; `r1:byte list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    REPEAT(COND_CASES_TAC THEN
           REWRITE_TAC[ith; option_DISTINCT; option_INJ]) THEN
    REWRITE_TAC[TLS_BIND_EQ_SOME; LEFT_IMP_EXISTS_THM; lth; ith] THEN
    MAP_EVERY X_GEN_TAC [`ss':int16 list`; `r2:byte list`] THEN
    STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[option_INJ]) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> is_var(lhs(concl th))))) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_var(rhs(concl th))))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[nth]) THEN ASM_REWRITE_TAC[nth] THEN
    UNDISCH_TAC `~(128 < (2 * LENGTH(ss:int16 list)) DIV 2)` THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC;
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`LENGTH(tls_list tls_u16 ss)`;
      `APPEND (tls_list tls_u16 ss) r`] THEN
    ASM_REWRITE_TAC[uth; nth; LENGTH_APPEND] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `~(a + b < a)`; TLS_BIND_EQ_SOME; bth] THEN
    MAP_EVERY EXISTS_TAC [`tls_list tls_u16 ss`; `r:byte list`] THEN
    REWRITE_TAC[nth; ODD_MULT; ARITH_ODD] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ASM_REWRITE_TAC[GSYM NOT_LE] THEN
    REWRITE_TAC[TLS_BIND_EQ_SOME; lth; ith] THEN
    MAP_EVERY EXISTS_TAC [`ss:int16 list`; `[]:byte list`] THEN
    REWRITE_TAC[GSYM nth; lth]]);;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_RFC = prove
 (`!l ss r. tls_get_signature_scheme_list l = SOME(ss,r)
            ==> s2n_get_sig_scheme_list_gcc13_O2 l =
                if LENGTH ss <= 128 then SOME(SOME ss,r) else NONE`,
  let nth = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_LENGTH_U16S in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
    TLS_DECODES_GET_SIGNATURE_SCHEME_LIST] THEN
  REWRITE_TAC[tls_signature_scheme_list_wf; tls_bounded; nth] THEN
  STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[S2N_GET_SIG_SCHEME_LIST_GCC13_O2_STORED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_get_sig_scheme_list_gcc13_O2;
                  tls_signature_scheme_list; tls_vector;
                  GSYM APPEND_ASSOC] THEN
  SUBGOAL_THEN `!r. tls_get_uint 2 (APPEND (tls_uint 2 (2 * LENGTH ss)) r) =
                    SOME(2 * LENGTH(ss:int16 list),r)`
   (fun th -> REWRITE_TAC[th; tls_bind; nth]) THENL
   [REWRITE_TAC[S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_UINT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH_APPEND; nth; ARITH_RULE `~(a + b < a)`] THEN
  SUBGOAL_THEN `tls_get_bytes (2 * LENGTH ss) (APPEND (tls_list tls_u16 ss) r)
                = SOME(tls_list tls_u16 ss,r)`
   (fun th -> REWRITE_TAC[th; tls_bind]) THENL
   [REWRITE_TAC[S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_BYTES; nth];
    ALL_TAC] THEN
  REWRITE_TAC[ODD_MULT; ARITH_ODD] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ASM_REWRITE_TAC[GSYM NOT_LE]);;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_IGNORED = prove
 (`!l r. s2n_get_sig_scheme_list_gcc13_O2 l = SOME(NONE,r)
         ==> tls_get_signature_scheme_list l = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `tls_get_signature_scheme_list l` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_GET_SIG_SCHEME_LIST_GCC13_O2_RFC) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ]);;

let S2N_GET_SIG_SCHEME_LIST_GCC13_O2_NONE = prove
 (`!l. s2n_get_sig_scheme_list_gcc13_O2 l = NONE <=>
       LENGTH l < 2 \/
       ?ss r. tls_get_signature_scheme_list l = SOME(ss,r) /\
              128 < LENGTH ss`,
  let uth = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_UINT
  and bth = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_BYTES
  and nth = S2N_GET_SIG_SCHEME_LIST_GCC13_O2_LENGTH_U16S in
  let eth = prove
   (`!b:byte list. EVEN(LENGTH b) ==> ?ss. b = tls_list tls_u16 ss`,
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
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]) in
  GEN_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THENL
     [ASM_REWRITE_TAC[s2n_get_sig_scheme_list_gcc13_O2; tls_get_uint;
                      tls_get_bytes; GSYM NOT_LT; tls_bind];
      FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_GET_SIG_SCHEME_LIST_GCC13_O2_RFC)
      THEN ASM_REWRITE_TAC[GSYM NOT_LT]]] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?n r0. tls_get_uint 2 l = SOME(n,r0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tls_get_uint; tls_get_bytes; GSYM NOT_LT; tls_bind] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[uth]) THEN
  ASM_REWRITE_TAC[s2n_get_sig_scheme_list_gcc13_O2; tls_bind] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  SUBGOAL_THEN `?b r1. tls_get_bytes n r0 = SOME(b,r1)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tls_get_bytes; GSYM NOT_LT] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[bth]) THEN
  ASM_REWRITE_TAC[tls_bind] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  MP_TAC(SPEC `b:byte list` eth) THEN ASM_REWRITE_TAC[GSYM NOT_ODD] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:int16 list` SUBST_ALL_TAC) THEN
  COND_CASES_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`ss:int16 list`; `r1:byte list`] THEN
    REWRITE_TAC[REWRITE_RULE[tls_decodes]
      TLS_DECODES_GET_SIGNATURE_SCHEME_LIST] THEN
    REWRITE_TAC[tls_signature_scheme_list_wf; tls_bounded;
                tls_signature_scheme_list; tls_vector] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[nth]) THEN
    ASM_REWRITE_TAC[nth; GSYM APPEND_ASSOC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `n:num`)) THEN
    RULE_ASSUM_TAC(SIMP_RULE[DIV_MULT; ARITH_EQ]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `LENGTH(ss:int16 list) < 32768` MP_TAC THENL
     [ASM_ARITH_TAC;
      UNDISCH_TAC `128 < LENGTH(ss:int16 list)` THEN ARITH_TAC];
    UNDISCH_TAC `LENGTH (tls_list tls_u16 ss) = n` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_LIST_EQ; tls_bind;
                option_DISTINCT]]);;

(* ------------------------------------------------------------------------- *)
(* The 257 bytes of the list after the schemes ss are stored over the bytes  *)
(* lv: the entries of ss, the bytes of lv after them up to the byte 256, and *)
(* the number of schemes in the byte 256.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_sig_scheme_list_bytes_gcc13_O2 = new_definition
 `s2n_sig_scheme_list_bytes_gcc13_O2 (lv:num) (ss:int16 list) =
    num_of_wordlist ss +
    2 EXP (16 * LENGTH ss) *
    (lv DIV 2 EXP (16 * LENGTH ss)) MOD 2 EXP (8 * (256 - 2 * LENGTH ss)) +
    2 EXP (8 * 256) * LENGTH ss`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer list bdata bsize rc wc l lv pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 192),192))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0)
      ==> ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; list,257] /\
          ALL (nonoverlapping (list,257))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 192),192; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_recv_supported_sig_scheme_list) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = list /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes(list,257)) s = lv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if LENGTH l < 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA /\
                  read (memory :> bytes(list,257)) s = lv
                else if s2n_get_sig_scheme_list_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_TOO_MANY_SIGNATURE_SCHEMES /\
                  read (memory :> bytes(list,257)) s = lv
                else
                  read X0 s = word 0 /\
                  !x r. s2n_get_sig_scheme_list_gcc13_O2 l = SOME(x,r)
                        ==> read (memory :> bytes32
                                   (word_add stuffer (word 24))) s =
                            word(val wc - LENGTH r) /\
                            (x = NONE
                             ==> read (memory :> bytes(list,257)) s = lv) /\
                            (!ss. x = SOME ss
                                  ==> s2n_sig_scheme_list_gcc13_O2
                                       list ss s /\
                                      read (memory :> bytes(list,257)) s =
                                      s2n_sig_scheme_list_bytes_gcc13_O2
                                       lv ss)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 192),192)] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(list,257);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
