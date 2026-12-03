(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_select_server_preference_protocol_spec.ml.    *)
(* The loop over the server's names is proved by the lemma S2N_SSPP_LOOP,    *)
(* from the loop head (the label loop1, where at least one byte of the       *)
(* server's list is left) to the return, by induction on the bound k of the  *)
(* decoder s2n_alpn_select_gcc13_O2: an iteration reads a name p with        *)
(* s2n_protocol_preferences_read (an error report if it cannot), asks        *)
(* s2n_protocol_preferences_contain whether the client's list contains it    *)
(* (an error report if that fails), and either copies p to the connection    *)
(* (s2n_ensure_memmove_trace and a NUL byte) and returns, or returns at the  *)
(* end of the server's list, or comes back to the head with the rest r,      *)
(* where the induction hypothesis is used as a big step. The search decoder  *)
(* of the spec, s2n_alpn_contains_gcc13_O2, is that of the theorem of        *)
(* s2n_protocol_preferences_contain (S2N_SSPP_CONTAINS_EQ), which is used    *)
(* through corollaries for its outcomes (S2N_SSPP_CONTAIN_OK and             *)
(* S2N_SSPP_CONTAIN_ERR), as s2n_protocol_preferences_read for a name read   *)
(* (S2N_SSPP_READ_OK). The main proof has the empty list and the loop.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_select_server_preference_protocol_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_protocol_preferences_contain_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_select_server_preference_protocol"; "plt_tls_get_addr"];;

let S2N_SSPP_EXEC = S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* The decoders: the search of the spec is that of the theorem of            *)
(* s2n_protocol_preferences_contain, and the cases of the selection.         *)
(* ------------------------------------------------------------------------- *)

let S2N_SSPP_CONTAINS_EQ = prove
 (`!k l p. s2n_alpn_contains_gcc13_O2 k l p = s2n_ppc_contains_gcc13_O2 k l p`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_alpn_contains_gcc13_O2; s2n_ppc_contains_gcc13_O2]);;

let S2N_SSPP_SELECT_NIL = prove
 (`!k cl. s2n_alpn_select_gcc13_O2 k [] cl = SOME(NONE,[])`,
  INDUCT_TAC THEN REWRITE_TAC[s2n_alpn_select_gcc13_O2]);;

let S2N_SSPP_SELECT_CONS = prove
 (`!k sv cl.
     ~(sv = [])
     ==> s2n_alpn_select_gcc13_O2 (SUC k) sv cl =
         tls_bind (s2n_ppr_tls_get_protocol_name sv)
          (\p r. tls_bind (s2n_alpn_contains_gcc13_O2 (LENGTH cl) cl p)
                  (\found r'. if found then SOME(SOME p,r)
                              else s2n_alpn_select_gcc13_O2 k r cl))`,
  SIMP_TAC[s2n_alpn_select_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* Lists: their length and suffixes in memory, options, and the decoder of   *)
(* ProtocolName (as in s2n_protocol_preferences_contain_proof.ml).           *)
(* ------------------------------------------------------------------------- *)

let S2N_SSPP_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SSPP_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_SSPP_BYTELIST_SUFFIX = prove
 (`!(a:int64) n x r s.
     read (memory :> bytelist(a,n)) s = APPEND x r
     ==> read (memory :> bytelist(word_add a (word(LENGTH x)),LENGTH r)) s =
         r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SSPP_BYTELIST_LENGTH) THEN
  REWRITE_TAC[LENGTH_APPEND] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_SSPP_BYTELIST_APPEND]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_SSPP_SOME = prove
 (`!x:(A#B)option. ~(x = NONE) ==> ?a b. x = SOME(a,b)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_SSPP_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_SSPP_GET_NAME = prove
 (`!l q r. s2n_ppr_tls_get_protocol_name l = SOME(q,r)
           ==> 1 <= LENGTH q /\ LENGTH q <= 255 /\
               l = APPEND (CONS (word(LENGTH q)) q) r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
    S2N_PPR_TLS_DECODES_GET_PROTOCOL_NAME] THEN
  REWRITE_TAC[s2n_ppr_tls_protocol_name_wf; tls_bounded;
              s2n_ppr_tls_protocol_name; tls_vector] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tls_uint; num_CONV `1`; bytelist_of_num; REVERSE; APPEND] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Words: pointers into ranges that do not contain 0 or do not wrap, the     *)
(* comparison of the cursors (rc = wc - n against wc), the size of a name    *)
(* through its zero extensions, and the condition HI of CMP with 255.        *)
(* ------------------------------------------------------------------------- *)

let S2N_SSPP_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_SSPP_PTR = prove
 (`!(bdata:int64) k m.
     ~(bdata = word 0) /\ val bdata + m < 2 EXP 64 /\ k <= m
     ==> ~(word_add bdata (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add bdata (word k):int64) = val bdata + k`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
  UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC);;

let S2N_SSPP_CMP_REST = prove
 (`!(wc:int32) n.
     n <= val wc
     ==> (val(word_sub wc (word(val wc - n))) = 0 <=> n = 0) /\
         val(word(val wc - n):int32) = val wc - n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(val(wc:int32) - n):int32) = val wc - n`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SSPP_SIZE = prove
 (`!n. n <= 255
       ==> val(word n:int32) = n /\
           val(word_zx(word n:int32):int64) = n /\
           word_zx(word_zx(word n:int32):int64):int32 = word n /\
           (val(word n:int32) = 0 <=> n = 0) /\
           ~(val(word 255:int32) < val(word n:int32))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int32) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SSPP_HI255 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 255:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* Corollaries of the callees' theorems with postconditions that the         *)
(* simulation keeps: s2n_protocol_preferences_read when a name q is read     *)
(* (the rest r), and s2n_protocol_preferences_contain with non-NULL          *)
(* pointers, for an answer b or an error.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SSPP_READ_OK = prove
 (`!stuffer blob bdata bsize rc wc fl l q r pc returnaddress stackpointer
    tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(blob = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
       ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (blob,24))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
       ea,el; stuffer,40; bdata,val bsize] /\
     s2n_ppr_tls_get_protocol_name l = SOME(q,r)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_protocol_preferences_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = blob /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add stuffer (word 24))) s =
               word(val wc - LENGTH r) /\
               read (memory :> bytes8(word_add stuffer (word 36))) s =
               word_or fl (word 4) /\
               read (memory :> bytes64 blob) s =
               word_add bdata (word(val rc + 1)) /\
               read (memory :> bytes32(word_add blob (word 8))) s =
               word(LENGTH q) /\
               read (memory :> bytelist(word_add bdata (word(val rc + 1)),
                                        LENGTH q)) s = q)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128)] ,,
           MAYCHANGE [memory :> bytes(blob,24);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`stuffer:int64`; `blob:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `fl:byte`; `l:byte list`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[option_DISTINCT; S2N_SSPP_UNWIND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

let s2n_sspp_contain_hyps =
 `aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
  aligned 16 stackpointer /\
  tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
  memmove_contract mmf ea el ev /\
  s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
  ALL (nonoverlapping (word_sub stackpointer (word 240),240))
      [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memcmp),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       tlsb,libs2n_tls_size; ea,el] /\
  ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memcmp),8;
       word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
  ~(contains = word 0) /\ ~(prefs = word 0) /\ ~(protocol = word 0) /\
  ALL (nonoverlapping (contains,1))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memcmp),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size; ea,el] /\
  ~(cdata:int64 = word 0) /\ val cdata + val(csize:int32) < 2 EXP 64 /\
  ALL (nonoverlapping (prefs,24))
      [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
       contains,1] /\
  ALL (nonoverlapping (protocol,24))
      [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
       contains,1] /\
  ALL (nonoverlapping (cdata,val csize))
      [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
       contains,1] /\
  ALL (nonoverlapping (pdata,val(psize:int32)))
      [word_sub stackpointer (word 240),240; tlsb,libs2n_tls_size;
       contains,1]`;;

let s2n_sspp_contain_pre =
 `\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
      read PC s = word(pc + s2n_protocol_preferences_contain) /\
      read X30 s = returnaddress /\
      read SP s = stackpointer /\
      read X0 s = prefs /\ read X1 s = protocol /\
      read X2 s = contains /\
      read (memory :> bytes64 prefs) s = cdata /\
      read (memory :> bytes32(word_add prefs (word 8))) s = csize /\
      read (memory :> bytelist(cdata,val csize)) s = cl /\
      read (memory :> bytes64 protocol) s = pdata /\
      read (memory :> bytes32(word_add protocol (word 8))) s = psize /\
      read (memory :> bytelist(pdata,val psize)) s = p /\
      read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
      read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
      read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
      read (memory :> bytes8
             (word(pc + data_s_s2n_stack_traces_enabled))) s = word 0 /\
      read (memory :> bytes(ea,el)) s = ev`;;

let s2n_sspp_contain_frame =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 240),240)] ,,
  MAYCHANGE [memory :> bytes(contains,1);
             memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_SSPP_CONTAIN_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`prefs:int64`; `protocol:int64`; `contains:int64`; `cdata:int64`;
    `csize:int32`; `cl:byte list`; `pdata:int64`; `psize:int32`;
    `p:byte list`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `mcf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`]
   S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[GSYM S2N_SSPP_CONTAINS_EQ] THEN
  ASM_REWRITE_TAC[option_DISTINCT; S2N_SSPP_UNWIND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  REWRITE_TAC[] THEN MESON_TAC[];;

let S2N_SSPP_CONTAIN_OK = prove
 (list_mk_forall
   (map (fun (n,t) -> mk_var(n,t))
     ["prefs",`:int64`; "protocol",`:int64`; "contains",`:int64`;
      "cdata",`:int64`; "csize",`:int32`; "cl",`:byte list`;
      "pdata",`:int64`; "psize",`:int32`; "p",`:byte list`;
      "b",`:bool`; "r",`:byte list`; "pc",`:num`;
      "returnaddress",`:int64`; "stackpointer",`:int64`; "tga",`:int64`;
      "mmf",`:int64`; "mcf",`:int64`; "tlsb",`:int64`; "ea",`:int64`;
      "el",`:num`; "ev",`:num`],
    mk_imp(mk_conj(s2n_sspp_contain_hyps,
      `s2n_alpn_contains_gcc13_O2 (LENGTH cl) cl p = SOME(b,r)`),
     list_mk_comb(`ensures arm`,
      [s2n_sspp_contain_pre;
       `\s. read PC s = returnaddress /\ read W0 s = word 0 /\
            read (memory :> bytes8 contains) s =
            (if b then word 1 else word 0)`;
       s2n_sspp_contain_frame]))),
  S2N_SSPP_CONTAIN_TAC);;

let S2N_SSPP_CONTAIN_ERR = prove
 (list_mk_forall
   (map (fun (n,t) -> mk_var(n,t))
     ["prefs",`:int64`; "protocol",`:int64`; "contains",`:int64`;
      "cdata",`:int64`; "csize",`:int32`; "cl",`:byte list`;
      "pdata",`:int64`; "psize",`:int32`; "p",`:byte list`; "pc",`:num`;
      "returnaddress",`:int64`; "stackpointer",`:int64`; "tga",`:int64`;
      "mmf",`:int64`; "mcf",`:int64`; "tlsb",`:int64`; "ea",`:int64`;
      "el",`:num`; "ev",`:num`],
    mk_imp(mk_conj(s2n_sspp_contain_hyps,
      `s2n_alpn_contains_gcc13_O2 (LENGTH cl) cl p = NONE`),
     list_mk_comb(`ensures arm`,
      [s2n_sspp_contain_pre;
       `\s. read PC s = returnaddress /\ read X0 s = word 0xffffffff`;
       s2n_sspp_contain_frame]))),
  S2N_SSPP_CONTAIN_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics: the obviously true facts, the next state, the results in W0, the *)
(* simulation (S2N_RUN_TAC with the callees: readok selects the corollary of *)
(* s2n_protocol_preferences_read for a name read, ct the outcome of          *)
(* s2n_protocol_preferences_contain, 0 for an error and 1 for an answer b),  *)
(* and the branches on the size of the name and on the cursors.              *)
(* ------------------------------------------------------------------------- *)

let S2N_SSPP_UNWIND1 = prove
 (`!P (a:A). (!x. SOME a = SOME x ==> P x) <=> P a`,
  REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_SSPP_ZX_LEN = prove
 (`!n. n <= 255 ==> word_zx(word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
  ASM_ARITH_TAC);;

let S2N_SSPP_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_SSPP_NEXT_STATE (asl,w) =
  let w' = if is_imp w then rand w else w in
  match rand w' with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      "s"^string_of_int(int_of_string(String.sub sn 1 (String.length sn - 1))
                        + 1)
  | _ -> failwith "S2N_SSPP_NEXT_STATE";;

let S2N_SSPP_BIGSTEP_TAC =
  W(fun g -> ARM_BIGSTEP_TAC S2N_SSPP_EXEC (S2N_SSPP_NEXT_STATE g));;

(* The result of a callee in W0 as the bottom of X0, for the branches on it, *)
(* and the result of the function in W0 at the end                           *)

let S2N_SSPP_W0_TAC =
  let ths = [WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
  and isw0 t = match t with
      Comb(Comb(Const("read",_),Const("W0",_)),_) -> true
    | _ -> false in
  RULE_ASSUM_TAC(fun th -> let c = concl th in
    if is_eq c && isw0(lhand c) then REWRITE_RULE ths th else th);;

let S2N_SSPP_W0_FINAL_TAC =
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN TRY(CONV_TAC WORD_REDUCE_CONV);;

let S2N_SSPP_RUN_TAC readok ct =
  let ex = S2N_SSPP_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and rd = sim S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rk = sim S2N_SSPP_READ_OK
  and ce = sim S2N_SSPP_CONTAIN_ERR
  and ck = sim S2N_SSPP_CONTAIN_OK
  and mm = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let rd_args =
   [`server:int64`; `word_add stk (word 312):int64`; `sdata:int64`;
    `ssize:int32`; `rc:int32`; `swc:int32`; `fl:byte`; `sv:byte list`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and rk_args =
   [`server:int64`; `word_add stk (word 312):int64`; `sdata:int64`;
    `ssize:int32`; `rc:int32`; `swc:int32`; `fl:byte`; `sv:byte list`;
    `p:byte list`; `r:byte list`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and c_args0 =
   [`client:int64`; `word_add stk (word 312):int64`;
    `word_add stk (word 311):int64`; `cdata:int64`; `csize:int32`;
    `cl:byte list`; `word_add sdata (word(val(rc:int32) + 1)):int64`;
    `word(LENGTH(p:byte list)):int32`; `p:byte list`]
  and c_args1 =
   [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `mcf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and mm_args =
   [`word_add conn (word s2n_connection__application_protocol):int64`;
    `word_add sdata (word(val(rc:int32) + 1)):int64`;
    `word_zx(word(LENGTH(p:byte list)):int32):int64`;
    `num_of_bytelist(p:byte list)`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] in
  let cur_state (asl,w) = rand w in
  let bytes_tac =
    W(fun g ->
      SUBGOAL_THEN (subst [cur_state g,`s:armstate`]
        `read (memory :> bytes(word_add sdata (word(val(rc:int32) + 1)),
                               LENGTH(p:byte list))) s = num_of_bytelist p`)
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `p:byte list` &&
          rand(lhand(concl th)) = cur_state g)) THEN
        SIMP_TAC[READ_BYTELIST_EQ_BYTES];
        ALL_TAC]) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_protocol_preferences_read",
    (fun k -> if readok then rk rk_args k else rd rd_args k);
    layout "s2n_protocol_preferences_contain",
    (fun k -> (if ct = 0 then ce (c_args0 @ c_args1) k
               else ck (c_args0 @ [`b:bool`; `r':byte list`] @ c_args1) k)
              THEN S2N_SSPP_W0_TAC);
    layout "s2n_ensure_memmove_trace",
    (fun k -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
              bytes_tac THEN mm mm_args k)]);;

(* The checks of the size of the name found (at most 255, not 0)            *)

let S2N_SSPP_SIZE_PC_TAC =
  FIRST_ASSUM(fun th -> if concl th = `LENGTH(p:byte list) <= 255` then
    FIRST_ASSUM(fun th1 -> if concl th1 = `1 <= LENGTH(p:byte list)` then
      let th2 = MP (ARITH_RULE `LENGTH(p:byte list) <= 255
                                ==> (255 < LENGTH p <=> F)`) th
      and th3 = MP (ARITH_RULE `1 <= LENGTH(p:byte list)
                                ==> (LENGTH p = 0 <=> F)`) th1 in
      S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SSPP_HI255; th2; th3]
    else NO_TAC) else NO_TAC);;

(* The test of the cursors after a name: the end of the list, or more       *)

let S2N_SSPP_END_PC_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; LENGTH; SUB_0; WORD_VAL; WORD_SUB_REFL;
             VAL_WORD_0];;

let S2N_SSPP_MORE_PC_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(r:byte list) <= val(swc:int32)` then
      S2N_PC_TAC[WORD_ZX_ZX_32_64; MATCH_MP S2N_SSPP_CMP_REST th;
                 LENGTH_EQ_NIL]
    else NO_TAC);;

(* The bytes r after the name read, at s0, from those of sv                  *)

let S2N_SSPP_REST_TAC =
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add sdata
       (word(val(swc:int32) - LENGTH(r:byte list))),LENGTH r)) s0 = r`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `word_add sdata (word(val(swc:int32) - LENGTH(r:byte list))):int64 =
      word_add (word_add sdata (word(val(rc:int32))))
       (word(LENGTH(CONS (word(LENGTH(p:byte list)):byte) p)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[LENGTH; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `val(rc:int32) + 1 + LENGTH(p:byte list) =
         val(swc:int32) - LENGTH(r:byte list)`)) THEN
      ARITH_TAC;
      MATCH_MP_TAC S2N_SSPP_BYTELIST_SUFFIX THEN
      EXISTS_TAC `val(swc:int32) - val(rc:int32)` THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) &&
                               lhs(concl th) = `sv:byte list`
                            then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

(* The induction hypothesis at the head, for the rest r and the new cursor   *)

let S2N_SSPP_IH_TAC =
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`word(val(swc:int32) - LENGTH(r:byte list)):int32`;
    `word_or fl (word 4):byte`; `r:byte list`] o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
         (concl th))) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(r:byte list) <= val(swc:int32)` then
      let th1 = CONJUNCT2(MATCH_MP S2N_SSPP_CMP_REST th)
      and th2 = MP (ARITH_RULE `LENGTH(r:byte list) <= val(swc:int32)
                    ==> val swc - (val swc - LENGTH r) = LENGTH r`) th in
      REWRITE_TAC[th1; th2]
    else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  S2N_SSPP_BIGSTEP_TAC THEN S2N_FINAL_TAC;;
(* The 256 bytes of the field of the protocol: the bytes after the name p    *)
(* and its NUL byte, from ap, and the field after the copy                   *)

let S2N_SSPP_TAIL = prove
 (`!(conn:int64) n ap s.
     n <= 255 /\
     read (memory :> bytes(word_add conn (word 2384),256)) s = ap
     ==> read (memory :> bytes(word_add conn (word(n + 2385)),255 - n)) s =
         ap DIV 2 EXP (8 * (n + 1))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `2384 + n + 1 = n + 2385`;
              ARITH_RULE `256 - (n + 1) = 255 - n`]);;

let S2N_SSPP_BYTES8_BYTES = prove
 (`!(a:int64) s x. read (memory :> bytes8 a) s = x
                   ==> read (memory :> bytes(a,1)) s = val x`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SSPP_PROTOCOL = prove
 (`!(conn:int64) p ap s.
     LENGTH p <= 255 /\
     read (memory :> bytes(word_add conn (word 2384),LENGTH p)) s =
     num_of_bytelist p /\
     read (memory :> bytes8(word_add conn (word(LENGTH p + 2384)))) s =
     word 0 /\
     read (memory :> bytes(word_add conn (word(LENGTH p + 2385)),
                           255 - LENGTH p)) s =
     ap DIV 2 EXP (8 * (LENGTH p + 1))
     ==> read (memory :> bytes(word_add conn (word 2384),256)) s =
         s2n_alpn_protocol_gcc13_O2 ap p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_SSPP_BYTES8_BYTES o check (fun th ->
    can (find_term ((=) `bytes8:int64->(int64->byte,byte)component`))
        (concl th))) THEN
  REWRITE_TAC[VAL_WORD_0] THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_alpn_protocol_gcc13_O2] THEN
  SUBGOAL_THEN `256 = LENGTH(p:byte list) + 1 + (255 - LENGTH p)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `2384 + n + 1 = n + 2385`] THEN
  REWRITE_TAC[ARITH_RULE `2384 + n = n + 2384`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; ADD_CLAUSES; MULT_CLAUSES] THEN
  CONV_TAC NUM_RING);;

let S2N_SSPP_LOOP_STMT =
 `!pc conn server client sdata ssize swc cdata csize cl ap stk tga mmf mcf
   tlsb ea el ev x29v x30v x19v x20v x21v x22v x23v x24v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 (word_add stk (word 240)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     ~(server = word 0) /\ ~(client = word 0) /\
     ~(word_add conn (word s2n_connection__application_protocol) = word 0) /\
     ~(sdata = word 0) /\ ~(cdata = word 0) /\ val swc <= val ssize /\
     val sdata + val ssize < 2 EXP 64 /\ val cdata + val csize < 2 EXP 64 /\
     ALL (nonoverlapping (stk,336))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; server,40; client,24;
          sdata,val ssize; cdata,val csize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          server,40; client,24; sdata,val ssize; cdata,val csize] /\
     ALL (nonoverlapping (server,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          client,24; sdata,val ssize; cdata,val csize] /\
     ALL (nonoverlapping
           (word_add conn (word s2n_connection__application_protocol),256))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          stk,336; tlsb,libs2n_tls_size;
          server,40; client,24; sdata,val ssize; cdata,val csize]
     ==> !k rc fl sv.
           ~(sv = []) /\ LENGTH sv <= k /\ val rc <= val swc
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s =
                     word(pc + s2n_select_server_preference_protocol_loop1) /\
                     read SP s = word_add stk (word 240) /\
                     read X20 s = server /\
                     read X21 s = word_add stk (word 312) /\
                     read X22 s = client /\ read X23 s = conn /\
                     read X24 s = word_add stk (word 311) /\
                     read (memory :> bytes64 server) s = sdata /\
                     read (memory :> bytes32(word_add server (word 8))) s =
                     ssize /\
                     read (memory :> bytes32(word_add server (word 24))) s =
                     rc /\
                     read (memory :> bytes32(word_add server (word 28))) s =
                     swc /\
                     read (memory :> bytes8(word_add server (word 36))) s =
                     fl /\
                     read (memory :> bytelist(word_add sdata (word(val rc)),
                                              val swc - val rc)) s = sv /\
                     read (memory :> bytes64 client) s = cdata /\
                     read (memory :> bytes32(word_add client (word 8))) s =
                     csize /\
                     read (memory :> bytelist(cdata,val csize)) s = cl /\
                     read (memory :> bytes(word_add conn
                            (word s2n_connection__application_protocol),256))
                          s = ap /\
                     read (memory :> bytes64(word_add stk (word 240))) s =
                     x29v /\
                     read (memory :> bytes64(word_add stk (word 248))) s =
                     x30v /\
                     read (memory :> bytes64(word_add stk (word 256))) s =
                     x19v /\
                     read (memory :> bytes64(word_add stk (word 264))) s =
                     x20v /\
                     read (memory :> bytes64(word_add stk (word 272))) s =
                     x21v /\
                     read (memory :> bytes64(word_add stk (word 280))) s =
                     x22v /\
                     read (memory :> bytes64(word_add stk (word 288))) s =
                     x23v /\
                     read (memory :> bytes64(word_add stk (word 296))) s =
                     x24v /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes64(word(pc + got_memcmp))) s =
                     mcf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = x30v /\
                     read SP s = word_add stk (word 336) /\
                     read X19 s = x19v /\ read X20 s = x20v /\
                     read X21 s = x21v /\ read X22 s = x22v /\
                     read X23 s = x23v /\ read X24 s = x24v /\
                     read X29 s = x29v /\ read X30 s = x30v /\
                     (if s2n_alpn_select_gcc13_O2 k sv cl = NONE then
                        read W0 s = word 0xffffffff /\
                        read (memory :> bytes32(word_add tlsb
                               (word tls_s2n_errno))) s =
                        word S2N_ERR_BAD_MESSAGE /\
                        read (memory :> bytes(word_add conn
                               (word s2n_connection__application_protocol),
                               256)) s = ap
                      else
                        read W0 s = word 0 /\
                        !x r. s2n_alpn_select_gcc13_O2 k sv cl = SOME(x,r)
                              ==> (x = NONE
                                   ==> read (memory :> bytes(word_add conn
                                  (word s2n_connection__application_protocol),
                                         256)) s = ap) /\
                                  (!p. x = SOME p
                                       ==> read (memory :> bytelist(word_add
                                  conn
                                  (word s2n_connection__application_protocol),
                                        LENGTH p)) s = p /\
                                           read (memory :> bytes8(word_add
                                  conn
                                  (word(s2n_connection__application_protocol +
                                        LENGTH p)))) s = word 0 /\
                                           read (memory :> bytes(word_add
                                  conn
                                  (word s2n_connection__application_protocol),
                                  256)) s = s2n_alpn_protocol_gcc13_O2 ap p)))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X29; X30;
                            SP] ,,
                 MAYCHANGE [memory :> bytes(stk,336);
                            memory :> bytes(word_add server (word 24),4);
                            memory :> bytes(word_add server (word 36),1);
                            memory :> bytes(word_add conn
                              (word s2n_connection__application_protocol),
                              256);
                            memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* The steps from the current state                                          *)

let S2N_SSPP_STEPS_TAC m =
  W(fun g ->
    let n = int_of_string(String.sub (S2N_SSPP_NEXT_STATE g) 1
              (String.length (S2N_SSPP_NEXT_STATE g) - 1)) in
    ARM_STEPS_TAC S2N_SSPP_EXEC (n--(n + m - 1)));;

(* The bytes of the field after the name and its NUL byte at s0, apart from  *)
(* what the copy writes; and the field at the end of the copy                *)

let S2N_SSPP_TAIL_TAC =
  FIRST_ASSUM(fun th -> if concl th = `LENGTH(p:byte list) <= 255` then
    FIRST_ASSUM(fun ath ->
      if is_eq(concl ath) && rhs(concl ath) = `ap:num` then
        ASSUME_TAC(MATCH_MP S2N_SSPP_TAIL (CONJ th ath))
      else NO_TAC)
    else NO_TAC) THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (conn:int64) (word(LENGTH(p:byte list) + 2385)),
                    255 - LENGTH p)
     (word_add conn (word 2384),val(word_zx(word(LENGTH p):int32):int64))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `LENGTH(p:byte list) <= 255` then
      REWRITE_TAC[MATCH_MP S2N_SSPP_ZX_LEN th] else NO_TAC) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `LENGTH(p:byte list) MOD 2 EXP 64 = LENGTH p` SUBST1_TAC
    THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC];;

let S2N_SSPP_FIELD_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN
     (subst [s,`s:armstate`]
       `read (memory :> bytes(word_add (conn:int64) (word 2384),256)) s =
        s2n_alpn_protocol_gcc13_O2 ap p`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SSPP_PROTOCOL THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD; DIMINDEX_64]) THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n <= 255 ==> n < 2 EXP 64`];
      ALL_TAC]);;

let S2N_SSPP_LOOP = prove
 (S2N_SSPP_LOOP_STMT,
  let start = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and run = S2N_SSPP_RUN_TAC true 1
  and size_facts_tac =
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH(p:byte list) <= 255` then
        let ths = CONJUNCTS(MATCH_MP S2N_SSPP_SIZE th) in
        ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths)
      else NO_TAC) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC mcc THEN
    STRIP_ASSUME_TAC rest) THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stk:int64`; `336`; mk_small_numeral k]
      S2N_SSPP_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC)
   [311; 312] THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`rc:int32`; `fl:byte`; `sv:byte list`] THEN
  STRIP_TAC THEN
  S2N_SSPP_PURE_TAC `LENGTH(sv:byte list) = val(swc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_SSPP_BYTELIST_LENGTH)) THEN
  ASM_SIMP_TAC[S2N_SSPP_SELECT_CONS] THEN
  ASM_CASES_TAC `s2n_ppr_tls_get_protocol_name sv = NONE` THEN
  ASM_REWRITE_TAC[tls_bind] THENL
   [(* A name that cannot be read: S2N_ERR_BAD_MESSAGE *)
    start THEN S2N_SSPP_RUN_TAC false 0 THEN S2N_FINAL_TAC THEN
    S2N_SSPP_W0_FINAL_TAC;
    ALL_TAC] THEN
  (* The name p and the rest r *)
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:byte list` (X_CHOOSE_TAC `r:byte list`) o
    MATCH_MP S2N_SSPP_SOME) THEN
  ASM_REWRITE_TAC[tls_bind] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SSPP_GET_NAME) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(sv:byte list) = 1 + LENGTH(p:byte list) +
                LENGTH(r:byte list)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if lhs(concl th) = `sv:byte list`
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else NO_TAC) THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH(r:byte list) <= k /\
    val(rc:int32) + 1 + LENGTH(p:byte list) = val(swc:int32) - LENGTH r /\
    LENGTH r <= val swc /\ LENGTH r < 2 EXP 32 /\
    val rc + 1 + LENGTH p <= val(ssize:int32)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `swc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`sdata:int64`; `val(rc:int32) + 1`; `val(ssize:int32)`]
    S2N_SSPP_PTR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      `val(rc:int32) + 1 + LENGTH(p:byte list) <= val(ssize:int32)`)) THEN
    ARITH_TAC;
    DISCH_TAC] THEN
  size_facts_tac THEN
  ASM_CASES_TAC `s2n_alpn_contains_gcc13_O2 (LENGTH cl) cl p = NONE` THEN
  ASM_REWRITE_TAC[tls_bind] THENL
   [(* s2n_protocol_preferences_contain fails: S2N_ERR_BAD_MESSAGE *)
    start THEN S2N_SSPP_RUN_TAC true 0 THEN S2N_FINAL_TAC THEN
    S2N_SSPP_W0_FINAL_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:bool` (X_CHOOSE_TAC `r':byte list`) o
    MATCH_MP S2N_SSPP_SOME) THEN
  ASM_REWRITE_TAC[tls_bind] THEN
  ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THENL
   [(* The client's list contains p: p is copied, with a NUL byte *)
    ASM_REWRITE_TAC[option_DISTINCT; S2N_SSPP_UNWIND; S2N_SSPP_UNWIND1] THEN
    start THEN S2N_SSPP_TAIL_TAC THEN
    run THEN S2N_SSPP_SIZE_PC_TAC THEN run THEN
    S2N_SSPP_SIZE_PC_TAC THEN run THEN S2N_PC_TAC[VAL_EQ_0] THEN
    S2N_SSPP_STEPS_TAC 2 THEN
    FIRST_ASSUM(fun th -> if concl th = `LENGTH(p:byte list) <= 255` then
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64;
                                  MATCH_MP S2N_SSPP_ZX_LEN th])
      else NO_TAC) THEN
    run THEN S2N_SSPP_FIELD_TAC THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES; ARITH_RULE `2384 + n = n + 2384`] THEN
    ASM_REWRITE_TAC[] THEN S2N_SSPP_W0_FINAL_TAC;
    ALL_TAC] THEN
  (* The client's list does not contain p: the end, or the next name *)
  ASM_CASES_TAC `r:byte list = []` THENL
   [ASM_REWRITE_TAC[S2N_SSPP_SELECT_NIL; option_DISTINCT; S2N_SSPP_UNWIND;
                    S2N_SSPP_UNWIND1] THEN
    start THEN run THEN S2N_SSPP_END_PC_TAC THEN run THEN S2N_FINAL_TAC THEN
    S2N_SSPP_W0_FINAL_TAC;
    ENSURES_INIT_TAC "s0" THEN S2N_SSPP_REST_TAC THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN S2N_SSPP_MORE_PC_TAC THEN S2N_SSPP_IH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof: the steps to the loop head (the pointers are not NULL), the    *)
(* empty server's list, and the loop.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SSPP_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)])
  and start = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and forget_length_tac =
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `LENGTH(sv:byte list) = val(swc:int32) - val(src:int32)`)) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `server:int64`; `client:int64`;
    `sdata:int64`; `ssize:int32`; `src:int32`; `swc:int32`; `sfl:byte`;
    `sv:byte list`; `cdata:int64`; `csize:int32`; `cl:byte list`; `ap:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 336 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `mcf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC mcc THEN STRIP_ASSUME_TAC rest) THEN
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  S2N_SSPP_PURE_TAC `LENGTH(sv:byte list) = val(swc:int32) - val(src:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_SSPP_BYTELIST_LENGTH)) THEN
  ASM_CASES_TAC `sv:byte list = []` THENL
   [(* An empty server's list: no protocol *)
    SUBGOAL_THEN `swc:int32 = src` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ] THEN
      UNDISCH_TAC `LENGTH(sv:byte list) = val(swc:int32) - val(src:int32)` THEN
      UNDISCH_TAC `val(src:int32) <= val(swc:int32)` THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LENGTH; S2N_SSPP_SELECT_NIL; option_DISTINCT;
                    S2N_SSPP_UNWIND; S2N_SSPP_UNWIND1] THEN
    forget_length_tac THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `swc:int32 = src` then
        start THEN run THEN
        S2N_PC_TAC[th; WORD_ZX_ZX_32_64; WORD_SUB_REFL; VAL_WORD_0] THEN
        run THEN S2N_FINAL_TAC THEN S2N_SSPP_W0_FINAL_TAC
      else NO_TAC);
    ALL_TAC] THEN
  (* A non-empty list: the loop *)
  SUBGOAL_THEN `~(swc:int32 = src)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(sv:byte list = [])` THEN
    ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; SUB_REFL];
    ALL_TAC] THEN
  forget_length_tac THEN
  start THEN run THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `server:int64`; `client:int64`;
    `sdata:int64`; `ssize:int32`; `swc:int32`; `cdata:int64`; `csize:int32`;
    `cl:byte list`; `ap:num`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `mcf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `x29_init:int64`; `returnaddress:int64`; `x19_init:int64`;
    `x20_init:int64`; `x21_init:int64`; `x22_init:int64`; `x23_init:int64`;
    `x24_init:int64`] S2N_SSPP_LOOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      if is_comb w && is_comb(rator w) &&
         rator(rator w) = `aligned:num->int64->bool`
      then ALIGNED_WORD_TAC else NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`LENGTH(sv:byte list)`; `src:int32`; `sfl:byte`;
    `sv:byte list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_SSPP_BIGSTEP_TAC THEN S2N_FINAL_TAC);;
