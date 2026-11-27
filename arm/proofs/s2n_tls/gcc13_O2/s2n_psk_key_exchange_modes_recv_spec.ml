(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_psk_key_exchange_modes_recv(conn, extension) in the image: the        *)
(* receipt by a server of the psk_key_exchange_modes extension of a          *)
(* ClientHello (RFC 8446, 4.2.9: a vector of modes, one byte each, with a    *)
(* length of 1 byte; psk_ke is 0 and psk_dhe_ke is 1), whose data are the    *)
(* bytes l between the read and write cursors of the struct s2n_stuffer at   *)
(* extension (as in s2n_stuffer_read_bytes_spec.ml), for the struct          *)
(* s2n_connection at conn. If conn is NULL, the error S2N_ERR_NULL is        *)
(* reported. Otherwise the function reads the length n of the vector with    *)
(* s2n_stuffer_read_uint8 (which fails with S2N_ERR_NULL for a NULL          *)
(* extension and S2N_ERR_STUFFER_OUT_OF_DATA if l is empty). If n is larger  *)
(* than the bytes left, or 0, the vector is ignored: the result is 0 and     *)
(* nothing else is read. Otherwise it reads the modes one by one with        *)
(* s2n_stuffer_read_uint8, up to n of them, and stops at the first mode 1    *)
(* (psk_dhe_ke): it then sets the 32-bit field                               *)
(* s2n_connection__psk_params__psk_ke_mode of the connection to 2 (the value *)
(* that the code stores for psk_dhe_ke), leaving the modes after it unread.  *)
(* Other modes (psk_ke among them) are skipped. The result is 0, or -1 on    *)
(* the errors above. The decoder s2n_get_psk_ke_modes_gcc13_O2 below gives   *)
(* this in the style of common/tls13.ml: SOME(found,r) with found true if    *)
(* psk_dhe_ke is recorded and r the bytes left after those read, NONE (for   *)
(* an empty l) for the error.                                                *)
(*                                                                           *)
(* The relation with the decoder tls_get_psk_key_exchange_modes of           *)
(* common/tls13.ml (the lemmas after the decoder): for a vector that the     *)
(* RFC's decoder accepts, psk_dhe_ke is recorded exactly if it is among the  *)
(* modes, the read cursor being left after its first occurrence (FOUND), or  *)
(* after the vector if it is not there (NOT_FOUND). The vectors that the     *)
(* RFC's decoder rejects, a length larger than the bytes left or of 0, are   *)
(* ignored without an error (IGNORED); RFC 8446 (6) asks for a decode_error  *)
(* alert for data that cannot be parsed. The only error is for no byte at    *)
(* all (NONE).                                                               *)
(*                                                                           *)
(* The function uses 64 bytes of stack for its frame and 80 more for         *)
(* s2n_stuffer_read_uint8. The statement assumes the invariants of a valid   *)
(* stuffer that s2n_stuffer_read_uint8 needs, and that the data of its blob  *)
(* are not NULL (otherwise s2n_stuffer_read_uint8 fails after advancing the  *)
(* cursor).                                                                  *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;

let () = ignore(layout "s2n_connection__psk_params__psk_ke_mode");;

(* ------------------------------------------------------------------------- *)
(* What the function does, as a decoder: the length n, then (if it fits)     *)
(* the scan of at most n modes for the first psk_dhe_ke (1).                 *)
(* ------------------------------------------------------------------------- *)

let s2n_psk_ke_scan_gcc13_O2 = new_recursive_definition num_RECURSION
 `(s2n_psk_ke_scan_gcc13_O2 0 (r:byte list) = SOME(F,r)) /\
  (s2n_psk_ke_scan_gcc13_O2 (SUC k) r =
     tls_bind (tls_get_u8 r)
      (\m r. if m = word 1 then SOME(T,r)
             else s2n_psk_ke_scan_gcc13_O2 k r))`;;

let s2n_get_psk_ke_modes_gcc13_O2 = new_definition
 `s2n_get_psk_ke_modes_gcc13_O2 l =
    tls_bind (tls_get_u8 l)
     (\n r. if LENGTH r < val n then SOME(F,r)
            else s2n_psk_ke_scan_gcc13_O2 (val n) r)`;;

(* ------------------------------------------------------------------------- *)
(* The scan over explicit lists of modes (SCAN_APPEND, SCAN_FOUND), and by   *)
(* indices (SCAN_EL_FOUND, SCAN_EL_NOT_FOUND).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_KE_SCAN_APPEND = prove
 (`!ms r. ~MEM (word 1) ms
          ==> s2n_psk_ke_scan_gcc13_O2 (LENGTH ms) (APPEND ms r) = SOME(F,r)`,
  LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[LENGTH; APPEND; MEM; DE_MORGAN_THM; s2n_psk_ke_scan_gcc13_O2;
               tls_get_u8; NOT_CONS_NIL; HD; TL; tls_bind] THEN
  MESON_TAC[]);;

let S2N_PSK_KE_SCAN_FOUND = prove
 (`!ms1 ms2 r.
     ~MEM (word 1) ms1
     ==> s2n_psk_ke_scan_gcc13_O2 (LENGTH ms1 + SUC(LENGTH ms2))
          (APPEND ms1 (CONS (word 1) (APPEND ms2 r))) =
         SOME(T,APPEND ms2 r)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND; MEM; DE_MORGAN_THM] THENL
   [REWRITE_TAC[ADD_CLAUSES; s2n_psk_ke_scan_gcc13_O2; tls_get_u8;
                NOT_CONS_NIL; HD; TL; tls_bind];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `SUC a + b = SUC(a + b)`] THEN
    ONCE_REWRITE_TAC[s2n_psk_ke_scan_gcc13_O2] THEN
    REWRITE_TAC[tls_get_u8; NOT_CONS_NIL; HD; TL; tls_bind] THEN
    SUBGOAL_THEN `~(h:byte = word 1)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]]);;

let S2N_PSK_KE_SCAN_EL_FOUND = prove
 (`!k j r.
     j < k /\ k <= LENGTH r /\ EL j r = word 1 /\
     (!i. i < j ==> ~(EL i r = word 1))
     ==> s2n_psk_ke_scan_gcc13_O2 k r =
         SOME(T,SUB_LIST(j + 1,LENGTH r - (j + 1)) r)`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_psk_ke_scan_gcc13_O2; tls_get_u8; NOT_CONS_NIL; HD; TL;
              tls_bind; LE_SUC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `j = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EL; HD]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    REWRITE_TAC[num_CONV `1`; SUB_LIST_CLAUSES; SUB_SUC; SUB_0;
                SUB_LIST_LENGTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(h:byte = word 1)` (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[EL; HD] THEN
    ASM_MESON_TAC[LT_NZ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j - 1`; `t:byte list`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_ARITH_TAC;
      UNDISCH_TAC `EL j (CONS (h:byte) t) = word 1` THEN
      SUBGOAL_THEN `j = SUC(j - 1)` (fun th -> GEN_REWRITE_TAC
        (LAND_CONV o LAND_CONV o LAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EL; TL]];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
      REWRITE_TAC[EL; TL] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `j + 1 = SUC((j - 1) + 1)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[SUB_LIST_CLAUSES]] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let S2N_PSK_KE_SCAN_EL_NOT_FOUND = prove
 (`!k r.
     k <= LENGTH r /\ (!i. i < k ==> ~(EL i r = word 1))
     ==> s2n_psk_ke_scan_gcc13_O2 k r =
         SOME(F,SUB_LIST(k,LENGTH r - k) r)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[s2n_psk_ke_scan_gcc13_O2; SUB_0; SUB_LIST_LENGTH];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_psk_ke_scan_gcc13_O2; tls_get_u8; NOT_CONS_NIL; HD; TL;
              tls_bind; LE_SUC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(h:byte = word 1)` (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[EL; HD; LT_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:byte list`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
    REWRITE_TAC[EL; TL] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; SUB_SUC]);;

(* ------------------------------------------------------------------------- *)
(* The relation with RFC 8446. FOUND and NOT_FOUND: for a vector of modes ms *)
(* that the RFC's decoder accepts, psk_dhe_ke is recorded exactly if it is   *)
(* in ms, with the cursor after its first occurrence or after the vector.    *)
(* IGNORED: a length larger than the bytes after it, or of 0, which the      *)
(* RFC's decoder rejects, is ignored (nothing recorded, the cursor after the *)
(* length). NONE: the error is for no byte at all.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEM_TLS_UINT1 = prove
 (`!n. tls_uint 1 n = [word(n MOD 256):byte]`,
  GEN_TAC THEN REWRITE_TAC[tls_uint; ONE; bytelist_of_num; REVERSE; APPEND]);;

let S2N_PKEM_VAL_LENGTH = prove
 (`!n. n <= 2 EXP 8 - 1 ==> val(word(n MOD 256):byte) = n`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n <= 2 EXP 8 - 1` THEN ARITH_TAC);;

let S2N_GET_PSK_KE_MODES_GCC13_O2_FOUND = prove
 (`!l ms ms1 ms2 r.
     tls_get_psk_key_exchange_modes l = SOME(ms,r) /\
     ms = APPEND ms1 (CONS (word 1) ms2) /\ ~MEM (word 1) ms1
     ==> s2n_get_psk_ke_modes_gcc13_O2 l = SOME(T,APPEND ms2 r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
    TLS_DECODES_GET_PSK_KEY_EXCHANGE_MODES] THEN
  REWRITE_TAC[tls_psk_key_exchange_modes_wf; tls_bounded;
              tls_psk_key_exchange_modes; tls_vector; S2N_PKEM_TLS_UINT1] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; LENGTH]) THEN
  REWRITE_TAC[s2n_get_psk_ke_modes_gcc13_O2; APPEND; tls_get_u8;
              NOT_CONS_NIL; HD; TL; tls_bind] THEN
  ASM_SIMP_TAC[S2N_PKEM_VAL_LENGTH; LENGTH_APPEND; LENGTH] THEN
  REWRITE_TAC[ARITH_RULE `~((a + SUC b) + c < a + SUC b)`] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  ASM_SIMP_TAC[S2N_PSK_KE_SCAN_FOUND]);;

let S2N_GET_PSK_KE_MODES_GCC13_O2_NOT_FOUND = prove
 (`!l ms r.
     tls_get_psk_key_exchange_modes l = SOME(ms,r) /\ ~MEM (word 1) ms
     ==> s2n_get_psk_ke_modes_gcc13_O2 l = SOME(F,r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
    TLS_DECODES_GET_PSK_KEY_EXCHANGE_MODES] THEN
  REWRITE_TAC[tls_psk_key_exchange_modes_wf; tls_bounded;
              tls_psk_key_exchange_modes; tls_vector; S2N_PKEM_TLS_UINT1] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[s2n_get_psk_ke_modes_gcc13_O2; APPEND; tls_get_u8;
              NOT_CONS_NIL; HD; TL; tls_bind] THEN
  ASM_SIMP_TAC[S2N_PKEM_VAL_LENGTH] THEN
  REWRITE_TAC[LENGTH_APPEND; ARITH_RULE `~(a + b < a)`] THEN
  ASM_SIMP_TAC[S2N_PSK_KE_SCAN_APPEND]);;

let S2N_GET_PSK_KE_MODES_GCC13_O2_IGNORED = prove
 (`!l. ~(l = []) /\ (LENGTH l < 1 + val(HD l) \/ HD l = word 0)
       ==> s2n_get_psk_ke_modes_gcc13_O2 l = SOME(F,TL l) /\
           tls_get_psk_key_exchange_modes l = NONE`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; HD; TL; LENGTH] THEN
  REWRITE_TAC[s2n_get_psk_ke_modes_gcc13_O2; tls_get_u8; NOT_CONS_NIL; HD;
              TL; tls_bind] THEN
  REWRITE_TAC[ARITH_RULE `SUC n < 1 + v <=> n < v`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN CONJ_TAC) THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT; s2n_psk_ke_scan_gcc13_O2] THEN
    REWRITE_TAC[COND_ID];
    ALL_TAC] THEN
  REWRITE_TAC[tls_get_psk_key_exchange_modes; tls_get_vector; tls_get_uint;
              tls_get_bytes; LENGTH; ARITH_RULE `1 <= SUC n`] THEN
  REWRITE_TAC[num_CONV `1`; SUB_LIST_CLAUSES; tls_bind; LENGTH] THEN
  REWRITE_TAC[GSYM(num_CONV `1`); tls_num; REVERSE; APPEND; num_of_bytelist;
              MULT_CLAUSES; ADD_CLAUSES; SUB_SUC; SUB_0; SUB_LIST_LENGTH] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
  REWRITE_TAC[COND_ID]);;

let S2N_GET_PSK_KE_MODES_GCC13_O2_NONE = prove
 (`!l. s2n_get_psk_ke_modes_gcc13_O2 l = NONE <=> l = []`,
  GEN_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[s2n_get_psk_ke_modes_gcc13_O2; tls_get_u8; tls_bind]] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[s2n_get_psk_ke_modes_gcc13_O2; tls_get_u8; tls_bind] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  ASM_CASES_TAC `?j. j < val(HD l:byte) /\ EL j (TL l) = word 1` THENL
   [FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[num_WOP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`val(HD l:byte)`; `j:num`; `TL l:byte list`]
      S2N_PSK_KE_SCAN_EL_FOUND) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[NOT_LT; LT_TRANS]; ALL_TAC];
    MP_TAC(SPECL [`val(HD l:byte)`; `TL l:byte list`]
      S2N_PSK_KE_SCAN_EL_NOT_FOUND) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[NOT_LT]; ALL_TAC]] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension mode bdata bsize rc wc l pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0) /\ ~(extension = word 0)
      ==> ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (extension,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping
                (word_add conn
                  (word s2n_connection__psk_params__psk_ke_mode),4))
           [word pc,libs2n_size; word_sub stackpointer (word 144),144;
            tlsb,libs2n_tls_size; extension,40; bdata,val bsize])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_key_exchange_modes_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               read (memory :> bytes32
                      (word_add conn
                        (word s2n_connection__psk_params__psk_ke_mode))) s =
               mode /\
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
               (if conn = word 0 \/ extension = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_get_psk_ke_modes_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read X0 s = word 0 /\
                  !found r.
                     s2n_get_psk_ke_modes_gcc13_O2 l = SOME(found,r)
                     ==> read (memory :> bytes32
                                (word_add extension (word 24))) s =
                         word(val wc - LENGTH r) /\
                         read (memory :> bytes32
                           (word_add conn
                             (word s2n_connection__psk_params__psk_ke_mode)))
                              s =
                         (if found then word 2 else mode)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)] ,,
           (if conn = word 0 \/ extension = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add extension (word 24),4);
                   memory :> bytes(word_add conn
                     (word s2n_connection__psk_params__psk_ke_mode),4);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
