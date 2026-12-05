(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contract hypotheses of s2n_sendv_with_offset_impl_spec.ml discharged for  *)
(* the callees s2n_sendv_with_offset_total_size, s2n_early_data_validate_    *)
(* send and s2n_post_handshake_send from the theorems of their spec files.   *)
(*                                                                           *)
(* The contracts of the statement of s2n_sendv_with_offset_impl are too      *)
(* strong for the code in these clauses, so that each lemma below is about   *)
(* a corrected contract (defined here, with the text of the original and the *)
(* added hypotheses), which the lemma proves for the callee:                 *)
(*                                                                           *)
(* - s2n_sendv_total_size_contract_gcc13_O2: for an address out that is      *)
(*   NULL the function reports S2N_ERR_NULL and returns -1 even for a valid  *)
(*   array, while the contract promises success. The corrected contract      *)
(*   (s2n_sendv_total_size_contract2_gcc13_O2) adds ~(out = word 0). The     *)
(*   lemma assumes the number of iovecs is below 2^31 (as the statement)     *)
(*   and a stack window of 16 to 2^64 bytes.                                 *)
(* - s2n_sendv_early_data_contract_gcc13_O2: the contract promises 0 or -1   *)
(*   for any connection, with no hypothesis about its contents, while the    *)
(*   callee s2n_is_early_data_io is proved only for connections whose        *)
(*   handshake indices are in range (the handshake type below 256 and the   *)
(*   message number below 32), for the tables of handshakes of the image,    *)
(*   and for a connection apart from the stack, and the contract of          *)
(*   s2n_connection_get_remaining_early_data_size (not proved: it is a       *)
(*   hypothesis of the lemma, for any connection that is not NULL) is        *)
(*   needed. The corrected contract                                          *)
(*   (s2n_sendv_early_data_contract2_gcc13_O2) adds those hypotheses, with   *)
(*   the fields of the connection as ghosts.                                 *)
(* - s2n_sendv_psend_contract_gcc13_O2: for a NULL connection the function   *)
(*   reports S2N_ERR_NULL and returns -1 whatever version byte is at         *)
(*   address 163, but the contract promises 0 for a version up to 33 (and    *)
(*   no write of the thread-local block); and the contract does not say that *)
(*   the thread-local block is apart from the image, its data and the        *)
(*   environment, nor that the regions ws that the callees may change are    *)
(*   apart from the stack window, the image, its data and the environment,   *)
(*   which the function needs to keep its frame across the calls. The        *)
(*   corrected contract (s2n_sendv_psend_contract2_gcc13_O2) adds ~(conn =   *)
(*   word 0) and those two disjointness facts. The lemma takes the contracts *)
(*   of the four callees (s2n_post_handshake_write_records, s2n_key_update_  *)
(*   send, s2n_tls13_server_nst_send and s2n_stuffer_resize, of the form of  *)
(*   s2n_post_handshake_send_spec.ml, which are not proved) as hypotheses,   *)
(*   for a connection that is not NULL, and the window of the contract is    *)
(*   32 bytes more than theirs (the frame of the function).                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sendv_with_offset_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sendv_with_offset_total_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* The array of words, the total and the validity of the offset, as a108's *)
let S2N_SCD_WORDS_EQ = prove
 (`!iovs:(int64#int64)list.
     s2n_sendv_words_gcc13_O2 iovs = s2n_svts_words_gcc13_O2 iovs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[s2n_sendv_words_gcc13_O2; s2n_svts_words_gcc13_O2];
    SPEC_TAC(`h:int64#int64`,`h:int64#int64`) THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[s2n_sendv_words_gcc13_O2; s2n_svts_words_gcc13_O2] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_SCD_TOTAL_EQ = prove
 (`!iovs:(int64#int64)list.
     s2n_sendv_total_gcc13_O2 iovs = s2n_svts_total_gcc13_O2 iovs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[s2n_sendv_total_gcc13_O2; s2n_svts_total_gcc13_O2];
    SPEC_TAC(`h:int64#int64`,`h:int64#int64`) THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[s2n_sendv_total_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_SCD_VALID_EQ = prove
 (`!bufs (iovs:(int64#int64)list) offs.
     s2n_sendv_total_valid_gcc13_O2 bufs iovs offs <=>
     ~(bufs = word 0 /\ ~(iovs = [])) /\ s2n_svts_valid_gcc13_O2 iovs offs`,
  REWRITE_TAC[s2n_sendv_total_valid_gcc13_O2; s2n_svts_valid_gcc13_O2;
              S2N_SCD_TOTAL_EQ] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The corrected contract of s2n_sendv_with_offset_total_size: that of       *)
(* s2n_sendv_total_size_contract_gcc13_O2 (s2n_sendv_with_offset_impl_       *)
(* spec.ml) for an address out that is not NULL (with a NULL out the         *)
(* function reports S2N_ERR_NULL and returns -1 whatever the array is).      *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_total_size_contract2_gcc13_O2 = new_definition
 `s2n_sendv_total_size_contract2_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (bufs:int64) (iovs:(int64#int64)list) <=>
  !offs out returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(out = word 0) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; bufs,16 * LENGTH iovs; out,8] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; bufs,16 * LENGTH iovs; out,8] /\
     ALL (nonoverlapping (out,8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; bufs,16 * LENGTH iovs]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = bufs /\ read X1 s = word(LENGTH iovs) /\
               read X2 s = offs /\ read X3 s = out /\
               read (memory :> bytes(bufs,16 * LENGTH iovs)) s =
               s2n_sendv_words_gcc13_O2 iovs /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (s2n_sendv_total_valid_gcc13_O2 bufs iovs offs /\
                read X0 s = word 0 /\
                read (memory :> bytes64 out) s =
                word(s2n_sendv_total_gcc13_O2 iovs - val offs) \/
                ~s2n_sendv_total_valid_gcc13_O2 bufs iovs offs /\
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(out,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* A window below the stack pointer inside a larger one *)
let S2N_SCD_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SCD_NOV_SUB = prove
 (`!(a:int64) m (b:int64) n (c:int64) k.
     contained (a,m) (b,n) /\ nonoverlapping (b,n) (c,k)
     ==> nonoverlapping (a,m) (c,k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64),(n:num)` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SCD_ENSURES_PREPOST = prove
 (`!step (P:A->bool) P' Q Q' C.
     ensures step P Q C
     ==> (!x. P' x ==> P x) /\ (!x. Q x ==> Q' x)
         ==> ensures step P' Q' C`,
  MESON_TAC[ENSURES_PREPOSTCONDITION_THM]);;

(* ------------------------------------------------------------------------- *)
(* SUBSUMED_MAYCHANGE_TAC of common/relational.ml, with the containment of   *)
(* regions of the stack (symbolic sizes) taken from the assumptions.         *)
(* ------------------------------------------------------------------------- *)

let S2N_SCD_SUBSUMED_ASSIGNS_TAC =
  MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
  (MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
   CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV THEN NO_TAC) ORELSE
  CONV_TAC(BINOP_CONV(RAND_CONV COMPONENT_CANON_CONV)) THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS) THEN
  TRY(MATCH_ACCEPT_TAC SUBSUMED_ASSIGNS_SUBCOMPONENT) THEN
  GEN_REWRITE_TAC (BINOP_CONV o TRY_CONV)
   [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
    ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  (CONTAINED_TAC ORELSE
   (REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC));;

let S2N_SCD_SUBSUMED_MAYCHANGE_TAC =
  let lemma_step = prove
   (`(D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
     ==> (D ,, D = D ==> (C1 ,, C2) subsumed D)`,
    MESON_TAC[SUBSUMED_FOR_SEQ])
  and lemma_start = prove
   (`D ,, D = D /\
     (D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
    ==> (C1 ,, C2) subsumed D`,
    MESON_TAC[SUBSUMED_FOR_SEQ]) in
  let rec tac gl =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; SUBSUMED_ID_MAYCHANGE_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [SUBSUMED_ID_MAYCHANGE_TAC; tac]) ORELSE
    S2N_SCD_SUBSUMED_ASSIGNS_TAC) gl in
  MATCH_ACCEPT_TAC SUBSUMED_TRIVIAL ORELSE (
  CONV_TAC(BINOP_CONV MAYCHANGE_CANON_CONV) THEN
  TRY(MATCH_MP_TAC lemma_start THEN CONJ_TAC THENL
       [MAYCHANGE_IDEMPOT_TAC THEN NO_TAC; CONJ_TAC] THEN
      REPEAT(MATCH_MP_TAC lemma_step THEN CONJ_TAC) THEN
      DISCH_THEN(K ALL_TAC)) THEN
  tac);;

let S2N_SCD_ANT_TAC =
  let nsym = ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] in
  let sub = MATCH_MP_TAC S2N_SCD_NOV_SUB THEN
            MAP_EVERY EXISTS_TAC [`word_sub (stackpointer:int64) (word n)`;
                                  `n:num`] THEN
            ASM_REWRITE_TAC[] in
  let one = FIRST [FIRST_ASSUM ACCEPT_TAC;
                   sub THEN NO_TAC;
                   nsym THEN FIRST_ASSUM ACCEPT_TAC;
                   nsym THEN sub THEN NO_TAC] in
  REPEAT CONJ_TAC THEN
  FIRST [one; DISCH_TAC THEN REPEAT CONJ_TAC THEN one];;

let S2N_SCD_DISCHARGE_STMT =
 `!n pc tga tlsb ea el ev bufs (iovs:(int64#int64)list).
     LENGTH iovs < 2 EXP 31 /\ 16 <= n /\ n < 2 EXP 64
     ==> s2n_sendv_total_size_contract2_gcc13_O2
          (word(pc + s2n_sendv_with_offset_total_size)) n pc tga tlsb ea el ev
          bufs iovs`;;

let S2N_SENDV_TOTAL_SIZE_CONTRACT_DISCHARGED = prove
 (S2N_SCD_DISCHARGE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sendv_total_size_contract2_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`offs:int64`; `out:int64`; `returnaddress:int64`;
                       `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `contained (word_sub (stackpointer:int64) (word 16),16)
                          (word_sub stackpointer (word n),n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCD_CONTAINED_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`bufs:int64`; `iovs:(int64#int64)list`; `offs:int64`;
                `out:int64`; `pc:num`; `returnaddress:int64`;
                `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                `el:num`; `ev:num`]
    S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[ALL] THEN ANTS_TAC THENL [S2N_SCD_ANT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_X_ASSUM(fun th ->
    EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC(MATCH_MP S2N_SCD_ENSURES_PREPOST th)]) THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_SCD_SUBSUMED_MAYCHANGE_TAC;
    CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THENL
     [REWRITE_TAC[S2N_SCD_WORDS_EQ];
      STRIP_TAC THEN ASM_REWRITE_TAC[S2N_SCD_VALID_EQ; S2N_SCD_TOTAL_EQ] THEN
      ASM_CASES_TAC `bufs:int64 = word 0 /\
                     ~(iovs:(int64#int64)list = [])` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `s2n_svts_valid_gcc13_O2 iovs offs` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The corrected contract of s2n_early_data_validate_send: that of           *)
(* s2n_sendv_early_data_contract_gcc13_O2 (s2n_sendv_with_offset_impl_       *)
(* spec.ml) for connections for which the function and its callees can be    *)
(* proved: for a connection that is not NULL, apart from the stack window    *)
(* (it reads it), whose fields have the contents fl, mode, eds, sm, htype    *)
(* and mn (the indices of the table of handshakes are in range), with the    *)
(* tables of handshakes of the image (the 16-bit and 32-bit entries that     *)
(* s2n_is_early_data_io reads). For a NULL connection the result is -1.      *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_early_data_contract2_gcc13_O2 = new_definition
 `s2n_sendv_early_data_contract2_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) <=>
  !conn size fl mode eds sm htype mn hs12 returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ val htype < 256 /\ val mn < 32 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word n),n))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = size /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s = eds /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__message_number)))
                         s = mn) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 \/ read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

let S2N_SCD_EDV_DISCHARGE_STMT =
 `!n pc tga tlsb ea el ev.
     272 <= n /\ n < 2 EXP 64 /\
     (!conn. ~(conn = word 0)
             ==> s2n_edvs_remaining_contract_gcc13_O2
                  (word(pc + s2n_connection_get_remaining_early_data_size))
                  224 pc tga tlsb ea el ev conn)
     ==> s2n_sendv_early_data_contract2_gcc13_O2
          (word(pc + s2n_early_data_validate_send)) n pc tga tlsb ea el ev`;;

let S2N_SCD_EDV_ANT_TAC =
  let nsym = ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] in
  let sub = MATCH_MP_TAC S2N_SCD_NOV_SUB THEN
            MAP_EVERY EXISTS_TAC [`word_sub (stackpointer:int64) (word n)`;
                                  `n:num`] THEN
            ASM_REWRITE_TAC[] in
  let one = FIRST [FIRST_ASSUM ACCEPT_TAC;
                   sub THEN NO_TAC;
                   nsym THEN FIRST_ASSUM ACCEPT_TAC;
                   nsym THEN sub THEN NO_TAC] in
  REPEAT CONJ_TAC THEN
  FIRST [one;
         DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `conn:int64` o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_edvs_remaining_contract_gcc13_O2"))
              (concl th))) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         DISCH_TAC THEN one];;

let S2N_SENDV_EARLY_DATA_CONTRACT_DISCHARGED = prove
 (S2N_SCD_EDV_DISCHARGE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sendv_early_data_contract2_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`conn:int64`; `size:int32`; `fl:int32`; `mode:int32`;
    `eds:int32`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `contained (word_sub (stackpointer:int64) (word 272),272)
                          (word_sub stackpointer (word n),n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SCD_CONTAINED_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)
                ==> nonoverlapping (conn,s2n_connection_size)
                      (word_sub (stackpointer:int64) (word 272),272)`
   ASSUME_TAC THENL
   [DISCH_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC S2N_SCD_NOV_SUB THEN
    MAP_EVERY EXISTS_TAC [`word_sub (stackpointer:int64) (word n)`;
                          `n:num`] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC)];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `size:int32`; `fl:int32`; `mode:int32`;
    `eds:int32`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
    S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[ALL] THEN ANTS_TAC THENL [S2N_SCD_EDV_ANT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_X_ASSUM(fun th ->
    EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC(MATCH_MP S2N_SCD_ENSURES_PREPOST th)]) THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    COND_CASES_TAC THEN S2N_SCD_SUBSUMED_MAYCHANGE_TAC;
    CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The corrected contract of s2n_post_handshake_send: that of                *)
(* s2n_sendv_psend_contract_gcc13_O2 (s2n_sendv_with_offset_impl_spec.ml)    *)
(* for a connection that is not NULL (with a NULL conn the function reports  *)
(* S2N_ERR_NULL and returns -1, writing the thread-local block, whatever     *)
(* the version byte read at address 163 is), with the thread-local block     *)
(* apart from the image, its data and the environment, and the regions ws    *)
(* that the callees may change apart from the stack window, the image, its   *)
(* data and the environment (the callees write their frames and ws; with     *)
(* ws overlapping the stack no frame is kept).                               *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_psend_contract2_gcc13_O2 = new_definition
 `s2n_sendv_psend_contract2_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (conn:int64) (blocked:int64)
    (vw:num->num->num->num->num->bool) (ws:(int64#num)list) <=>
  !ver cv1a lwe cv1b cv2a act cv2b cv3 osize orc owc returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(conn = word 0) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     vw cv1a cv1b cv2a cv2b cv3 /\
     val orc <= val owc /\ val owc <= val osize /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size; blocked,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (\r. ALL (nonoverlapping r) ws)
         [word_sub stackpointer (word n),n; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               ver /\
               read (memory :> bytes(word_add conn (word 4),108)) s = cv1a /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__last_write_elapsed))) s = lwe /\
               read (memory :> bytes(word_add conn (word 120),1632)) s =
               cv1b /\
               read (memory :> bytes(word_add conn (word 1912),168)) s =
               cv2a /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__active_application_bytes_consumed))
                    ) s = act /\
               read (memory :> bytes(word_add conn (word 2088),16)) s =
               cv2b /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (val ver <= 33 /\ read X0 s = word 0 \/
                33 < val ver /\
                (bit 31 (read X0 s) \/
                     (?cv1a' cv1b' cv2a' cv2b' cv3' orc' owc'.
                        vw cv1a' cv1b' cv2a' cv2b' cv3' /\
                        val orc' <= val owc' /\ val owc' <= val osize /\
                        read (memory :> bytes(word_add conn (word 4),108))
                             s = cv1a' /\
                        read (memory :> bytes(word_add conn (word 120),1632))
                             s = cv1b' /\
                        read (memory :> bytes(word_add conn (word 1912),168))
                             s = cv2a' /\
                        read (memory :> bytes(word_add conn (word 2088),16))
                             s = cv2b' /\
                        read (memory :> bytes(word_add conn (word 2112),2168))
                             s = cv3' /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__read_cursor))) s =
                        orc' /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__write_cursor))) s =
                        owc'))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           (if val ver <= 33
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                            memory :> bytes(tlsb,libs2n_tls_size)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) ws)))`;;

(* The lemma: n = m + 32 (the frame of the function and the window of the   *)
(* callees), and the contracts of the four callees for a connection that is  *)
(* not NULL (their arguments are those that the code passes).                *)

let S2N_SCD_PSD_DISCHARGE_STMT =
 `!n m pc tga tlsb ea el ev conn blocked
    (vw:num->num->num->num->num->bool) (ws:(int64#num)list).
     n = m + 32 /\
     (~(conn = word 0)
      ==> s2n_psend_step_contract_gcc13_O2
           (word(pc + s2n_post_handshake_write_records)) m pc tga tlsb ea el
           ev conn conn blocked [blocked,4] vw ws /\
          s2n_psend_step_contract_gcc13_O2
           (word(pc + s2n_key_update_send)) m pc tga tlsb ea el ev conn conn
           blocked [blocked,4] vw ws /\
          s2n_psend_step_contract_gcc13_O2
           (word(pc + s2n_tls13_server_nst_send)) m pc tga tlsb ea el ev conn
           conn blocked [blocked,4] vw ws /\
          s2n_psend_step_contract_gcc13_O2
           (word(pc + s2n_stuffer_resize)) m pc tga tlsb ea el ev conn
           (word_add conn (word s2n_connection__handshake__io)) (word 0) []
           vw ws)
     ==> s2n_sendv_psend_contract2_gcc13_O2
          (word(pc + s2n_post_handshake_send)) n pc tga tlsb ea el ev conn
          blocked vw ws`;;

let S2N_SENDV_PSEND_CONTRACT_DISCHARGED = prove
 (S2N_SCD_PSD_DISCHARGE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th))) THEN
  REWRITE_TAC[s2n_sendv_psend_contract2_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`ver:byte`; `cv1a:num`; `lwe:int64`; `cv1b:num`;
    `cv2a:num`; `act:int64`; `cv2b:num`; `cv3:num`; `osize:int32`;
    `orc:int32`; `owc:int32`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `blocked:int64`; `ver:byte`; `cv1a:num`;
    `lwe:int64`; `cv1b:num`; `cv2a:num`; `act:int64`; `cv2b:num`; `cv3:num`;
    `osize:int32`; `orc:int32`; `owc:int32`;
    `vw:num->num->num->num->num->bool`; `ws:(int64#num)list`; `m:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_POST_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[ALL] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_SCD_ENSURES_PREPOST
      (REWRITE_RULE[ASSUME `~(conn:int64 = word 0)`] th))) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_CASES_TAC `val (ver:byte) <= 33` THEN ASM_REWRITE_TAC[] THEN
  TRY(FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_LE] o
        check (fun th -> concl th = `~(val (ver:byte) <= 33)`))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`cv1a':num`; `cv1b':num`; `cv2a':num`; `cv2b':num`;
                        `cv3':num`; `orc':int32`; `owc':int32`] THEN
  ASM_REWRITE_TAC[]);;
