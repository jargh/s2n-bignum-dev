(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_iow_flush_fair_wb_spec.ml, the statement of   *)
(* s2n_iow_flush_fair_spec.ml with the counter wire_bytes_out after a failed *)
(* flush, and then of that of s2n_iow_flush_fair_spec.ml, which follows from *)
(* it. It is the proof of s2n_iow_flush_proof.ml (the proof of s2n_flush for *)
(* no pending alert in s2n_flush_proof.ml: copies of its helpers, named      *)
(* S2N_SFP_IF_), with the callback contract s2n_send_contract_of1 fair at    *)
(* the window n of the callback and the fair s2n_connection_send_stuffer     *)
(* (s2n_connection_send_stuffer_fair_spec.ml) in place of the committed      *)
(* ones. The loop of the sends is a lemma (S2N_SFP_IF_LOOP) by induction on  *)
(* the number of bytes left, as there; its error exit now also gives the     *)
(* flags word of the connection, the fair clause (a fair callback is not     *)
(* blocked), the counter wire_bytes_out (the old one plus the m bytes sent,  *)
(* each successful send adds its count) and, on every path, that inp of the  *)
(* region of the callback is as it was. The window of the callback of the    *)
(* send, CB = (word_sub (word_sub stackpointer (word 64)) (word(64 + n)),    *)
(* 64 + n), is the bottom part of the stack region of the statement (128 + n *)
(* bytes), and the proof keeps it as a separate region: the window of the    *)
(* function and of the callees other than the send (the top 112 bytes of the *)
(* region: its frame of 64 bytes, s2n_stuffer_rewrite and                    *)
(* s2n_io_check_write_result) gets its facts from those of the region by the *)
(* lemmas of s2n_skmono_proof.ml, the facts about CB by the lemmas of        *)
(* s2n_cbw_lemmas.ml, and the frame of the committed proof with CB as one    *)
(* more component is subsumed by that of the statement.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_fair_wb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cbw_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SFP_IF_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_flush"; "plt_tls_get_addr";
                         "plt_errno_location"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the sign extension of the result of the send (k bytes or -1), the *)
(* bytes still to send after k are sent, the low byte of the 32-bit word of  *)
(* flags, sublists, and the addresses inside the connection are not NULL.    *)
(* ------------------------------------------------------------------------- *)

let S2N_SFP_IF_SX_K = prove
 (`!k. k < 2 EXP 31
       ==> word_sx(word_zx(word k:int64):int32):int64 = word k /\
           ival(word k:int64) = &k`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ k MOD 2 EXP 32 = k /\
                k < 2 EXP 63 /\ k DIV 2 EXP 31 = 0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC MOD_LT) THEN
    TRY(MATCH_MP_TAC DIV_LT) THEN
    UNDISCH_TAC `k < 2 EXP 31` THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_SX_ZX_GEN; DIMINDEX_32; DIMINDEX_64;
                ARITH_RULE `32 - 1 = 31`; BIT_WORD] THEN
    ASM_REWRITE_TAC[ODD; BITVAL_CLAUSES; ARITH_RULE `31 < 32`] THEN
    REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[WORD_OR_0];
    MP_TAC(ISPEC `word k:int64` IVAL_EQ_VAL) THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]]);;

let S2N_SFP_IF_SX_M1 = prove
 (`word_sx(word_zx(word 4294967295:int64):int32):int64 =
   word 18446744073709551615 /\
   ival(word 18446744073709551615:int64) < &0`,
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let S2N_SFP_IF_SXFROM_K = prove
 (`!k. k < 2 EXP 31
       ==> word_sxfrom 31 (word_subword (word k:int64) (0,32)):int64 = word k`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
  REWRITE_TAC[BIT_WORD_SXFROM; BIT_WORD_SUBWORD; BIT_WORD; DIMINDEX_64;
              ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i < 31` THENL
   [ASM_SIMP_TAC[ARITH_RULE `i < 31 ==> MIN 31 i = i`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 31 ==> i < 32`];
    ASM_SIMP_TAC[ARITH_RULE `~(i < 31) ==> MIN 31 i = 31`] THEN
    SUBGOAL_THEN `k DIV 2 EXP i = 0 /\ k DIV 2 EXP 31 = 0`
     (fun th -> REWRITE_TAC[th; ODD]) THEN
    CONJ_TAC THEN MATCH_MP_TAC DIV_LT THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 31` THEN
      ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]]]);;

let S2N_SFP_IF_BYTELIST_SPLIT = prove
 (`!(a:int64) q k s.
     k <= LENGTH q /\ read (memory :> bytelist(a,LENGTH q)) s = q
     ==> read (memory :> bytelist(word_add a (word k),LENGTH q - k)) s =
         SUB_LIST(k,LENGTH q - k) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`a:int64`,`pc:int64`;
               `SUB_LIST(0,k) (q:byte list)`,`l1:byte list`;
               `SUB_LIST(k,LENGTH q - k) (q:byte list)`,`l2:byte list`;
               `read memory (s:armstate)`,`s:int64->byte`]
         (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  REWRITE_TAC[SUB_LIST_TOPSPLIT; LENGTH_SUB_LIST; SUB_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `k <= n ==> MIN k n = k`; MIN; LE_REFL] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let S2N_SFP_IF_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) k j m.
     m <= j /\ k + j <= LENGTH l
     ==> SUB_LIST(0,m) (SUB_LIST(k,j) l) = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `j = m + (j - m)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT] THEN
  W(fun (asl,w) ->
    let a = lhand(rand(lhand w)) in
    MP_TAC(ISPECL [a; `SUB_LIST(k + m,j - m) (l:A list)`; `m:num`]
           SUB_LIST_APPEND_LEFT)) THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUB_LIST_REFL THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
  ARITH_TAC);;

let S2N_SFP_IF_NONZERO_OFFSET = prove
 (`!(a:int64) k n. ~(a = word 0) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(a:int64) + k) MOD 2 EXP 64 = val a + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(a:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The loop of the sends, from its header (at s2n_flush_loop1, where x19 is  *)
(* conn, x21 the address of errno and x22 that of out) to the rewrite of out *)
(* (at s2n_flush_join2) when the nb bytes q at the read cursor rc are sent,  *)
(* or to the error exit (at s2n_flush_join1) after a failed send; wb is the  *)
(* counter wire_bytes_out and st the state of the callback at the header.    *)
(* The window of the frame of the callees other than the send,               *)
(* s2n_io_check_write_result, is (word_sub sp (word 48),48), that of the     *)
(* send (s2n_connection_send_stuffer, with its window cw for the callback    *)
(* and 64 bytes for itself) is (word_sub sp (word(64 + cw)),64 + cw), and    *)
(* both have their own facts.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SFP_IF_LOOP_STMT =
 `!conn cfl sendf ctx odata osize owc pc sp tga errf eloc tlsb ea el ev
   io iol outp inp intr fair cw.
     48 <= cw /\
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(sendf = word 0)
      ==> s2n_send_contract_of1 fair sendf cw pc
           tga tlsb ea el ev eloc ctx io iol inp outp intr) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     val owc <= val(osize:int32) /\ val odata + val osize <= 2 EXP 64 /\
     PAIRWISE nonoverlapping
      [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
       io,iol; eloc,4] /\
     ALLPAIRS nonoverlapping
      [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
       io,iol; eloc,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (word_sub sp (word 48),48))
      [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
       io,iol; eloc,4; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (word_sub sp (word(64 + cw)),64 + cw))
      [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
       io,iol; eloc,4; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; sp,64]
     ==> !m n rc q wb st.
           n < m /\ val rc + n = val owc /\ ~(n = 0) /\ LENGTH q = n
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s = word(pc + s2n_flush_loop1) /\
                     read SP s = sp /\
                     read X19 s = conn /\ read X21 s = eloc /\
                     read X22 s = word_add conn (word s2n_connection__out) /\
                     read (memory :> bytes32 conn) s = cfl /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__send))) s = sendf /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__send_io_context))) s =
                     ctx /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__out))) s = odata /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__read_cursor))) s =
                     rc /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__write_cursor))) s =
                     owc /\
                     read (memory :> bytelist(word_add odata (word(val rc)),
                                              n)) s = q /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__wire_bytes_out))) s = wb /\
                     read (memory :> bytes(io,iol)) s = st /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_errno_location)))
                          s = errf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. (read PC s = word(pc + s2n_flush_join2) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__out__read_cursor))) s =
                      owc /\
                      read (memory :> bytes32 conn) s = cfl /\
                      outp(read (memory :> bytes(io,iol)) s) =
                      APPEND (outp st) q /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__wire_bytes_out))) s =
                      word_add wb (word(LENGTH q)) \/
                      read PC s = word(pc + s2n_flush_join1) /\
                      (?m. m < LENGTH q /\
                           outp(read (memory :> bytes(io,iol)) s) =
                           APPEND (outp st) (SUB_LIST(0,m) q) /\
                           read (memory :> bytes32(word_add conn
                                  (word s2n_connection__out__read_cursor)))
                                s = word(val rc + m) /\
                           read (memory :> bytes64(word_add conn
                                  (word s2n_connection__wire_bytes_out)))
                                s = word_add wb (word m)) /\
                      read (memory :> bytes32 conn) s =
                      (if read (memory :> bytes32 eloc) s = word 32
                       then word_or cfl (word 64) else cfl) /\
                      (fair
                       ==> ~(read (memory :> bytes32 eloc) s = word 11)) /\
                      read (memory :> bytes32
                             (word_add tlsb (word tls_s2n_errno))) s =
                      (if read (memory :> bytes32 eloc) s = word 11
                       then word S2N_ERR_IO_BLOCKED else word S2N_ERR_IO)) /\
                     inp(read (memory :> bytes(io,iol)) s) = inp st)
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X20; X30] ,,
                 MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);
                            memory :> bytes(word_sub sp (word(64 + cw)),
                                            64 + cw);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),4);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)])`;;

let S2N_SFP_IF_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

(* The calls of s2n_connection_send_stuffer and s2n_io_check_write_result    *)
(* in the loop, after the bl at the step k - 1                               *)

let S2N_SFP_IF_SS_TAC k =
  SUBGOAL_THEN (S2N_SFP_IF_AT `read W2 s = word_sub owc rc:int32` (k - 1))
   ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
     S2N_SFP_IF_GCC13_O2_EXEC,
     S2N_CONNECTION_SEND_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add conn (word 1752):int64`; `conn:int64`;
    `word_sub owc rc:int32`; `sendf:int64`; `ctx:int64`; `cfl:int32`;
    `odata:int64`; `rc:int32`; `owc:int32`; `q:byte list`; `st:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `outp:num->byte list`; `intr:num->num`;
    `inp:num->byte list`; `fair:bool`; `cw:num`] k;;

let S2N_SFP_IF_IOC_TAC k =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
     S2N_SFP_IF_GCC13_O2_EXEC,
     S2N_IO_CHECK_WRITE_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read (memory :> bytes32 eloc) s`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `errf:int64`; `eloc:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_SFP_IF_LOOP_PRE =
  let ex = S2N_SFP_IF_GCC13_O2_EXEC in
  (* A failed send: -1, its check, and the exit to the error report *)
  let errtail =
    ARM_STEPS_TAC ex (9--11) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_SFP_IF_SX_M1]) THEN
    ASSUME_TAC(CONJUNCT2 S2N_SFP_IF_SX_M1) THEN
    S2N_SFP_IF_IOC_TAC 12 THEN ARM_STEPS_TAC ex [13] THEN
    S2N_FINAL_TAC THEN DISJ2_TAC THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [EXISTS_TAC `0` THEN
           ASM_REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL; ADD_CLAUSES;
                           WORD_VAL; WORD_ADD_0] THEN
           UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
           ASM_REWRITE_TAC[]] in
  let start =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--7) THEN S2N_SFP_IF_SS_TAC 8 in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let c48,rest = CONJ_PAIR th in
    let aligned,rest = CONJ_PAIR rest in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    ASSUME_TAC c48 THEN
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN ASSUME_TAC sc THEN
    STRIP_ASSUME_TAC rest) THEN
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `rc:int32`; `q:byte list`; `wb:int64`;
                       `st:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word_sub owc rc:int32) = n /\ val(rc:int32) <= val(owc:int32) /\
    val(owc:int32) - val rc = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
    SUBGOAL_THEN `val(rc:int32) <= val(owc:int32)`
     (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `val(rc:int32) + n = val(owc:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `val(rc:int32) + n = val(owc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_sub owc rc:int32 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1752):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SFP_IF_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  (* The buffer of the bytes to send is inside that of out *)
  SUBGOAL_THEN `contained (word_add odata (word(val(rc:int32))):int64,n)
                          (odata,val(osize:int32))` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `val(rc:int32) MOD 2 EXP 64 = val rc` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(rc:int32) < 2 EXP 32` THEN
      ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `val(rc:int32) + n = val(owc:int32)` THEN
    UNDISCH_TAC `val(owc:int32) <= val(osize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_add odata (word(val(rc:int32))):int64,n))
     [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
      word_sub sp (word 48),48; word_sub sp (word(64 + cw)),64 + cw;
      tlsb,libs2n_tls_size; eloc,4; io,iol; conn,s2n_connection_size]`
  MP_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(odata:int64,val(osize:int32))` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  ASSUME_TAC(SPEC `n:num` LE_REFL) THEN ASSUME_TAC(SPEC `n:num` LT_REFL) THEN
  (* A NULL callback or a broken connection: the first send fails *)
  ASM_CASES_TAC `sendf:int64 = word 0` THENL
   [start THEN errtail; ALL_TAC] THEN
  ASM_CASES_TAC `bit 6 (cfl:int32)` THENL
   [start THEN errtail; ALL_TAC] THEN
  start THENL
   [ALL_TAC;
    (* the callback failed *)
    errtail] THEN
  (* k bytes sent: the check, wire_bytes_out and the test of the cursors *)
  ARM_STEPS_TAC ex (9--11) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_SFP_IF_SXFROM_K
    (ASSUME `k < 2 EXP 31`)]) THEN
  SUBGOAL_THEN `~(ival(word k:int64) < &0)` ASSUME_TAC THENL
   [MP_TAC(SPEC `k:num` S2N_SFP_IF_SX_K) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  S2N_SFP_IF_IOC_TAC 12 THEN
  ARM_STEPS_TAC ex (13--19) THEN
  SUBGOAL_THEN `(owc:int32 = word(val(rc:int32) + k)) <=> k = n`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
    MP_TAC(ISPEC `owc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `val(rc:int32) + k < 2 EXP 32` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`k <= n`;
        `val(rc:int32) + n = val(owc:int32)`; `val(owc:int32) < 2 EXP 32`]
      THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    UNDISCH_TAC `val(rc:int32) + n = val(owc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex [20] THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
  ASM_CASES_TAC `k:num = n` THENL
   [(* all sent *)
    S2N_FINAL_TAC THEN DISJ1_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> concl th = `k:num = n`)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SUB_LIST_REFL; LE_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `(owc:int32 = word(val(rc:int32) + n)) <=> n = n`)) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  (* more to send: the loop again, by the induction hypothesis *)
  S2N_PC_TAC[] THEN
  SUBGOAL_THEN `k < n /\ val(word(val(rc:int32) + k):int32) = val rc + k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`k <= n`; `~(k:num = n)`] THEN ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `owc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      MAP_EVERY UNDISCH_TAC [`k <= n`; `val(rc:int32) + n = val(owc:int32)`]
      THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`word_add odata (word(val(rc:int32))):int64`; `q:byte list`;
                 `k:num`; `s20:armstate`] S2N_SFP_IF_BYTELIST_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_RULE `word_add (word_add a (word b)) (word c):int64 =
                         word_add a (word(b + c))`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`n - k:num`; `word(val(rc:int32) + k):int32`;
     `SUB_LIST(k,n - k) (q:byte list)`; `word_add wb (word k):int64`;
     `read (memory :> bytes(io,iol)) s20`] o
   check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                                     fst(dest_const t) = "ensures"))
                (concl th))) THEN
  ASM_REWRITE_TAC[LENGTH_SUB_LIST; MIN] THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`n < SUC m`; `~(k = 0)`; `k < n`;
      `val(rc:int32) + n = val(owc:int32)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s21";;

let S2N_SFP_IF_LOOP_BRANCH1 =
  DISJ1_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`q:byte list`; `k:num`] SUB_LIST_TOPSPLIT) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `k < n` THEN ARITH_TAC];;

let S2N_SFP_IF_LOOP_BRANCH2 =
  DISJ2_TAC THEN EXISTS_TAC `k + m':num` THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m' < n - k`; `k < n`] THEN ARITH_TAC;
    REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES; GSYM APPEND_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC S2N_SFP_IF_SUB_LIST_SUB_LIST THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`m' < n - k`; `k < n`] THEN ARITH_TAC;
    REWRITE_TAC[ADD_ASSOC];
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]];;

let S2N_SFP_IF_LOOP = prove
 (S2N_SFP_IF_LOOP_STMT,
  S2N_SFP_IF_LOOP_PRE THEN S2N_FINAL_TAC THENL
   [S2N_SFP_IF_LOOP_BRANCH1; S2N_SFP_IF_LOOP_BRANCH2]);;

(* ------------------------------------------------------------------------- *)
(* More lemmas: sublists of the empty list and of an append, and the bytes   *)
(* of an empty bytelist.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SFP_IF_SUB_LIST_NIL = prove
 (`!m n. SUB_LIST(m,n) ([]:A list) = []`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUB_LIST_TRIVIAL THEN
  REWRITE_TAC[LENGTH; LE_0]);;

let S2N_SFP_IF_BYTELIST0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let S2N_SFP_IF_ZX8 = prove
 (`(!x:byte. word_zx x:int32 = word 0 <=> x = word 0) /\
   (!x:byte. word_zx(word_zx x:int32):int64 = word 0 <=> x = word 0)`,
  CONJ_TAC THEN CONV_TAC WORD_BLAST);;



(* ------------------------------------------------------------------------- *)
(* The region of the statement and its pieces. Its 128 + n bytes are the     *)
(* frame of the function (64 bytes), the window of the send (64 + n bytes:   *)
(* the frame of s2n_connection_send_stuffer and the window n of its          *)
(* callback) below it, and the window of s2n_stuffer_rewrite and             *)
(* s2n_io_check_write_result is at the top of the window of the send. The    *)
(* proof keeps the window CB of the send as a region of its own, and the top *)
(* 112 bytes of the region (the frame of the function and the 48 bytes below *)
(* it) as a numeric region, whose facts come from those of the region by the *)
(* lemmas of s2n_skmono_proof.ml. S2N_SFP_IF_TOP_TAC adds, for each          *)
(* assumption that says that the region is apart from some region, that the  *)
(* top 112 bytes are apart from it; S2N_SFP_IF_CB_TAC adds the same for CB   *)
(* and for the 48 bytes below the frame of the function (the window of the   *)
(* callees other than the send), and that CB is apart from the frame of the  *)
(* function. S2N_SFP_IF_FRAME_TAC replaces the region of the frame of the    *)
(* goal by the top 112 bytes and CB (the first is subsumed by the second,    *)
(* S2N_SFP_IF_SUBS_TAC), and adds the facts of the top 112 bytes.            *)
(* ------------------------------------------------------------------------- *)

let S2N_SFP_IF_NONOV_CB = prove
 (`!(sp:int64) n (c:int64) l.
     nonoverlapping (word_sub sp (word(128 + n)),128 + n) (c,l)
     ==> nonoverlapping (word_sub (word_sub sp (word 64)) (word(64 + n)),
                         64 + n) (c,l)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`sp:int64`; `64`; `64 + n`; `c:int64`; `l:num`]
               S2N_CBW_NONOV_CALLEE) THEN
  REWRITE_TAC[ARITH_RULE `64 + (64 + n) = 128 + n`]);;

let S2N_SFP_IF_NONOV_FRAME = prove
 (`!(sp:int64) n (c:int64) l.
     nonoverlapping (word_sub sp (word(128 + n)),128 + n) (c,l) /\ ~(l = 0)
     ==> nonoverlapping (word_sub (word_sub sp (word 64)) (word(64 + n)),
                         64 + n) (word_sub sp (word 64),64)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`sp:int64`; `64`; `64 + n`; `c:int64`; `l:num`]
               S2N_CBW_NONOV_FRAME) THEN
  REWRITE_TAC[ARITH_RULE `64 + (64 + n) = 128 + n`]);;

let S2N_SFP_IF_CONTAINED_CB = prove
 (`!(sp:int64) n.
     contained (word_sub (word_sub sp (word 64)) (word(64 + n)),64 + n)
               (word_sub sp (word(128 + n)),128 + n)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`sp:int64`; `64`; `64 + n`] S2N_CBW_CONTAINED_CALLEE) THEN
  REWRITE_TAC[ARITH_RULE `64 + (64 + n) = 128 + n`]);;

(* the 48 bytes below the frame of the function, in its top 112 bytes *)

let S2N_SFP_IF_NONOV_TL = prove
 (`!(sp:int64) (c:int64) l.
     nonoverlapping (word_sub sp (word 112),112) (c,l)
     ==> nonoverlapping (word_sub sp (word 112),48) (c,l)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`word_sub (sp:int64) (word 112)`; `48`; `64`; `c:int64`;
                `l:num`] S2N_CBW_NONOV_PREFIX) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]);;

let S2N_SFP_IF_BIG =
  `word_sub (stackpointer:int64) (word(128 + n)),128 + n`;;

let S2N_SFP_IF_LE = ARITH_RULE `112 <= 128 + n`;;

let S2N_SFP_IF_ADD_FACT th (asl,w as gl) =
  if exists (fun (_,a) -> aconv (concl a) (concl th)) asl then ALL_TAC gl
  else ASSUME_TAC th gl;;

let s2n_sfp_if_nonov th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),a),b) -> Some(a,b)
  | _ -> None;;

let s2n_sfp_if_top th =
  match s2n_sfp_if_nonov th with
    Some(a,b) ->
      if a = S2N_SFP_IF_BIG then
        [MATCH_MP S2N_SKM_NONOV (CONJ S2N_SFP_IF_LE th)]
      else []
  | None -> [];;

let s2n_sfp_if_cb th =
  match s2n_sfp_if_nonov th with
    Some(a,Comb(Comb(Const(",",_),_),l)) when a = S2N_SFP_IF_BIG ->
      let top = MATCH_MP S2N_SKM_NONOV (CONJ S2N_SFP_IF_LE th) in
      [MATCH_MP S2N_SFP_IF_NONOV_CB th; MATCH_MP S2N_SFP_IF_NONOV_TL top] @
      (if is_numeral l && dest_numeral l <>/ num 0 then
         [MATCH_MP S2N_SFP_IF_NONOV_FRAME
                   (CONJ th (EQF_ELIM(NUM_EQ_CONV(mk_eq(l,`0`)))))]
       else [])
  | _ -> [];;

let S2N_SFP_IF_TOP_TAC =
  W(fun (asl,w) ->
    MAP_EVERY S2N_SFP_IF_ADD_FACT (flat(map (s2n_sfp_if_top o snd) asl)));;

let S2N_SFP_IF_CB_TAC =
  W(fun (asl,w) ->
    MAP_EVERY S2N_SFP_IF_ADD_FACT (flat(map (s2n_sfp_if_cb o snd) asl)));;

(* replace the element e of the list literals of a term by the list es *)

let rec s2n_sfp_if_rep_elem (e:term) (es:term list) (t:term) : term =
  match t with
    Comb(l,r) ->
      if is_list t then
        let xs = dest_list t in
        if mem e xs then
          mk_list(flat(map (fun x -> if x = e then es else [x]) xs),
                  type_of(hd xs))
        else mk_comb(s2n_sfp_if_rep_elem e es l,s2n_sfp_if_rep_elem e es r)
      else mk_comb(s2n_sfp_if_rep_elem e es l,s2n_sfp_if_rep_elem e es r)
  | Abs(v,b) -> mk_abs(v,s2n_sfp_if_rep_elem e es b)
  | _ -> t;;

let S2N_SFP_IF_SUBS_TAC =
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word 112),112)
              (word_sub stackpointer (word(128 + n)),128 + n)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_SKM_CONTAINED THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (word_sub (stackpointer:int64) (word 64))
                        (word(64 + n)),64 + n)
              (word_sub stackpointer (word(128 + n)),128 + n)` ASSUME_TAC
  THENL
   [MATCH_ACCEPT_TAC S2N_SFP_IF_CONTAINED_CB; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
          [FIRST [MATCH_ACCEPT_TAC SUBSUMED_REFL;
                  S2N_SKM_SUBSUMED_MAYCHANGE_TAC];
           ALL_TAC]) THEN
  (MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE S2N_SKM_SUBSUMED_MAYCHANGE_TAC);;

let S2N_SFP_IF_FRAME_TAC =
  let e_big = `memory :> bytes(word_sub (stackpointer:int64)
                                        (word(128 + n)),128 + n)`
  and e_top = `memory :> bytes(word_sub (stackpointer:int64) (word 112),112)`
  and e_cb = `memory :> bytes(word_sub (word_sub (stackpointer:int64)
                                          (word 64)) (word(64 + n)),64 + n)` in
  W(fun (asl,w) ->
    let c,args = strip_comb w in
    let f = el 3 args in
    let f' = s2n_sfp_if_rep_elem e_big [e_top; e_cb] f in
    if f' = f then failwith "S2N_SFP_IF_FRAME_TAC: the frame has no region"
    else
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC f' THEN
    CONJ_TAC THENL [S2N_SFP_IF_SUBS_TAC; ALL_TAC]) THEN
  S2N_SFP_IF_TOP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The tactics of the proof of the statement of s2n_iow_flush_spec.ml, from  *)
(* those of the proof of s2n_flush for no pending alert.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SFP_IF_DEFS =
  [S2N_SFP_IF_SUB_LIST_NIL; LENGTH; APPEND; APPEND_NIL; ADD_CLAUSES];;

let S2N_SFP_IF_INTRO_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let c48,rest = CONJ_PAIR th in
    let aligned,rest = CONJ_PAIR rest in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let ua,rest = CONJ_PAIR rest in
    let ub,rest = CONJ_PAIR rest in
    STRIP_ASSUME_TAC ua THEN STRIP_ASSUME_TAC ub THEN
    ASSUME_TAC c48 THEN
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN
    LABEL_TAC "errno"
     (REWRITE_RULE[s2n_connection_recv_stuffer_errno_location_contract]
       errc) THEN
    ASSUME_TAC sc THEN MP_TAC rest);;

let S2N_SFP_IF_PRESERVE_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* Simulate with the calls of subs, resolving at most n branches             *)

let S2N_SFP_IF_GO_TAC subs =
  let ex = S2N_SFP_IF_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let rwsim = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_STUFFER_REWRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_rewrite",
    (fun k -> rwsim [`word_add conn (word 1752):int64`; `pc:num`;
                     `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                     `ea:int64`; `el:num`; `ev:num`] k)] @ subs) in
  let pcres = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64;
                         S2N_SFP_IF_ZX8; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
                         DIMINDEX_64; ARITH] in
  let rec go n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else pcres THEN go (n - 1)) in
  go;;

let S2N_SFP_IF_PCRES_TAC =
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64];;

(* Up to the test of the cursors of out; then p = [] if they are equal       *)

let S2N_SFP_IF_START_TAC =
  let ex = S2N_SFP_IF_GCC13_O2_EXEC in
  S2N_SFP_IF_PRESERVE_TAC THEN
  ARM_STEPS_TAC ex (1--3) THEN
  S2N_SFP_IF_PCRES_TAC THEN ARM_STEPS_TAC ex (4--6) THEN
  S2N_SFP_IF_PCRES_TAC THEN ARM_STEPS_TAC ex (7--16);;

let S2N_SFP_IF_EMPTY_TAC =
  SUBGOAL_THEN `p:byte list = []` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `p:byte list`)) THEN
    ASM_REWRITE_TAC[SUB_REFL; S2N_SFP_IF_BYTELIST0] THEN MESON_TAC[];
    ALL_TAC] THEN
  S2N_SFP_IF_PCRES_TAC;;

(* __errno_location and the loop, by S2N_SFP_IF_LOOP: two goals, at the     *)
(* rewrite of out (all sent) and at the error exit                           *)

let S2N_SFP_IF_LOOP_TAC =
  let ex = S2N_SFP_IF_GCC13_O2_EXEC in
  S2N_SFP_IF_PCRES_TAC THEN ARM_STEPS_TAC ex [17] THEN S2N_PLT_TAC ex 17 THEN
  S2N_CALL_TAC "errno" ex [`read X30 s`] 22 THEN
  ARM_STEPS_TAC ex (23--25) THEN
  SUBGOAL_THEN `LENGTH(p:byte list) = val(owc:int32) - val(orc:int32) /\
                ~(val owc - val orc = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `p:byte list` &&
        can (find_term ((=) `s25:armstate`)) (concl th))) THEN
      REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN MESON_TAC[];
      UNDISCH_TAC `~(owc:int32 = orc)` THEN REWRITE_TAC[GSYM VAL_EQ] THEN
      UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN ARITH_TAC];
    ALL_TAC] THEN
  S2N_SFP_IF_CB_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `cfl:int32`; `sendf:int64`; `ctx:int64`;
    `odata:int64`; `osize:int32`; `owc:int32`; `pc:num`;
    `word_sub stackpointer (word 64):int64`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `outp:num->byte list`; `inp:num->byte list`;
    `intr:num->num`; `fair:bool`; `n:num`]
    S2N_SFP_IF_LOOP) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_sub x (word 64)) (word 48):int64 =
                         word_sub x (word 112)`] THEN
  ASM_REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`SUC(val(owc:int32) - val(orc:int32))`;
    `val(owc:int32) - val(orc:int32)`;
    `orc:int32`; `p:byte list`; `wbo:int64`; `st:num`]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `n < SUC n`] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s26";;

(* The ends of the paths: a success, and an error after m bytes of p         *)

let S2N_SFP_IF_FINAL_TAC =
  S2N_FINAL_TAC THEN REWRITE_TAC S2N_SFP_IF_DEFS THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_SFP_IF_ERRFINAL_TAC =
  S2N_SFP_IF_FINAL_TAC THEN EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[];;

(* The paths (w = 0), after the intro and the NULL cases                     *)

let S2N_SFP_IF_W0_TAC =
  S2N_SFP_IF_START_TAC THEN
  ASM_CASES_TAC `owc:int32 = orc` THENL
   [S2N_SFP_IF_EMPTY_TAC THEN S2N_SFP_IF_GO_TAC [] 4 THEN S2N_SFP_IF_FINAL_TAC;
    S2N_SFP_IF_LOOP_TAC THENL
     [S2N_SFP_IF_GO_TAC [] 4 THEN S2N_SFP_IF_FINAL_TAC;
      S2N_SFP_IF_GO_TAC [] 2 THEN S2N_SFP_IF_ERRFINAL_TAC]];;

(* The NULL cases of conn and blocked                                        *)

let S2N_SFP_IF_NULL_TAC =
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SFP_IF_FRAME_TAC THEN
    S2N_SFP_IF_PRESERVE_TAC THEN S2N_SFP_IF_GO_TAC [] 2 THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  ASM_CASES_TAC `blocked:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SFP_IF_FRAME_TAC THEN
    S2N_SFP_IF_PRESERVE_TAC THEN S2N_SFP_IF_GO_TAC [] 3 THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN S2N_SFP_IF_FRAME_TAC THEN
  SUBGOAL_THEN `~(word_add conn (word 1752):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SFP_IF_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC];;


(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SFP_IF_INTRO_TAC THEN S2N_SFP_IF_NULL_TAC THEN S2N_SFP_IF_W0_TAC);;

(* The statement of s2n_iow_flush_fair_spec.ml follows: the same antecedent  *)
(* and the postcondition without the counter after a failure                 *)

let S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IOW_FLUSH_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC (el 2 (snd(strip_comb(concl th)))) THEN
    CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN MESON_TAC[]; ACCEPT_TAC th]));;
