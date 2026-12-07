(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_flush_spec.ml. The loop of the sends is a     *)
(* lemma (S2N_FLUSH_LOOP), by induction on the number of bytes left: each    *)
(* call of s2n_connection_send_stuffer either sends at least one byte (and   *)
(* the loop goes on, or ends at the rewrite of out when all are sent) or     *)
(* fails, and s2n_io_check_write_result then sets the error code from errno. *)
(* The recursive call of s2n_flush after the warning alert is simulated by   *)
(* the theorem of the function for no pending alert (S2N_FLUSH0, with a      *)
(* smaller stack), proved first with the same tactic.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_flush_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_FLUSH_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_flush"; "plt_tls_get_addr";
                         "plt_errno_location"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the sign extension of the result of the send (k bytes or -1), the *)
(* bytes still to send after k are sent, the low byte of the 32-bit word of  *)
(* flags, sublists, and the addresses inside the connection are not NULL.    *)
(* ------------------------------------------------------------------------- *)

let S2N_FLUSH_SX_K = prove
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

let S2N_FLUSH_SX_M1 = prove
 (`word_sx(word_zx(word 4294967295:int64):int32):int64 =
   word 18446744073709551615 /\
   ival(word 18446744073709551615:int64) < &0`,
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let S2N_FLUSH_SXFROM_K = prove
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

let S2N_FLUSH_BYTELIST_SPLIT = prove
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

let S2N_FLUSH_BYTES8_32 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_FLUSH_SUB_LIST_SUB_LIST = prove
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

let S2N_FLUSH_NONZERO_OFFSET = prove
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
(* (at s2n_flush_join2) when the n bytes q at the read cursor rc are sent,   *)
(* or to the error exit (at s2n_flush_join1) after a failed send; wb is the  *)
(* counter wire_bytes_out and st the state of the callback at the header.    *)
(* ------------------------------------------------------------------------- *)

let S2N_FLUSH_LOOP_STMT =
 `!conn cfl sendf ctx odata osize owc pc sp tga errf eloc tlsb ea el ev
   io iol outp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     val owc <= val(osize:int32) /\ val odata + val osize <= 2 EXP 64 /\
     PAIRWISE nonoverlapping
      [word_sub sp (word 320),320; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; odata,val osize; io,iol; eloc,4] /\
     ALLPAIRS nonoverlapping
      [word_sub sp (word 320),320; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; odata,val osize; io,iol; eloc,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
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
                (\s. read PC s = word(pc + s2n_flush_join2) /\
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
                          APPEND (outp st) (SUB_LIST(0,m) q)) /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     (if read (memory :> bytes32 eloc) s = word 11
                      then word S2N_ERR_IO_BLOCKED else word S2N_ERR_IO))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X20; X30] ,,
                 MAYCHANGE [memory :> bytes(word_sub sp (word 320),320);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),4);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)])`;;

let S2N_FLUSH_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

(* The calls of s2n_connection_send_stuffer and s2n_io_check_write_result    *)
(* in the loop, after the bl at the step k - 1                               *)

let S2N_FLUSH_SS_TAC k =
  SUBGOAL_THEN (S2N_FLUSH_AT `read W2 s = word_sub owc rc:int32` (k - 1))
   ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
     S2N_FLUSH_GCC13_O2_EXEC,
     S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add conn (word 1752):int64`; `conn:int64`;
    `word_sub owc rc:int32`; `sendf:int64`; `ctx:int64`; `cfl:int32`;
    `odata:int64`; `rc:int32`; `owc:int32`; `q:byte list`; `st:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `outp:num->byte list`; `intr:num->num`] k;;

let S2N_FLUSH_IOC_TAC k =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
     S2N_FLUSH_GCC13_O2_EXEC,
     S2N_IO_CHECK_WRITE_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`read X0 s`; `read (memory :> bytes32 eloc) s`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `errf:int64`; `eloc:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_FLUSH_LOOP = prove
 (S2N_FLUSH_LOOP_STMT,
  let ex = S2N_FLUSH_GCC13_O2_EXEC in
  (* A failed send: -1, its check, and the exit to the error report *)
  let errtail =
    ARM_STEPS_TAC ex (9--11) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_FLUSH_SX_M1]) THEN
    ASSUME_TAC(CONJUNCT2 S2N_FLUSH_SX_M1) THEN
    S2N_FLUSH_IOC_TAC 12 THEN ARM_STEPS_TAC ex [13] THEN
    S2N_FINAL_TAC THEN DISJ2_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL] THEN
    UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC in
  let start =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--7) THEN S2N_FLUSH_SS_TAC 8 in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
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
  SUBGOAL_THEN `~(word_add conn (word 1752):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_FLUSH_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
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
      word_sub sp (word 320),320; tlsb,libs2n_tls_size; eloc,4; io,iol;
      conn,s2n_connection_size]`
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
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_FLUSH_SXFROM_K
    (ASSUME `k < 2 EXP 31`)]) THEN
  SUBGOAL_THEN `~(ival(word k:int64) < &0)` ASSUME_TAC THENL
   [MP_TAC(SPEC `k:num` S2N_FLUSH_SX_K) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  S2N_FLUSH_IOC_TAC 12 THEN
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
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        rand(concl th) = `~(k = 0)`)) THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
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
                 `k:num`; `s20:armstate`] S2N_FLUSH_BYTELIST_SPLIT) THEN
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
  ARM_BIGSTEP_TAC ex "s21" THEN S2N_FINAL_TAC THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM APPEND_ASSOC] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`q:byte list`; `k:num`] SUB_LIST_TOPSPLIT) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `k < n` THEN ARITH_TAC];
    DISJ2_TAC THEN EXISTS_TAC `k + m':num` THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m' < n - k`; `k < n`] THEN ARITH_TAC;
      REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES; GSYM APPEND_ASSOC] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC S2N_FLUSH_SUB_LIST_SUB_LIST THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`m' < n - k`; `k < n`] THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* More lemmas: sublists of the empty list and of an append, and the bytes   *)
(* of an empty bytelist.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_FLUSH_SUB_LIST_NIL = prove
 (`!m n. SUB_LIST(m,n) ([]:A list) = []`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUB_LIST_TRIVIAL THEN
  REWRITE_TAC[LENGTH; LE_0]);;

let S2N_FLUSH_SUB_LIST_APPEND_RIGHT = prove
 (`!(l:A list) r m.
     SUB_LIST(0,LENGTH l + m) (APPEND l r) = APPEND l (SUB_LIST(0,m) r)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_FLUSH_BYTELIST0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let S2N_FLUSH_ZX8 = prove
 (`(!x:byte. word_zx x:int32 = word 0 <=> x = word 0) /\
   (!x:byte. word_zx(word_zx x:int32):int64 = word 0 <=> x = word 0)`,
  CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the proofs. The statement for no pending alert             *)
(* (S2N_FLUSH0_STMT: w = 0, with 384 bytes of stack) is proved first, with   *)
(* the paths of w = 0, and gives the call of s2n_flush on the path of the    *)
(* alert (through two instances: S2N_FLUSH0_EMPTY for an empty out and       *)
(* S2N_FLUSH0_RC0 for out holding the record of the alert).                  *)
(* ------------------------------------------------------------------------- *)

let S2N_FLUSH0_STMT =
  let vs,bod = strip_forall S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs' = filter (fun v -> v <> `w:byte`) vs in
  list_mk_forall(vs',
    subst [`384`,`4272`] (vsubst [`word 0:byte`,`w:byte`] bod));;

let S2N_FLUSH_DEFS =
  [s2n_flush_alerts_gcc13_O2; s2n_records_gcc13_O2;
   s2n_record_state_gcc13_O2; S2N_FLUSH_SUB_LIST_NIL; LENGTH; APPEND;
   APPEND_NIL; ADD_CLAUSES];;

let S2N_FLUSH_INTRO_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let sc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let ua,rest = CONJ_PAIR rest in
    let ub,rest = CONJ_PAIR rest in
    let facts,sl8,_ = s2n_rwh_assume_all wvc in
    STRIP_ASSUME_TAC ua THEN STRIP_ASSUME_TAC ub THEN
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC errc THEN
    LABEL_TAC "errno"
     (REWRITE_RULE[s2n_connection_recv_stuffer_errno_location_contract]
       errc) THEN
    ASSUME_TAC mmc THEN ASSUME_TAC sc THEN
    ASSUME_TAC wvc THEN facts THEN
    MP_TAC rest THEN sl8);;

let S2N_FLUSH_PRESERVE_TAC =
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

let S2N_FLUSH_GO_TAC subs =
  let ex = S2N_FLUSH_GCC13_O2_EXEC in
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
                         S2N_FLUSH_ZX8; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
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

let S2N_FLUSH_PCRES_TAC =
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64];;

(* Up to the test of the cursors of out; then p = [] if they are equal       *)

let S2N_FLUSH_START_TAC =
  let ex = S2N_FLUSH_GCC13_O2_EXEC in
  S2N_FLUSH_PRESERVE_TAC THEN s2n_rwh_view_ghost_tac THEN
  ARM_STEPS_TAC ex (1--3) THEN
  S2N_FLUSH_PCRES_TAC THEN ARM_STEPS_TAC ex (4--6) THEN
  S2N_FLUSH_PCRES_TAC THEN ARM_STEPS_TAC ex (7--16);;

let S2N_FLUSH_EMPTY_TAC =
  SUBGOAL_THEN `p:byte list = []` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `p:byte list`)) THEN
    ASM_REWRITE_TAC[SUB_REFL; S2N_FLUSH_BYTELIST0] THEN MESON_TAC[];
    ALL_TAC] THEN
  S2N_FLUSH_PCRES_TAC;;

(* __errno_location and the loop, by S2N_FLUSH_LOOP: two goals, at the       *)
(* rewrite of out (all sent) and at the error exit                           *)

let S2N_FLUSH_LOOP_TAC =
  let ex = S2N_FLUSH_GCC13_O2_EXEC in
  S2N_FLUSH_PCRES_TAC THEN ARM_STEPS_TAC ex [17] THEN S2N_PLT_TAC ex 17 THEN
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
  MP_TAC(SPECL [`conn:int64`; `cfl:int32`; `sendf:int64`; `ctx:int64`;
    `odata:int64`; `osize:int32`; `owc:int32`; `pc:num`;
    `word_sub stackpointer (word 64):int64`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `outp:num->byte list`; `intr:num->num`]
    S2N_FLUSH_LOOP) THEN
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

let S2N_FLUSH_FINAL_TAC =
  S2N_FINAL_TAC THEN REWRITE_TAC S2N_FLUSH_DEFS THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  TRY(EXISTS_TAC `mst:num` THEN ASM_REWRITE_TAC[AEAD_FRAME_REFL] THEN
      NO_TAC) THEN
  TRY(EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN NO_TAC);;

let S2N_FLUSH_ERRFINAL_TAC =
  S2N_FLUSH_FINAL_TAC THEN EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[LT_IMP_LE];;

(* The paths for w = 0 (substituted), after the intro and the NULL cases     *)

let S2N_FLUSH_W0_TAC =
  S2N_FLUSH_START_TAC THEN
  ASM_CASES_TAC `owc:int32 = orc` THENL
   [S2N_FLUSH_EMPTY_TAC THEN S2N_FLUSH_GO_TAC [] 4 THEN S2N_FLUSH_FINAL_TAC;
    S2N_FLUSH_LOOP_TAC THENL
     [S2N_FLUSH_GO_TAC [] 4 THEN S2N_FLUSH_FINAL_TAC;
      S2N_FLUSH_GO_TAC [] 2 THEN S2N_FLUSH_ERRFINAL_TAC]];;

(* The fields of the crypto parameters (the sequence number at sa, the IV    *)
(* and the AEAD context pointer of the key) apart from the regions that the  *)
(* callees and the stores of the function change                             *)

let S2N_FLUSH_FIELDS_TAC sk =
  let stk = mk_pair(subst [mk_small_numeral sk,`4272`]
                      `word_sub (stackpointer:int64) (word 4272):int64`,
                    mk_small_numeral sk) in
  MAP_EVERY (fun x -> MAP_EVERY (s2n_rwh_field_fact_gen `cpar:int64` x)
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(tlsb:int64),libs2n_tls_size`; `(ea:int64),(el:num)`;
    `(ka:int64),(kl:num)`; `(conn:int64),s2n_connection_size`;
    `(odata:int64),val(osize:int32)`; `(io:int64),(iol:num)`;
    `(eloc:int64),4`; `(blocked:int64),4`; `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    stk])
   [`(sa:int64),8`; `(ivp:int64),12`;
    `(word_add (keyp:int64) (word 8):int64),8`];;

(* The fields of the crypto parameters apart from the configuration (when   *)
(* it is not NULL)                                                           *)

let S2N_FLUSH_CFG_FIELDS_TAC =
  MAP_EVERY (fun x ->
    s2n_rwh_field_fact_gen `cpar:int64` x `(cfg:int64),s2n_config_size`)
   [`(sa:int64),8`; `(ivp:int64),12`;
    `(word_add (keyp:int64) (word 8):int64),8`];;

(* The NULL cases of conn and blocked                                        *)

let S2N_FLUSH_NULL_TAC sk =
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_FLUSH_PRESERVE_TAC THEN S2N_FLUSH_GO_TAC [] 2 THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  ASM_CASES_TAC `blocked:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_FLUSH_PRESERVE_TAC THEN S2N_FLUSH_GO_TAC [] 3 THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(word_add conn (word 1752):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_FLUSH_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  S2N_FLUSH_FIELDS_TAC sk;;

let S2N_FLUSH0 = prove
 (S2N_FLUSH0_STMT,
  S2N_FLUSH_INTRO_TAC THEN S2N_FLUSH_NULL_TAC 384 THEN
  S2N_FLUSH_W0_TAC);;

(* ------------------------------------------------------------------------- *)
(* The paths of a pending alert. The instances of S2N_FLUSH0 for the call    *)
(* after the alert: out empty (QUIC: nothing was written), or holding the    *)
(* record of the alert from its start (rc = 0).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_FLUSH0_VARS = fst(strip_forall S2N_FLUSH0_STMT);;

let S2N_FLUSH0_EMPTY =
  let th = INST [`word 0:int32`,`orc:int32`; `word 0:int32`,`owc:int32`;
                 `[]:byte list`,`p:byte list`] (SPEC_ALL S2N_FLUSH0) in
  let th' = REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; SUB_0; LE_0; LE_REFL;
                         S2N_FLUSH_BYTELIST0; LENGTH; APPEND;
                         ADD_CLAUSES] th in
  GENL (filter (fun v -> not(mem v [`orc:int32`; `owc:int32`; `p:byte list`]))
               S2N_FLUSH0_VARS) th';;

let S2N_FLUSH0_RC0 =
  let th = INST [`word 0:int32`,`orc:int32`] (SPEC_ALL S2N_FLUSH0) in
  let th' = REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; SUB_0; LE_0] th in
  GENL (filter (fun v -> v <> `orc:int32`) S2N_FLUSH0_VARS) th';;

let S2N_FLUSH_SUB_LIST_APPEND_LEN = prove
 (`!(l:A list) r. SUB_LIST(0,LENGTH l) (APPEND l r) = l`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `r:A list`; `0`]
         S2N_FLUSH_SUB_LIST_APPEND_RIGHT) THEN
  REWRITE_TAC[ADD_CLAUSES; SUB_LIST_CLAUSES; APPEND_NIL]);;

(* The record of the alert, as written by s2n_alerts_write_warning           *)

let S2N_FLUSH_ALERT_REC =
  `(rcd:num->byte->byte list->byte list) sv (word 21) [word 1; w:byte]`;;

(* The stack bounds of the callees after the alert                           *)

let S2N_FLUSH_SP64_TAC =
  SUBGOAL_THEN `384 <= val(word_sub stackpointer (word 64):int64) /\
                4208 <= val(word_sub stackpointer (word 64):int64)`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `4272 <= x ==> 64 <= x`] THEN
    UNDISCH_TAC `4272 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC];;

(* The call of s2n_alerts_write_warning (at the step k), with the low byte   *)
(* of the flags; after it, the record (if any) at the start of the buffer of *)
(* out, disjoint from the connection                                         *)

let S2N_FLUSH_AW_TAC k =
  SUBGOAL_THEN `val(word 0:int32) <= val(word 0:int32) /\
                val(word 0:int32) <= val(osize:int32) /\
                val(word 0:int32) + 24 <= val(osize:int32) /\
                val(odata:int64) + val(word 0:int32) + 5 < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0; LE_0; LE_REFL; ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the byte of the configuration is outside the frame of the call *)
  TRY(SUBGOAL_THEN
   `nonoverlapping (cfg:int64,s2n_config_size)
     (word_add odata (word(val(word 0:int32))),
      val(osize:int32) - val(word 0:int32))` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0; WORD_ADD_0; SUB_0] THEN ASM_REWRITE_TAC[] THEN
    NO_TAC;
    ALL_TAC]) THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_FLUSH_GCC13_O2_EXEC,
    S2N_ALERTS_WRITE_WARNING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `cfl:int32`; `cfg:int64`; `fflags:byte`;
    `w:byte`; `odata:int64`; `osize:int32`; `word 0:int32`;
    `word 0:int32`; `sv:num`; `cv1:num`; `mx:num`;
    `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `8`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
    `c:int64`; `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`;
    `tag:byte`; `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`;
    `encf:int64`; `a:num`; `k:byte list`; `mst:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES; WORD_ADD_0]) THEN
  TRY s2n_rwh_view_back_tac THEN
  TRY(SUBGOAL_THEN
   (list_mk_icomb "nonoverlapping"
     [mk_pair(`odata:int64`,mk_comb(`LENGTH:byte list->num`,
                                     S2N_FLUSH_ALERT_REC));
      `(conn:int64,4280)`]) ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(odata:int64,val(osize:int32))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
      ASM_REWRITE_TAC[]] THEN NO_TAC;
    ALL_TAC]);;

(* The arguments of the recursive call (at the state s of the call), with    *)
(* the write cursor and the bytes of out as owc and p                        *)

let S2N_FLUSH_REC_ARGS owc p =
  [`conn:int64`; `blocked:int64`; `cfl:int32`; `cfg:int64`; `fflags:byte`;
   `odata:int64`; `osize:int32`] @ owc @ p @
  [`read (memory :> bytes64(word_add conn (word 2104))) s`;
   `sendf:int64`; `ctx:int64`; `cv1:num`; `mx:num`;
   `rcd:num->byte->byte list->byte list`; `nxt:num->byte->byte list->num`;
   `sa:int64`; `8`; `read (memory :> bytes(sa,8)) s`;
   `read (memory :> bytes(io,iol)) s`; `ovr:int32`; `mfl:int16`;
   `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`; `cp:int64`;
   `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`; `c:int64`;
   `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`; `tag:byte`;
   `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`; `encf:int64`;
   `a:num`; `k:byte list`; `read (memory :> bytes(ka,kl)) s`; `ka:int64`;
   `kl:num`; `aeadv:num->int64->(num#byte list)option`;
   `blkv:num->int64->num option`; `cipv:num->int64->C option`;
   `ko:num->K`;
   `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
   `eloc:int64`; `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`; `io:int64`; `iol:num`; `outp:num->byte list`;
   `intr:num->num`];;

let S2N_FLUSH_AFTER_REC_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE S2N_FLUSH_DEFS) THEN TRY(FIRST_ASSUM CONTR_TAC);;

let S2N_FLUSH_REC_EMPTY_TAC k =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_FLUSH_GCC13_O2_EXEC, S2N_FLUSH0_EMPTY)
   (S2N_FLUSH_REC_ARGS [] []) k THEN
  S2N_FLUSH_AFTER_REC_TAC;;

let S2N_FLUSH_REC_RC0_TAC k =
  let lenrec = mk_comb(`LENGTH:byte list->num`,S2N_FLUSH_ALERT_REC) in
  let owc = mk_comb(`word:num->int32`,lenrec) in
  SUBGOAL_THEN (mk_eq(mk_comb(`val:int32->num`,owc),lenrec)) ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC (mk_binop `(<=):num->num->bool` lenrec `val(osize:int32)`)
    THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_FLUSH_GCC13_O2_EXEC, S2N_FLUSH0_RC0)
   (S2N_FLUSH_REC_ARGS [owc] [S2N_FLUSH_ALERT_REC]) k THEN
  S2N_FLUSH_AFTER_REC_TAC;;

(* The ends of the paths of the alert (the witnesses of the bytes sent, and *)
(* the state of AWS-LC after the two calls)                                  *)

let S2N_FLUSH_AEAD_TAC =
  W(fun (asl,w) ->
    let _,bod = dest_exists w in
    let n = lhand(lhand bod) in
    EXISTS_TAC n THEN CONJ_TAC THENL
     [REFL_TAC;
      CONJ_TAC THENL
       [s2n_rwh_aead_chain_tac; ASM_REWRITE_TAC[]]]);;

let S2N_FLUSH_AFINAL_TAC =
  S2N_FLUSH_FINAL_TAC THEN
  TRY(S2N_FLUSH_AEAD_TAC THEN NO_TAC) THEN
  TRY(REWRITE_TAC[GSYM APPEND_ASSOC] THEN NO_TAC) THEN
  TRY(FIRST
   [EXISTS_TAC `0` THEN
    REWRITE_TAC(LE_0::SUB_LIST_CLAUSES::S2N_FLUSH_DEFS) THEN NO_TAC;
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    EXISTS_TAC `LENGTH(p:byte list)` THEN
    REWRITE_TAC[S2N_FLUSH_SUB_LIST_APPEND_LEN; SUB_LIST_LENGTH] THEN
    ASM_REWRITE_TAC[LE_ADD; LE_REFL] THEN NO_TAC;
    EXISTS_TAC `LENGTH(p:byte list) + m` THEN
    REWRITE_TAC[S2N_FLUSH_SUB_LIST_APPEND_RIGHT; GSYM APPEND_ASSOC] THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN NO_TAC]);;

(* An error of the loop, with or without a record of the alert after p       *)

let S2N_FLUSH_AERRFINAL_TAC =
  S2N_FLUSH_FINAL_TAC THEN EXISTS_TAC `m:num` THEN
  SUBGOAL_THEN `m <= LENGTH(p:byte list)` ASSUME_TAC THENL
   [UNDISCH_TAC `m < val(owc:int32) - val(orc:int32)` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LT_IMP_LE] THEN
  TRY(UNDISCH_TAC `m < val(owc:int32) - val(orc:int32)` THEN ARITH_TAC);;

(* The body for an alert w, QUIC enabled or not                              *)

let S2N_FLUSH_ALERT_BODY_TAC rec_tac =
  let go = S2N_FLUSH_GO_TAC
   [layout "s2n_alerts_write_warning", S2N_FLUSH_AW_TAC;
    layout "s2n_flush", rec_tac] in
  S2N_FLUSH_START_TAC THEN ASM_CASES_TAC `owc:int32 = orc` THENL
   [S2N_FLUSH_EMPTY_TAC THEN go 10 THEN S2N_FLUSH_AFINAL_TAC;
    S2N_FLUSH_LOOP_TAC THENL
     [go 10 THEN S2N_FLUSH_AFINAL_TAC;
      S2N_FLUSH_GO_TAC [] 2 THEN S2N_FLUSH_AERRFINAL_TAC]];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_FLUSH_INTRO_TAC THEN S2N_FLUSH_NULL_TAC 4272 THEN
  ASM_CASES_TAC `w:byte = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN S2N_FLUSH_W0_TAC; ALL_TAC] THEN
  (* A pending alert: split on cfg and on QUIC *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(w:byte = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_FLUSH_SP64_TAC THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(cfg:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[ALL] THEN REPEAT STRIP_TAC THEN
  (fun gl ->
     let nocfg = exists (fun (_,th) -> concl th = `cfg:int64 = word 0`)
                        (fst gl) in
     let quic = if nocfg then `bit 2 (cfl:int32)`
                else `bit 2 (cfl:int32) \/ bit 1 (fflags:byte)` in
     ((if nocfg then ALL_TAC else S2N_FLUSH_CFG_FIELDS_TAC) THEN
      ASM_CASES_TAC quic THEN
      ASM_REWRITE_TAC(NOT_CONS_NIL::S2N_FLUSH_DEFS) THENL
       [S2N_FLUSH_ALERT_BODY_TAC S2N_FLUSH_REC_EMPTY_TAC;
        S2N_FLUSH_ALERT_BODY_TAC S2N_FLUSH_REC_RC0_TAC]) gl));;
