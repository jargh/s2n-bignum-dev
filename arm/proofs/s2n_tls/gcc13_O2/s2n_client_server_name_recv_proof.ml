(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_server_name_recv_spec.ml: the error    *)
(* report for a NULL conn, and otherwise the test of the first byte of the   *)
(* buffer, the call of s2n_client_server_name_parse (with the result of the  *)
(* decoder split before the simulation), the test of the length of the host  *)
(* name and the copy by s2n_ensure_memmove_trace, after which the buffer is  *)
(* the name followed by the rest of its old contents (kept from the start).  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_server_name_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_server_name_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Byte lists in memory (as in s2n_recv_supported_sig_scheme_list_proof.ml), *)
(* the first byte of the buffer, the words of the code, and the length of    *)
(* the host name.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_SERVER_NAME_RECV_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_CLIENT_SERVER_NAME_RECV_SPLIT3 = prove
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

let S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_CLIENT_SERVER_NAME_RECV_SPLIT3) THEN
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
  REWRITE_TAC[S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND;
              S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_CLIENT_SERVER_NAME_RECV_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CLIENT_SERVER_NAME_RECV_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_CLIENT_SERVER_NAME_RECV_BYTES8_HD = prove
 (`!(a:int64) n l s.
     read (memory :> bytelist(a,n)) s = l /\ 0 < n
     ==> read (memory :> bytes8 a) s = HD l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `n = SUC(n - 1)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[HD; bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[READ_BYTES_1; WORD_VAL]);;

let S2N_CLIENT_SERVER_NAME_RECV_ZXB = prove
 (`!b:byte. (word_zx b:int32 = word 0 <=> b = word 0) /\
            (val(word_zx b:int32) = 0 <=> b = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ZX_GEN; DIMINDEX_8;
                           DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 2 EXP 8 ==> x < 2 EXP 32`]);;

let S2N_CLIENT_SERVER_NAME_RECV_BUF_NONZERO = prove
 (`!sp:int64.
     aligned 16 (word_add sp (word 224))
     ==> ~(word_add sp (word 200) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 224):int64)` THEN
  SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 224) =
                        word_add (word_add sp (word 200)) (word 24)`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_CLIENT_SERVER_NAME_RECV_DST = prove
 (`!conn:int64 k.
     ~(conn = word 0) /\ val conn + k < 2 EXP 64
     ==> ~(word_add conn (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  UNDISCH_TAC `~(conn:int64 = word 0)` THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_RECV_HI254 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 254:int32`] S2N_WORD_HI_LEMMA));;

let S2N_CLIENT_SERVER_NAME_RECV_SIZE = prove
 (`!h:byte list.
     LENGTH h < 2 EXP 16
     ==> (254 < val(word_sub (word(LENGTH h)) (word 1):int32) <=>
          ~(~(h = []) /\ LENGTH h < 256))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `LENGTH(h:byte list) MOD 4294967296 = LENGTH h`
   SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_RECV_ZXH = prove
 (`!h:byte list.
     LENGTH h < 2 EXP 16
     ==> word_zx(word(LENGTH h):int32):int64 = word(LENGTH h) /\
         word_zx(word(LENGTH h):int64):int32 = word(LENGTH h) /\
         val(word(LENGTH h):int64) = LENGTH h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `LENGTH(h:byte list) MOD 2 EXP 32 = LENGTH h /\
                LENGTH(h:byte list) MOD 2 EXP 64 = LENGTH h`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_RECV_PTR = prove
 (`!(bdata:int64) k m.
     ~(bdata = word 0) /\ val bdata + m < 2 EXP 64 /\ k <= m
     ==> ~(word_add bdata (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(bdata:int64) + k) MOD 2 EXP 64 = val bdata + k`
   SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC);;

let S2N_CLIENT_SERVER_NAME_RECV_LEN5 = prove
 (`!l h r. s2n_get_server_name_gcc13_O2 l = SOME(h,r)
           ==> 5 + LENGTH h <= LENGTH l /\ LENGTH h < 2 EXP 16`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_GET_SERVER_NAME_GCC13_O2_SOME] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT;
    tls_host_name; LENGTH; LENGTH_TLS_VECTOR] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof. The NULL conn (the error report), the NULL stuffer (the error  *)
(* of s2n_client_server_name_parse is ignored), a name set already (nothing  *)
(* done), and otherwise the cases of the decoder: an error (ignored), a host *)
(* name h that is empty or too long (ignored) or of 1 to 255 bytes (copied   *)
(* by s2n_ensure_memmove_trace; the rest of the buffer is kept, as a fact    *)
(* from the start that the simulation carries).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and sp = sim S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and mm = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let sp_args =
   [`stuffer:int64`; `read X1 s`; `read (memory :> bytes64 stuffer) s`;
    `read (memory :> bytes32(word_add stuffer (word 8))) s`;
    `read (memory :> bytes32(word_add stuffer (word 24))) s`;
    `read (memory :> bytes32(word_add stuffer (word 28))) s`;
    `read (memory :> bytes8(word_add stuffer (word 36))) s`;
    `read (memory :> bytelist
       (word_add (read (memory :> bytes64 stuffer) s)
         (word(val(read (memory :> bytes32(word_add stuffer (word 24))) s))),
        val(read (memory :> bytes32(word_add stuffer (word 28))) s) -
        val(read (memory :> bytes32(word_add stuffer (word 24))) s))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and mm_args =
   [`read X0 s`; `read X1 s`; `read X2 s`;
    `read (memory :> bytes(read X1 s,val(read X2 s))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and sname = `word_add conn (word s2n_connection__server_name):int64` in
  (* The common start: the test of conn and of the first byte of sn       *)
  let start =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN
     `read (memory :> bytes8(word_add conn (word s2n_connection__server_name)))
           s0 = HD(sn:byte list)` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_RECV_BYTES8_HD THEN
      EXISTS_TAC `256` THEN CONV_TAC NUM_REDUCE_CONV THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--7) THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CLIENT_SERVER_NAME_RECV_ZXB]
  (* The call of s2n_client_server_name_parse, and its result for h      *)
  and parse =
    ARM_STEPS_TAC ex (8--12) THEN sp sp_args 13 in
  let parse_some =
    parse THEN
    RULE_ASSUM_TAC(REWRITE_RULE[option_DISTINCT;
                                S2N_CLIENT_SERVER_NAME_RECV_UNWIND]) THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) &&
         can (find_term ((=) `s13:armstate`)) (concl th)
      then STRIP_ASSUME_TAC th else NO_TAC)) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `stuffer:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`; `l:byte list`;
    `sn:byte list`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 224 THEN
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
  MP_TAC(SPEC `stackpointer:int64` S2N_CLIENT_SERVER_NAME_RECV_BUF_NONZERO)
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn: the error report *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `s2n_connection__server_name:num`]
    S2N_CLIENT_SERVER_NAME_RECV_DST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer: nothing is copied *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ASM_CASES_TAC `HD(sn:byte list) = word 0` THEN start THENL
     [parse THEN ARM_STEPS_TAC ex (14--18) THEN S2N_FINAL_TAC;
      ARM_STEPS_TAC ex (8--11) THEN S2N_FINAL_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_CLIENT_SERVER_NAME_RECV_PURE_TAC `LENGTH(sn:byte list) = 256`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_LENGTH)) THEN
  S2N_CLIENT_SERVER_NAME_RECV_PURE_TAC
   `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_LENGTH)) THEN
  ASM_CASES_TAC `HD(sn:byte list) = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* A name is set already: nothing is done *)
    start THEN ARM_STEPS_TAC ex (8--11) THEN S2N_FINAL_TAC] THEN
  MP_TAC(ISPEC `s2n_get_server_name_gcc13_O2 l` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h:byte list` (X_CHOOSE_THEN `r:byte list`
      ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[option_DISTINCT; S2N_CLIENT_SERVER_NAME_RECV_UNWIND] THENL
   [(* The decoding fails, which is ignored *)
    start THEN parse THEN ARM_STEPS_TAC ex (14--18) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* A host name h *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_CLIENT_SERVER_NAME_RECV_LEN5 o
    check (fun th -> is_eq(concl th) &&
                     lhand(concl th) = `s2n_get_server_name_gcc13_O2 l`)) THEN
  MP_TAC(SPEC `h:byte list` S2N_CLIENT_SERVER_NAME_RECV_SIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `~(h:byte list = []) /\ LENGTH h < 256` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `~(h:byte list = []) /\ LENGTH h < 256`
      then STRIP_ASSUME_TAC th else NO_TAC);
    (* An empty or too long name, ignored *)
    start THEN parse_some THEN ARM_STEPS_TAC ex (14--17) THEN
    ARM_STEPS_TAC ex [18] THEN
    S2N_PC_TAC[S2N_CLIENT_SERVER_NAME_RECV_HI254; WORD_ZX_ZX_32_64] THEN
    ARM_STEPS_TAC ex (19--22) THEN S2N_FINAL_TAC] THEN
  (* The copy of h *)
  MP_TAC(SPEC `h:byte list` S2N_CLIENT_SERVER_NAME_RECV_ZXH) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `val(rc:int32) + 5 + LENGTH(h:byte list) <= val(bsize:int32)`
   ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`bdata:int64`; `val(rc:int32) + 5`; `val(bsize:int32)`]
    S2N_CLIENT_SERVER_NAME_RECV_PTR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  start THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add (word_add conn
            (word s2n_connection__server_name)) (word(LENGTH(h:byte list))),
            256 - LENGTH h)) s7 =
    SUB_LIST(LENGTH h,256 - LENGTH h) (sn:byte list)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_SUB THEN
    EXISTS_TAC `256` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `LENGTH(h:byte list) < 256` THEN ARITH_TAC];
    ALL_TAC] THEN
  parse_some THEN ARM_STEPS_TAC ex (14--17) THEN ARM_STEPS_TAC ex [18] THEN
  S2N_PC_TAC[S2N_CLIENT_SERVER_NAME_RECV_HI254; WORD_ZX_ZX_32_64] THEN
  ARM_STEPS_TAC ex (19--22) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add bdata (word(val(rc:int32) + 5)),
                          LENGTH(h:byte list))) s22 = num_of_bytelist h`
   ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "bytelist"))
          (lhand(concl th)) &&
      rand(concl th) = `h:byte list`)) THEN
    SIMP_TAC[READ_BYTELIST_EQ_BYTES];
    ALL_TAC] THEN
  mm mm_args 23 THEN ARM_STEPS_TAC ex [24] THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (25--28) THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add conn (word s2n_connection__server_name),
            LENGTH(h:byte list))) s28 = h`
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  S2N_FINAL_TAC THEN
  MP_TAC(ISPECL [sname; `h:byte list`;
    `SUB_LIST(LENGTH(h:byte list),256 - LENGTH h) (sn:byte list)`;
    `s28:armstate`]
    S2N_CLIENT_SERVER_NAME_RECV_BYTELIST_APPEND) THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN
  SUBGOAL_THEN `LENGTH(h:byte list) + MIN (256 - LENGTH h)
                 (LENGTH(sn:byte list) - LENGTH h) = 256 /\
                MIN (256 - LENGTH h) (LENGTH sn - LENGTH h) =
                256 - LENGTH h`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `LENGTH(h:byte list) < 256` THEN
    UNDISCH_TAC `LENGTH(sn:byte list) = 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]);;
