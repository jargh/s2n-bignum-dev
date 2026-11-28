(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_process_server_name_spec.ml: the    *)
(* theorem of s2n_extension_process_spec.ml for the fields of the extension  *)
(* type, with the contracts of its callbacks proved from the theorems of     *)
(* s2n_client_server_name_recv and s2n_extension_noop_if_missing for the     *)
(* buffer of the server name as the region (wa,wl) that they may write. The *)
(* bytes of the connection that the contracts mention, and the fields of it  *)
(* that the statement of s2n_extension_process reads but this one does not   *)
(* need, are ghosts.                                                         *)
(*                                                                           *)
(* The table may be inside the connection: the disjointness of the entry of  *)
(* the extension from the bitmaps and from the buffer of the server name,    *)
(* which the statement assumes, gives the preconditions of                   *)
(* s2n_extension_process about the entry.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_server_name_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_PSN_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_noop_if_missing"];;

(* ------------------------------------------------------------------------- *)
(* Byte lists and their bytes, the length of the new buffer, and the cases   *)
(* of the receipt.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_PSN_BYTELIST = prove
 (`!(a:int64) n l s.
     LENGTH l = n
     ==> (read (memory :> bytelist(a,n)) s = l <=>
          read (memory :> bytes(a,n)) s = num_of_bytelist l)`,
  SIMP_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_PSN_LENGTH = prove
 (`!sn d. LENGTH sn = 256
          ==> LENGTH(s2n_extension_process_server_name_gcc13_O2 sn d) = 256`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_extension_process_server_name_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `s2n_get_server_name_gcc13_O2 d` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `h:byte list` (X_CHOOSE_THEN `r:byte list`
      SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[s2n_extension_process_server_name_set_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN
  ASM_ARITH_TAC);;

let S2N_PSN_UNWIND = prove
 (`!P (a:byte list) (b:byte list).
     (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

(* The receipt as s2n_client_server_name_recv states it, for a buffer that   *)
(* is not set (its first byte 0)                                             *)

let S2N_PSN_RECEIVED = prove
 (`!sn d x.
     (s2n_get_server_name_gcc13_O2 d = NONE ==> x = sn) /\
     (!h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r)
            ==> x = (if ~(h = []) /\ LENGTH h < 256
                     then APPEND h (SUB_LIST(LENGTH h,256 - LENGTH h) sn)
                     else sn))
     ==> x = s2n_extension_process_server_name_set_gcc13_O2 sn
              (s2n_get_server_name_gcc13_O2 d)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `s2n_get_server_name_gcc13_O2 d` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `h:byte list` (X_CHOOSE_THEN `r:byte list`
      SUBST1_TAC))) THEN
  REWRITE_TAC[option_DISTINCT; S2N_PSN_UNWIND;
              s2n_extension_process_server_name_set_gcc13_O2] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The contract of the recv callback, from the theorem of                    *)
(* s2n_client_server_name_recv: it succeeds, and the buffer of the server    *)
(* name (whose 256 bytes are sn) becomes the new buffer.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PSN_RECV = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc sn d err.
     (~(conn = word 0) ==> val conn + s2n_connection_size <= 2 EXP 64) /\
     LENGTH sn = 256
     ==> s2n_extension_recv_recv_contract_gcc13_O2
          (word(pc + s2n_client_server_name_recv)) 256 pc
          tga mmf msf tlsb ea el ev conn cc
          (word_add conn (word s2n_connection__server_name)) 256
          (num_of_bytelist sn) d T
          (num_of_bytelist(s2n_extension_process_server_name_gcc13_O2 sn d))
          err`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN
  ASM_REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `num_of_bytelist(sn:byte list)`)) THEN
  ASM_SIMP_TAC[GSYM S2N_PSN_BYTELIST] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `bdata:int64`;
                `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`;
                `d:byte list`; `sn:byte list`; `pc:num`;
                `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
                `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC S2N_PSN_EXEC "s1" THEN
  S2N_FINAL_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP S2N_PSN_BYTELIST
    (SPEC_ALL(MATCH_MP S2N_PSN_LENGTH th)))]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_CASES_TAC `HD(sn:byte list) = word 0` THEN
  ASM_REWRITE_TAC[s2n_extension_process_server_name_gcc13_O2] THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "some")) THEN
    MATCH_MP_TAC S2N_PSN_RECEIVED THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`h:byte list`; `r:byte list`] THEN DISCH_TAC THEN
    REMOVE_THEN "some" (MP_TAC o SPECL [`h:byte list`; `r:byte list`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The contract of the if_missing callback, from the theorem of              *)
(* s2n_extension_noop_if_missing: it succeeds and changes nothing.           *)
(* ------------------------------------------------------------------------- *)

let S2N_PSN_IF_MISSING = prove
 (`!pc tga mmf msf tlsb ea el ev conn cc wa wl cw err.
     s2n_extension_is_missing_if_missing_contract_gcc13_O2
      (word(pc + s2n_extension_noop_if_missing)) 256 pc
      tga mmf msf tlsb ea el ev conn cc wa wl cw T cw err`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_is_missing_if_missing_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`pc:num`; `returnaddress:int64`]
   S2N_EXTENSION_NOOP_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC S2N_PSN_EXEC "s1" THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The fields of the extension type: its pointers are not NULL (they are not *)
(* multiples of 4096), its type is supported with the id 2, it is a request  *)
(* and its minimum version is 0.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_PSN_NONZERO = prove
 (`!pc k. aligned 4096 (word pc:int64) /\ ~(k MOD 4096 = 0)
          ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned; GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `\n. n MOD 4096`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. (n MOD 2 EXP 64) MOD 4096 = n MOD 4096`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
    REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`; MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `pc:num`)) (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL] THEN ASM_REWRITE_TAC[]);;

let S2N_PSN_FACTS = prove
 (`MEM tls_ext_server_name s2n_supported_extensions_gcc13_O2 /\
   s2n_extension_id_gcc13_O2 tls_ext_server_name = 2 /\
   ~bit 0 (word 0:byte) /\ val(word 0:int16) = 0`,
  REWRITE_TAC[tls_ext_server_name; s2n_supported_extensions_gcc13_O2;
              s2n_extension_id_gcc13_O2; s2n_extension_index_gcc13_O2;
              MEM] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PSN_ADDR = prove
 (`(!pc k m. word_add (word(pc + k):int64) (word m) = word(pc + k + m)) /\
   (!(p:int64) n k. word_add (word_add p (word n)) (word k) =
                    word_add p (word(n + k)))`,
  REWRITE_TAC[GSYM WORD_ADD; GSYM WORD_ADD_ASSOC; ADD_ASSOC]);;

let S2N_PSN_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

(* Discharge the implications among the assumptions whose antecedents the    *)
(* other assumptions give                                                    *)

let S2N_PSN_MP_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) then
      let ant = lhand(concl th) in
      SUBGOAL_THEN ant (fun ath -> STRIP_ASSUME_TAC(MP th ath)) THENL
       [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]
    else NO_TAC));;

let S2N_PSN_ANTS_TAC =
  REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  S2N_PSN_MP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN
  TRY(S2N_VAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof: the bytes of the connection and the fields that this statement *)
(* does not need as ghosts, the length of the buffer, and the theorem of     *)
(* s2n_extension_process for the extension type, with the contracts above,   *)
(* whose precondition, postcondition and frame are those of the statement.   *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_SERVER_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EXTENSION_PROCESS_SERVER_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `parsed:int64`; `sn:byte list`;
    `rcv:num`; `pdata:int64`; `psize:int32`; `ptype:int16`; `pproc:byte`;
    `d:byte list`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `cc:num`
   `read (memory :> bytes(conn,s2n_connection_size))` THEN
  GHOST_INTRO_TAC `av:byte`
   `read (memory :> bytes8(word_add conn
      (word s2n_connection__actual_protocol_version)))` THEN
  GHOST_INTRO_TAC `snt:num`
   `read (memory :> bytes(word_add conn
      (word s2n_connection__extension_requests_sent),3))` THEN
  GHOST_INTRO_TAC `rsp:num`
   `read (memory :> bytes(word_add conn
      (word s2n_connection__extension_responses_received),3))` THEN
  S2N_PSN_PURE_TAC `LENGTH(sn:byte list) = 256`
   (FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `sn:byte list`)) THEN
    MESON_TAC[READ_BYTELIST_EQ_BYTES]) THEN
  SUBGOAL_THEN
   `~(word(pc + data_s2n_client_server_name_extension):int64 = word 0) /\
    ~(word(pc + s2n_client_server_name_recv):int64 = word 0) /\
    ~(word(pc + s2n_extension_noop_if_missing):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_PSN_NONZERO THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`word(pc + data_s2n_client_server_name_extension):int64`;
    `conn:int64`; `parsed:int64`; `tls_ext_server_name`; `word 0:byte`;
    `word 0:int16`; `word(pc + s2n_client_server_name_recv):int64`;
    `word(pc + s2n_extension_noop_if_missing):int64`; `cc:num`;
    `av:byte`; `snt:num`; `rcv:num`; `rsp:num`;
    `word_add conn (word s2n_connection__server_name):int64`; `256`;
    `num_of_bytelist(sn:byte list)`; `pdata:int64`; `psize:int32`;
    `ptype:int16`; `pproc:byte`; `d:byte list`; `T`;
    `num_of_bytelist(s2n_extension_process_server_name_gcc13_O2 sn d)`;
    `0`; `T`; `num_of_bytelist(sn:byte list)`; `0`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[S2N_PSN_FACTS; ALL; S2N_PSN_IF_MISSING] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV THENC NUM_REDUCE_CONV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC S2N_PSN_RECV THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    S2N_PSN_ANTS_TAC THEN S2N_PSN_ANTS_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[S2N_PSN_ADDR] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM S2N_PSN_BYTELIST];
    REWRITE_TAC[S2N_PSN_ADDR; CONJUNCT1 LT; COND_ID] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC[subsumed];
    REPEAT GEN_TAC THEN BETA_TAC THEN
    REWRITE_TAC[S2N_PSN_ADDR; CONJUNCT1 LT; COND_ID] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
                (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[S2N_PSN_BYTELIST; S2N_PSN_LENGTH]]);;
