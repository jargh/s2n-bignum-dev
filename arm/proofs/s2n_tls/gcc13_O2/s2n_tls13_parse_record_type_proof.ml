(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_parse_record_type_spec.ml, and the      *)
(* relation of the function with the decoder tls_decode_inner_plaintext of   *)
(* common/tls13.ml (S2N_TLS13_PARSE_RECORD_TYPE_DECODER at the end). The     *)
(* loop that takes the bytes off the end is proved by induction on the       *)
(* write cursor i (S2N_PRT_LOOP), for the prefix of i bytes of the record    *)
(* and m zeros already taken off (tls_unpad m of the reversed prefix).       *)
(* s2n_stuffer_rewind_read is used through S2N_PRT_REWIND, proved from its   *)
(* code.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_parse_record_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_parse_record_type";
                         "s2n_stuffer_rewind_read"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_PRT_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_PRT_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_PRT_BYTELIST_1 = prove
 (`!(a:int64) x s.
     read (memory :> bytelist(a,1)) s = [x] <=>
     read (memory :> bytes8 a) s = x`,
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[LENGTH; num_of_bytelist; ARITH; MULT_CLAUSES; ADD_CLAUSES] THEN
  REWRITE_TAC[VAL_EQ]);;

let S2N_PRT_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

(* The prefix of SUC j bytes of l *)

let S2N_PRT_SUB_LIST_SUC = prove
 (`!(l:A list) j.
     j < LENGTH l ==> SUB_LIST(0,SUC j) l = APPEND (SUB_LIST(0,j) l) [EL j l]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ADD1; SUB_LIST_SPLIT; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_1]);;

let S2N_PRT_REVERSE_SUC = prove
 (`!(l:A list) j.
     j < LENGTH l
     ==> REVERSE(SUB_LIST(0,SUC j) l) =
         CONS (EL j l) (REVERSE(SUB_LIST(0,j) l))`,
  SIMP_TAC[S2N_PRT_SUB_LIST_SUC; REVERSE_APPEND; REVERSE; APPEND]);;

(* The bytes of the prefix of SUC j bytes: the prefix of j bytes and the    *)
(* byte j                                                                    *)

let S2N_PRT_BYTELIST_SPLIT = prove
 (`!(a:int64) (l:byte list) j s.
     j < LENGTH l /\
     read (memory :> bytelist(a,SUC j)) s = SUB_LIST(0,SUC j) l
     ==> read (memory :> bytelist(a,j)) s = SUB_LIST(0,j) l /\
         read (memory :> bytes8(word_add a (word j))) s = EL j l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`a:int64`,`pc:int64`;
               `SUB_LIST(0,j) (l:byte list)`,`l1:byte list`;
               `[EL j (l:byte list)]`,`l2:byte list`;
               `read memory s`,`s:int64->byte`]
          (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  ASM_SIMP_TAC[GSYM S2N_PRT_SUB_LIST_SUC; LENGTH_SUB_LIST; LENGTH; SUB_0] THEN
  SUBGOAL_THEN `MIN j (LENGTH(l:byte list)) = j /\
                MIN (SUC j) (LENGTH l) = SUC j`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM(num_CONV `1`); GSYM READ_COMPONENT_COMPOSE;
              S2N_PRT_BYTELIST_1] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* tls_unpad on a byte list with one more byte in front                      *)

let S2N_PRT_UNPAD_CONS = prove
 (`!m h (t:byte list).
     tls_unpad m (CONS h t) =
     if h = word 0 then tls_unpad (m + 1) t else SOME(REVERSE t,h,m)`,
  REWRITE_TAC[tls_unpad]);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_rewind_read(stuffer, n) for a stuffer that is not NULL: after *)
(* s2n_blob_validate, if the read cursor rc is below the 32-bit n the error  *)
(* S2N_ERR_STUFFER_OUT_OF_DATA is reported and the result is -1, otherwise   *)
(* the read cursor goes back by n and the result is 0. It uses 32 bytes of   *)
(* stack and 16 for its callee.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PRT_REWIND_STMT =
 `!stuffer n rc pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word_sub stackpointer (word 48),48;
          tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_rewind_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val rc < val n then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_sub rc n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`;;

let S2N_PRT_REWIND_TAC =
  let ex = S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `rc:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `val(rc:int32) < val(n:int32)` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `n:int32` `x1:int64` THEN
  run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PRT_CS; NOT_LE] THEN run THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_PRT_REWIND = prove(S2N_PRT_REWIND_STMT, S2N_PRT_REWIND_TAC);;

let S2N_PRT_SUC_SUB1 = prove
 (`!i. word_sub (word(SUC i)) (word 1):int32 = word i`,
  REWRITE_TAC[ADD1; WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_PRT_VAL_ZX8 = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_PRT_ZX8_EQ0 = prove
 (`!x:byte. word_zx x:int32 = word 0 <=> x = word 0`,
  REWRITE_TAC[GSYM VAL_EQ_0; S2N_PRT_VAL_ZX8]);;

(* The condition HI of the comparisons with the size limits                 *)

let S2N_PRT_HI16384 = GEN `a:int32`
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 16384:int32`] S2N_WORD_HI_LEMMA));;

let S2N_PRT_HI16401 = GEN `a:int32`
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 16401:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers: the calls of the stuffer functions, with the read     *)
(* cursor rctm at the call of s2n_stuffer_rewind_read and, in a round of the *)
(* loop, the cursors i and SUC i and the byte EL i l.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_PRT_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_PRT_WREG_TAC tm =
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
    CONV_TAC WORD_REDUCE_CONV; ALL_TAC];;

let S2N_PRT_RUN_TAC rctm =
  let ex = S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let w1 k = S2N_PRT_WREG_TAC (S2N_PRT_AT `read W1 s = word 1:int32` (k-1)) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_rewind_read",
    (fun k -> w1 k THEN
              sim S2N_PRT_REWIND
               [`stuffer:int64`; `word 1:int32`; rctm; `pc:num`;
                `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                `ea:int64`; `el:num`; `ev:num`] k THEN
              RULE_ASSUM_TAC(REWRITE_RULE[S2N_PRT_SUC_SUB1]));
    layout "s2n_stuffer_read_uint8",
    (fun k -> sim S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
               [`stuffer:int64`; `rt:int64`; `bdata:int64`; `bsize:int32`;
                `word i:int32`; `word(SUC i):int32`; `EL i (l:byte list)`;
                `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
               k);
    layout "s2n_stuffer_wipe_n",
    (fun k -> w1 k THEN
              sim S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
               [`stuffer:int64`; `word 1:int32`; `bdata:int64`; `bsize:int32`;
                `word_add (word i) (word 1):int32`; `word(SUC i):int32`;
                `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
               k);
    layout "s2n_stuffer_reread",
    (fun k -> sim S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
               [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
               k)]);;

(* ------------------------------------------------------------------------- *)
(* The loop, from its header s2n_tls13_parse_record_type_loop1 (with the     *)
(* stuffer in x19, record_type in x20 and the saved registers in the frame   *)
(* at sp), for read and write cursors i, the byte at record_type 0 and the   *)
(* first i bytes of l before the cursor, after m zeros taken off: the result *)
(* is that of tls_unpad m on the reversed prefix.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PRT_LOOP_STMT =
 `!stuffer rt bdata bsize wc0 l pc sp tga mmf msf tlsb ea el ev
   x29v x30v x19v x20v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(stuffer = word 0) /\ ~(rt = word 0) /\ ~(bdata = word 0) /\
     val(wc0:int32) <= val(bsize:int32) /\
     val bdata + val bsize <= 2 EXP 64 /\ LENGTH(l:byte list) = val wc0 /\
     ALL (nonoverlapping (word_sub sp (word 80),112))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub sp (word 80),112; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; rt,1] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub sp (word 80),112; tlsb,libs2n_tls_size;
          ea,el; rt,1] /\
     ALL (nonoverlapping (rt,1))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub sp (word 80),112; tlsb,libs2n_tls_size;
          ea,el]
     ==> !i m.
           i <= val wc0
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s =
                     word(pc + s2n_tls13_parse_record_type_loop1) /\
                     read SP s = sp /\
                     read X19 s = stuffer /\ read X20 s = rt /\
                     read (memory :> bytes64 stuffer) s = bdata /\
                     read (memory :> bytes32(word_add stuffer (word 8))) s =
                     bsize /\
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     word i /\
                     read (memory :> bytes32(word_add stuffer (word 28))) s =
                     word i /\
                     read (memory :> bytes8 rt) s = word 0 /\
                     read (memory :> bytelist(bdata,i)) s = SUB_LIST(0,i) l /\
                     read (memory :> bytes64 sp) s = x29v /\
                     read (memory :> bytes64(word_add sp (word 8))) s = x30v /\
                     read (memory :> bytes64(word_add sp (word 16))) s =
                     x19v /\
                     read (memory :> bytes64(word_add sp (word 24))) s =
                     x20v /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes64(word(pc + got_memset))) s =
                     msf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = x30v /\
                     read SP s = word_add sp (word 32) /\
                     read X29 s = x29v /\ read X30 s = x30v /\
                     read X19 s = x19v /\ read X20 s = x20v /\
                     (if tls_unpad m (REVERSE(SUB_LIST(0,i) l)) = NONE then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_STUFFER_OUT_OF_DATA
                      else
                        ?c t n. tls_unpad m (REVERSE(SUB_LIST(0,i) l)) =
                                SOME(c,t,n) /\
                                (if 2 EXP 14 < LENGTH c then
                                   read X0 s = word 0xffffffff /\
                                   read (memory :> bytes32
                                          (word_add tlsb (word tls_s2n_errno)))
                                        s =
                                   word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                                 else
                                   read X0 s = word 0 /\
                                   read (memory :> bytes8 rt) s = t /\
                                   read (memory :> bytes32
                                          (word_add stuffer (word 24))) s =
                                   word 0 /\
                                   read (memory :> bytes32
                                          (word_add stuffer (word 28))) s =
                                   word(LENGTH c) /\
                                   read (memory :> bytelist(bdata,LENGTH c))
                                        s = c)))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
                 MAYCHANGE [memory :> bytes(word_sub sp (word 80),112);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(rt,1);
                            memory :> bytes(word_add stuffer (word 24),8);
                            memory :> bytes(bdata,val wc0)])`;;

let S2N_PRT_LOOP = prove
 (S2N_PRT_LOOP_STMT,
  let ex = S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_EXEC in
  let final =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `val(word 1:int32) = 1 /\ val(word 0:int32) = 0 /\
                ~(1 = 0) /\ 0 < 1` STRIP_ASSUME_TAC
  THENL [CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL
   [(* No byte left: s2n_stuffer_rewind_read fails *)
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; REVERSE; tls_unpad] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_PRT_RUN_TAC `word 0:int32` THEN final;
    ALL_TAC] THEN
  (* The byte i taken off the end *)
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < LENGTH(l:byte list) /\ SUC i < 2 EXP 32` STRIP_ASSUME_TAC
  THENL
   [MP_TAC(ISPEC `wc0:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word i:int32) = i /\ val(word(SUC i):int32) = SUC i /\
    val(word_add (word i) (word 1):int32) = SUC i /\
    i <= SUC i /\ SUC i <= val(bsize:int32) /\ ~(SUC i < 1) /\
    ~(SUC i < i + 1) /\ MIN 1 (SUC i) = 1 /\ SUC i - 1 = i /\
    MIN (SUC i) i = i`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1] THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC S2N_PRT_VAL_WORD32) THEN
    TRY(REWRITE_TAC[MIN]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_PRT_REVERSE_SUC; S2N_PRT_UNPAD_CONS] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`bdata:int64`; `l:byte list`; `i:num`; `s0:armstate`]
               S2N_PRT_BYTELIST_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `read (memory :> bytelist(bdata,SUC i)) s0`)) THEN
  S2N_PRT_RUN_TAC `word(SUC i):int32` THEN
  ASM_CASES_TAC `EL i (l:byte list) = word 0` THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PRT_VAL_ZX8; VAL_EQ_0; WORD_ZX_0;
             S2N_PRT_ZX8_EQ0] THENL
   [(* A zero of padding: the induction hypothesis *)
    FIRST_X_ASSUM(MP_TAC o SPEC `m + 1` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
          (concl th))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC i <= val(wc0:int32)` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC ex "s20" THEN
    ABBREV_TAC `w0n = val(wc0:int32)` THEN S2N_FINAL_TAC;
    (* The content type: s2n_stuffer_reread and the size of the content *)
    S2N_PRT_RUN_TAC `word(SUC i):int32` THEN
    ASM_CASES_TAC `16384 < i` THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; S2N_PRT_HI16384] THEN
    S2N_PRT_RUN_TAC `word(SUC i):int32` THEN
    ABBREV_TAC `w0n = val(wc0:int32)` THEN S2N_FINAL_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT; REVERSE_REVERSE] THEN
    MAP_EVERY EXISTS_TAC
     [`SUB_LIST(0,i) (l:byte list)`; `EL i (l:byte list)`; `m:num`] THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN
    (SUBGOAL_THEN `MIN i (LENGTH(l:byte list) - 0) = i` SUBST1_TAC THENL
      [REWRITE_TAC[SUB_0; MIN] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 EXP 14 = 16384`]]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `rt:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ASM_CASES_TAC `16401 < val(wc:int32) - val(rc:int32)` THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--9) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_PRT_HI16401] THENL
   [(* Too many bytes for a protected record *)
    run THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  (* s2n_stuffer_skip_read of all the bytes, then the loop *)
  ARM_STEPS_TAC ex (10--11) THEN
  S2N_PRT_WREG_TAC `read W1 s11 = word_sub (wc:int32) rc` THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + (val wc - val rc))`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`stuffer:int64`; `word_sub (wc:int32) rc`; `rc:int32`; `wc:int32`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 12 THEN
  ARM_STEPS_TAC ex (13--15) THEN
  SUBGOAL_THEN `LENGTH(l:byte list) = val(wc:int32)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(bdata,val(wc:int32))) s15`)) THEN
    SIMP_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  SUBGOAL_THEN `SUB_LIST(0,val(wc:int32)) (l:byte list) = l` ASSUME_TAC THENL
   [MATCH_MP_TAC SUB_LIST_REFL THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [WORD_RULE `word_add rc (word_sub wc rc):int32 = wc`]) THEN
  MP_TAC(SPECL [`stuffer:int64`; `rt:int64`; `bdata:int64`; `bsize:int32`;
    `wc:int32`; `l:byte list`; `pc:num`;
    `word_sub stackpointer (word 32):int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `x29_init:int64`; `returnaddress:int64`; `x19_init:int64`;
    `x20_init:int64`] S2N_PRT_LOOP) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_sub x (word 32)) (word 80):int64 =
                         word_sub x (word 112)`] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN ALIGNED_WORD_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`val(wc:int32)`; `0`]) THEN
  ASM_REWRITE_TAC[LE_REFL; WORD_VAL] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s16" THEN
  ABBREV_TAC `w0n = val(wc:int32)` THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE));;

(* ------------------------------------------------------------------------- *)
(* The relation with the decoder of common/tls13.ml: the decoder gives       *)
(* SOME(c,t,n) exactly when the split at the last byte that is not 0 (that   *)
(* the code computes) does and the inner plaintext has at most 2^14 + 1      *)
(* bytes; the split is the inner plaintext (c,t,n); and for an inner         *)
(* plaintext that the decoder accepts, both size checks of the code pass     *)
(* (LENGTH l <= 16401 and LENGTH c <= 2^14), so that for rc = 0 the code     *)
(* succeeds with the decoder's c and t. The code also accepts the l with     *)
(* 2^14 + 1 < LENGTH l <= 2^14 + 17 and LENGTH c <= 2^14, which the decoder  *)
(* rejects.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_PARSE_RECORD_TYPE_DECODER = prove
 (`!(l:byte list) c t n.
     (tls_decode_inner_plaintext l = SOME(c,t,n) <=>
      tls_unpad 0 (REVERSE l) = SOME(c,t,n) /\ LENGTH l <= 2 EXP 14 + 1) /\
     (tls_unpad 0 (REVERSE l) = SOME(c,t,n)
      ==> l = tls_inner_plaintext(c,t,n) /\ ~(t = word 0) /\
          LENGTH l = LENGTH c + 1 + n) /\
     (tls_decode_inner_plaintext l = SOME(c,t,n)
      ==> LENGTH l <= 16401 /\ LENGTH c <= 2 EXP 14)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `tls_unpad 0 (REVERSE l) = SOME(c,t,n)
    ==> l = tls_inner_plaintext(c,t,n) /\ ~(t = word 0) /\
        LENGTH l = LENGTH c + 1 + n`
  ASSUME_TAC THENL
   [REWRITE_TAC[TLS_UNPAD; SUB_0; LE_0] THEN STRIP_TAC THEN
    REWRITE_TAC[tls_inner_plaintext] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `REVERSE:byte list->byte list`) THEN
    REWRITE_TAC[REVERSE_REVERSE; REVERSE_APPEND; REVERSE; REVERSE_REPLICATE;
                GSYM APPEND_ASSOC; APPEND] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; LENGTH_REPLICATE] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_decode_inner_plaintext] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_ARITH_TAC);;
