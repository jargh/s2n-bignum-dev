(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_socket_write_spec.ml, and of the send         *)
(* contract of s2n_connection_send_stuffer_spec.ml for s2n_socket_write.     *)
(*                                                                           *)
(* The proof is that of s2n_socket_read_proof.ml (which has no context to    *)
(* write here): it splits on a NULL context or buffer and on the sign of the *)
(* file descriptor before the preservation of the registers, and simulates   *)
(* each path with S2N_RUN_TAC, extended with the calls of __errno_location   *)
(* and write through the PLT and their contracts.                            *)
(*                                                                           *)
(* S2N_SOCKET_WRITE_SEND_CONTRACT_GCC13_O2: s2n_socket_write meets           *)
(* s2n_connection_send_stuffer_send_contract_gcc13_O2 for a context ctx that *)
(* is not NULL, when the environment (ea,el) contains the GOT slots of write *)
(* and __errno_location and fixes them, the region (io,iol) of the callback  *)
(* contains the context and the region (ks,ksl) of the state of the files    *)
(* (which do not overlap), and the output and the measure of the callback,   *)
(* outp' and intr', are those of write, outp and intr, for the file          *)
(* descriptor in the context and the state of the files (for such regions,   *)
(* S2N_SOCKET_WRITE_VIEW_GCC13_O2 gives them explicitly, as for              *)
(* s2n_socket_read).                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SOCKET_WRITE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_socket_write"; "plt_tls_get_addr"; "plt_write";
    "plt_errno_location"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the length zero-extended to 64 bits, the test of the result of    *)
(* write (with CMP after adding 2^31), and the 32-bit result.                *)
(* ------------------------------------------------------------------------- *)

let S2N_SWR_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let S2N_SWR_RANGE = prove
 (`!k. k < 2 EXP 31
       ==> ~(4294967295 <= val(word_add (word k:int64) (word 2147483648)) /\
             ~(val(word_add (word k:int64) (word 18446744071562067969)) = 0))`,
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `k = 2147483647` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[DE_MORGAN_THM] THEN DISJ1_TAC THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `k MOD 18446744073709551616 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `k < 2 EXP 31` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(k + 2147483648) MOD 18446744073709551616 = k + 2147483648`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `k < 2 EXP 31` THEN ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `k < 2 EXP 31` THEN UNDISCH_TAC `~(k = 2147483647)` THEN
    ARITH_TAC]);;

let S2N_SWR_W0_X0 = prove
 (`!s. read W0 s = word_zx(read X0 s):int32`,
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]);;

let S2N_SWR_ZX_WORD = prove
 (`!k. k < 2 EXP 31 ==> word_zx(word k:int64):int32 = word k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_64] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `k < 2 EXP 31` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The simulation, as for s2n_socket_read.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SWR_W0_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W0 s = fd:int32`)
   ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]; ALL_TAC];;

let S2N_SWR_PLT_TAC ex name ilist pre k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN pre (k + 3) THEN
  S2N_CALL_TAC name ex ilist (k + 4);;

let S2N_SWR_WRITE_TAC ex =
  S2N_SWR_PLT_TAC ex "write"
   [`fd:int32`; `buf:int64`; `read X2 s`; `data:byte list`; `kst:num`;
    `read X30 s`]
   (fun k ->
     S2N_SWR_W0_TAC k THEN
     SUBGOAL_THEN
      `val(word_zx(word_zx (x2:int64):int32):int64) = val(word_zx x2:int32)`
     ASSUME_TAC THENL [REWRITE_TAC[S2N_SWR_VAL_ZX]; ALL_TAC]);;

let S2N_SWR_RUN_TAC =
  let ex = S2N_SOCKET_WRITE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_errno_location",
    S2N_SWR_PLT_TAC ex "errno" [`read X30 s`] (K ALL_TAC);
    layout "plt_write", S2N_SWR_WRITE_TAC ex]);;

let S2N_SWR_INIT_TAC =
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `len:int32` `x2:int64`;;

let S2N_SWR_FINAL_TAC =
  S2N_FINAL_TAC THEN REWRITE_TAC[S2N_SWR_W0_X0] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SOCKET_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SOCKET_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let path = S2N_SWR_INIT_TAC THEN S2N_SWR_RUN_TAC
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN S2N_SWR_RUN_TAC in
  MAP_EVERY X_GEN_TAC [`ctx:int64`; `buf:int64`; `len:int32`; `fd:int32`;
    `data:byte list`; `e0:int32`; `kst:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `errf:int64`; `wrf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `ks:int64`; `ksl:num`;
    `outp:int32->num->byte list`; `intr:int32->num->num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let wrc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "errno"
     (REWRITE_RULE[s2n_connection_recv_stuffer_errno_location_contract]
       errc) THEN
    LABEL_TAC "write" (REWRITE_RULE[s2n_socket_write_write_contract] wrc) THEN
    MP_TAC rest) THEN
  (* A NULL context or buffer *)
  ASM_CASES_TAC `ctx:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path THEN S2N_SWR_FINAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(ctx:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `buf:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path THEN S2N_SWR_FINAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(buf:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* A negative file descriptor *)
  ASM_CASES_TAC `bit 31 (fd:int32)` THEN ASM_REWRITE_TAC[] THENL
   [path THEN branch THEN S2N_SWR_FINAL_TAC; ALL_TAC] THEN
  (* The call of write: k bytes, or a failure *)
  path THEN branch THENL
   [S2N_PC_TAC[MATCH_MP S2N_SWR_RANGE (ASSUME `k < 2 EXP 31`)] THEN
    S2N_SWR_RUN_TAC THEN S2N_SWR_FINAL_TAC THEN
    DISJ1_TAC THEN EXISTS_TAC `k:num` THEN
    ASM_SIMP_TAC[S2N_SWR_ZX_WORD; GSYM VAL_EQ_0];
    S2N_SWR_FINAL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Regions, as in s2n_socket_read_proof.ml.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SWR_CONTAINED_REFL = prove
 (`!(a:int64) n. contained (a,n) (a,n)`,
  REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]);;

let S2N_SWR_SUB = prove
 (`!(a:int64) m b n c k.
     contained (a,m) (b,n) /\ nonoverlapping (b,n) (c,k)
     ==> nonoverlapping (a,m) (c,k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`; `c:int64`; `k:num`] THEN
  ASM_REWRITE_TAC[S2N_SWR_CONTAINED_REFL]);;

let S2N_SWR_READ_SUBREGION = prove
 (`!(a:int64) m b n s.
     contained (a,m) (b,n) /\ n < 2 EXP 64
     ==> (read (memory :> bytes(b,n)) s DIV 2 EXP (8 * val(word_sub a b))) MOD
         2 EXP (8 * m) =
         read (memory :> bytes(a,m)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; EXP; MOD_1; READ_COMPONENT_COMPOSE;
                    READ_BYTES_TRIVIAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REWRITE_TAC[WORD_VAL; WORD_RULE `word_add b (word_sub a b):int64 = a`] THEN
  SUBGOAL_THEN `MIN (n - val(word_sub (a:int64) b)) m = m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_SOCKET_WRITE_VIEW_GCC13_O2 = prove
 (`!(g:int32->num->A) io iol ctx ks ksl s.
     contained (ctx,4) (io,iol) /\ contained (ks,ksl) (io,iol) /\
     iol < 2 EXP 64
     ==> g (word((read (memory :> bytes(io,iol)) s DIV
                  2 EXP (8 * val(word_sub ctx io))) MOD 2 EXP 32))
           ((read (memory :> bytes(io,iol)) s DIV
             2 EXP (8 * val(word_sub ks io))) MOD 2 EXP (8 * ksl)) =
         g (read (memory :> bytes32 ctx) s)
           (read (memory :> bytes(ks,ksl)) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP 32 = 2 EXP (8 * 4)` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_SWR_READ_SUBREGION] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[VAL_READ_WBYTES; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The send contract, with the tactics of s2n_socket_read_proof.ml.          *)
(* ------------------------------------------------------------------------- *)

let S2N_SWR_IN_TAC b n =
  MATCH_MP_TAC S2N_SWR_SUB THEN MAP_EVERY EXISTS_TAC [b; n] THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; NONOVERLAPPING_TAC];;

let S2N_SWR_PRE_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th
    (ASSUME `read (memory :> bytes(ea:int64,el)) s = ev`))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[];;

let S2N_SWR_STACK_TAC =
  SUBGOAL_THEN
   `word_sub stackpointer (word 16):int64 =
    word_add (word_sub stackpointer (word 256)) (word 240)`
  SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC];;

let S2N_SWR_SUBSUMED_ASSIGNS_TAC =
  SUBSUMED_ASSIGNS_TAC ORELSE
  (CONV_TAC(BINOP_CONV(RAND_CONV COMPONENT_CANON_CONV)) THEN
   REPEAT(MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS) THEN
   GEN_REWRITE_TAC (BINOP_CONV o TRY_CONV)
    [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
     ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
   MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
   REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM MATCH_ACCEPT_TAC);;

let S2N_SWR_SUBSUMED_TAC =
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
    S2N_SWR_SUBSUMED_ASSIGNS_TAC) gl in
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_SWR_STACK_TAC THEN
  CONV_TAC(BINOP_CONV MAYCHANGE_CANON_CONV) THEN
  TRY(MATCH_MP_TAC lemma_start THEN CONJ_TAC THENL
       [MAYCHANGE_IDEMPOT_TAC THEN NO_TAC; CONJ_TAC] THEN
      REPEAT(MATCH_MP_TAC lemma_step THEN CONJ_TAC) THEN
      DISCH_THEN(K ALL_TAC)) THEN
  tac;;

let S2N_SWR_POST_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN BETA_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `st:num`)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  TRY(DISJ1_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) THEN
  ASM_REWRITE_TAC[];;

let S2N_SWR_CASE_TAC =
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [S2N_SWR_PRE_TAC; S2N_SWR_SUBSUMED_TAC; S2N_SWR_POST_TAC];;

let S2N_SOCKET_WRITE_SEND_CONTRACT_GCC13_O2 = prove
 (`!pc tga tlsb ea el ev eloc errf wrf ctx io iol ks ksl outp intr
    (outp':num->byte list) (intr':num->num).
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     s2n_socket_write_write_contract wrf eloc ea el ev ks ksl outp intr /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_write))) s = wrf /\
              read (memory :> bytes64(word(pc + got_errno_location))) s =
              errf) /\
     contained (word(pc + got_write),8) (ea,el) /\
     contained (word(pc + got_errno_location),8) (ea,el) /\
     ~(ctx = word 0) /\
     contained (ctx,s2n_socket_write_io_context_size) (io,iol) /\
     contained (ks,ksl) (io,iol) /\
     nonoverlapping (ctx,s2n_socket_write_io_context_size) (ks,ksl) /\
     (!s. outp' (read (memory :> bytes(io,iol)) s) =
          outp (read (memory :> bytes32 ctx) s)
               (read (memory :> bytes(ks,ksl)) s)) /\
     (!s. intr' (read (memory :> bytes(io,iol)) s) =
          intr (read (memory :> bytes32 ctx) s)
               (read (memory :> bytes(ks,ksl)) s))
     ==> s2n_connection_send_stuffer_send_contract_gcc13_O2
          (word(pc + s2n_socket_write)) 256 pc tga tlsb ea el ev eloc ctx
          io iol outp' intr'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_connection_send_stuffer_send_contract_gcc13_O2; ALL] THEN
  MAP_EVERY X_GEN_TAC [`buf:int64`; `len:int32`; `data:byte list`;
    `st:num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  STRIP_TAC THEN
  (* The disjointness of the GOT slots, the context and (ks,ksl) *)
  SUBGOAL_THEN
   `nonoverlapping (word(pc + got_write):int64,8)
                   (word_sub stackpointer (word 256),256) /\
    nonoverlapping (word(pc + got_errno_location):int64,8)
                   (word_sub stackpointer (word 256),256) /\
    nonoverlapping (word(pc + got_errno_location):int64,8)
                   (tlsb:int64,libs2n_tls_size)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_SWR_IN_TAC `ea:int64` `el:num`; ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (ks:int64,ksl))
     [word_sub stackpointer (word 256),256; tlsb,libs2n_tls_size; eloc,4;
      word pc,libs2n_size; ea,el; buf,val(len:int32)] /\
    ALL (nonoverlapping (ctx:int64,s2n_socket_write_io_context_size))
     [word pc,libs2n_size; word_sub stackpointer (word 256),256;
      tlsb,libs2n_tls_size; eloc,4]`
  MP_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    S2N_SWR_IN_TAC `io:int64` `iol:num`;
    REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  (* The theorem, with the file descriptor and the state *)
  GHOST_INTRO_TAC `fd:int32` `read (memory :> bytes32 ctx)` THEN
  GHOST_INTRO_TAC `kst:num` `read (memory :> bytes(ks,ksl))` THEN
  MP_TAC(SPECL [`ctx:int64`; `buf:int64`; `len:int32`; `fd:int32`;
    `data:byte list`; `word 0:int32`; `kst:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `errf:int64`; `wrf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `ks:int64`; `ksl:num`;
    `outp:int32->num->byte list`; `intr:int32->num->num`]
   S2N_SOCKET_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  (* The cases of the frame *)
  REWRITE_TAC[ASSUME `~(ctx:int64 = word 0)`] THEN
  ASM_CASES_TAC `buf:int64 = word 0` THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [S2N_SWR_CASE_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `bit 31 (fd:int32)` THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
  S2N_SWR_CASE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The send contract with the output and the measure of the callback given   *)
(* by the views of S2N_SOCKET_WRITE_VIEW_GCC13_O2.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_SWR_CONTAINED_TRANS = prove
 (`!(a:int64) m b n c k.
     contained (a,m) (b,n) /\ contained (b,n) (c,k)
     ==> contained (a,m) (c,k)`,
  REWRITE_TAC[contained] THEN MESON_TAC[CONTAINED_MODULO_TRANS]);;

let S2N_SOCKET_WRITE_SEND_CONTRACT_VIEW_GCC13_O2 = prove
 (`!pc tga tlsb ea el ev eloc errf wrf ctx io iol ks ksl
    (outp:int32->num->byte list) (intr:int32->num->num).
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     s2n_socket_write_write_contract wrf eloc ea el ev ks ksl outp intr /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_write))) s = wrf /\
              read (memory :> bytes64(word(pc + got_errno_location))) s =
              errf) /\
     contained (word(pc + got_write),8) (ea,el) /\
     contained (word(pc + got_errno_location),8) (ea,el) /\
     ~(ctx = word 0) /\ iol < 2 EXP 64 /\
     contained (ctx,s2n_socket_write_io_context_size) (io,iol) /\
     contained (ks,ksl) (io,iol) /\
     nonoverlapping (ctx,s2n_socket_write_io_context_size) (ks,ksl)
     ==> s2n_connection_send_stuffer_send_contract_gcc13_O2
          (word(pc + s2n_socket_write)) 256 pc tga tlsb ea el ev eloc ctx
          io iol
          (\st. outp (word((st DIV 2 EXP (8 * val(word_sub ctx io))) MOD
                           2 EXP 32))
                     ((st DIV 2 EXP (8 * val(word_sub ks io))) MOD
                      2 EXP (8 * ksl)))
          (\st. intr (word((st DIV 2 EXP (8 * val(word_sub ctx io))) MOD
                           2 EXP 32))
                     ((st DIV 2 EXP (8 * val(word_sub ks io))) MOD
                      2 EXP (8 * ksl)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_SOCKET_WRITE_SEND_CONTRACT_GCC13_O2 THEN
  MAP_EVERY EXISTS_TAC
   [`errf:int64`; `wrf:int64`; `ks:int64`; `ksl:num`;
    `outp:int32->num->byte list`; `intr:int32->num->num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `contained (ctx:int64,4) (io,iol)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SWR_CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC
     [`ctx:int64`; `s2n_socket_write_io_context_size:num`] THEN
    ASM_REWRITE_TAC[contained] THEN CONTAINED_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC S2N_SOCKET_WRITE_VIEW_GCC13_O2 THEN
  ASM_REWRITE_TAC[]);;
