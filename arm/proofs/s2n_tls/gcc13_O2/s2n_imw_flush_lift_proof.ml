(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE FLUSH OF THE WRITE ITERATION OF s2n_negotiate_impl: the lift          *)
(* S2N_IMW_FLUSH of s2n_negotiate_impl_write_spec.ml (the call of s2n_flush  *)
(* on the output stuffer of the connection, in the fair form of              *)
(* s2n_iow_flush_fair_spec.ml).                                              *)
(*                                                                           *)
(* The callee sends the bytes pending in the stuffer out (those between its  *)
(* cursors, p = tls_g_out of the ghost state, by s2n_srv_out) through the    *)
(* send callback and rewinds the cursors: the result is 0, *blocked is 0 and *)
(* the bytes sent are the whole wire of the ghost state; or it fails with    *)
(* some m of the bytes sent, the read cursor advanced by m, the code         *)
(* S2N_ERR_IO_BLOCKED if errno is 11 (the callback is not fair) and          *)
(* S2N_ERR_IO otherwise. The lift takes the callee theorem                   *)
(* S2N_IWF_FLUSH_FAIR_WB (the fair statement with the counter after a        *)
(* failure, s2n_imw_flush_lift_spec.ml) at the connection, with the ghosts   *)
(* read at the entry (the flags word, the fields of out, the counter         *)
(* wire_bytes_out, the state of the callbacks).                              *)
(*                                                                           *)
(*  - The antecedent: the aligned stack of the call with the window of the   *)
(*    callee inside that of the statement (S2N_HSL_STACK_SUB), the contracts *)
(*    of the environment, and the disjointness of the stack, the thread-     *)
(*    local block, the connection, the buffer of out (a live block, or       *)
(*    empty), the region of the callbacks, errno and *blocked from the       *)
(*    image, the data and the first page: from the environment and the       *)
(*    allocator model (the facts of the live blocks and S2N_IWF_OB_NOV).     *)
(*                                                                           *)
(*  - The postcondition: the invariant of the drivers is in parts            *)
(*    (S2N_IWF_INV_SPLIT). The rest (s2n_iwf_rest) does not read what the    *)
(*    call writes: it holds again by S2N_IWF_BLIND at the state after the    *)
(*    call (the agreement outside the footprint comes from the frame of the  *)
(*    callee, S2N_IWF_AGREE). The parts that read the cursors, the counter   *)
(*    and the callbacks region are shown at the new ghost state by two       *)
(*    lemmas, S2N_IWF_KEEP_SUCC (the whole wire sent) and S2N_IWF_KEEP_PART  *)
(*    (m bytes sent: the cursor of out and the counter move by m, the bytes  *)
(*    pending are those after the first m).                                  *)
(*                                                                           *)
(*  - The outcomes of the failure are the blocked outcome (errno 11: the     *)
(*    callback is not fair; the state s2n_srv_int2 after the call from the   *)
(*    rest and the keep part, S2N_IWF_BLOCKED_OF, which uses that the        *)
(*    handshake is not complete) and the failed outcome; the steps of the    *)
(*    abstract machine are S2N_IWF_PARTIAL_STEPS. With nothing in flight     *)
(*    everything was sent, so a failed flush has a message in flight.        *)
(*                                                                           *)
(* The hypotheses left are the callee statement S2N_IWF_FLUSH_FAIR_WB and    *)
(* the blindness lemma S2N_IWF_BLIND (both assumed in                        *)
(* s2n_imw_flush_lift_spec.ml).                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_flush_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ccs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;


(* ---- pure lemmas: the bytes sent and pending ---------------------------- *)

(* a substring test, used to find assumptions by their printed form *)
let iwf_contains_sub (s:string) (p:string) =
  let n = String.length s and m = String.length p in
  let rec go i = if i + m > n then false
                 else if String.sub s i m = p then true else go (i+1) in
  m = 0 || go 0;;

(* pure lemmas about the bytes sent and pending *)
let S2N_IWF_SUB_LIST_APR = prove
 (`!(S0:A list) out m k.
     SUB_LIST(LENGTH S0 + m,k) (APPEND S0 out) = SUB_LIST(m,k) out`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; LENGTH; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_IWF_SUB_LIST_AP0 = prove
 (`!(S0:A list) out k.
     SUB_LIST(LENGTH S0,k) (APPEND S0 out) = SUB_LIST(0,k) out`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`S0:A list`; `out:A list`; `0`; `k:num`] S2N_IWF_SUB_LIST_APR)
    THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let S2N_IWF_WIRE_SPLIT = prove
 (`!P cfg g. tls_inv_abs P cfg g
             ==> APPEND (tls_g_S g) (tls_g_out P g) = tls_g_wire P g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMW_S_PREFIX_WIRE) THEN
  REWRITE_TAC[tls_is_prefix; tls_g_out] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:byte list` (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[LENGTH_APPEND; ADD_SUB2; S2N_IWF_SUB_LIST_AP0;
    SUB_LIST_LENGTH]);;

let S2N_IWF_OUT_FULL = prove
 (`!P g. tls_g_out P (s2n_imw_with_S g (tls_g_wire P g)) = []`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_g_out; S2N_IMW_WITH_S_FIELDS; S2N_IMW_WIRE_WITH_S;
              SUB_REFL; SUB_LIST_CLAUSES]);;

let S2N_IWF_OUT_PARTIAL = prove
 (`!P g (out:byte list) m.
     APPEND (tls_g_S g) out = tls_g_wire P g /\ m <= LENGTH out
     ==> tls_g_out P (s2n_imw_with_S g
            (APPEND (tls_g_S g) (SUB_LIST(0,m) out))) =
         SUB_LIST(m,LENGTH out - m) out`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_g_out; S2N_IMW_WITH_S_FIELDS; S2N_IMW_WIRE_WITH_S] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th))) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
  SUBGOAL_THEN `MIN m (LENGTH(out:byte list)) = m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(LENGTH(tls_g_S g) + LENGTH(out:byte list)) -
                (LENGTH(tls_g_S g) + m) = LENGTH out - m` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_IWF_SUB_LIST_APR]);;

let S2N_IWF_BYTELIST_TAIL = prove
 (`!(a:int64) (l:byte list) m (s:armstate).
     read (memory :> bytelist(a,LENGTH l)) s = l /\ m <= LENGTH l
     ==> read (memory :> bytelist(word_add a (word m),LENGTH l - m)) s =
         SUB_LIST(m,LENGTH l - m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:byte list`; `m:num`] SUB_LIST_TOPSPLIT) THEN
  ABBREV_TAC `l1 = SUB_LIST(0,m) (l:byte list)` THEN
  ABBREV_TAC `l2 = SUB_LIST(m,LENGTH (l:byte list) - m) l` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(l1:byte list) = m` ASSUME_TAC THENL
   [EXPAND_TAC "l1" THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(l2:byte list) = LENGTH(l:byte list) - m` ASSUME_TAC
    THENL
   [EXPAND_TAC "l2" THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (bytelist(a:int64,LENGTH(APPEND l1 l2))) ((read memory
    s):int64->byte) =
                APPEND l1 l2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> try has_const_named "bytelist"
      (concl th) with _ -> false)) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[read_bytelist_append]) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IWF_REST_WITH_S = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
    (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx
    (live:H->(int64#num)list) (h:H) g S0 (s:armstate).
     s2n_iwf_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx live h (s2n_imw_with_S g S0) s <=>
     s2n_iwf_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_iwf_rest; s2n_iwf_misc; s2n_int_noprot; s2n_srv_io_ro;
              tls_g_hb; S2N_IMW_WITH_S_FIELDS]);;

let S2N_IWF_PARTIAL_STEPS = prove
 (`!P cfg fr fw g (out:byte list) m.
     tls_inv_abs P cfg g /\ APPEND (tls_g_S g) out = tls_g_wire P g /\
     m < LENGTH out
     ==> tls_step P cfg fr fw g
           (s2n_imw_with_S g (APPEND (tls_g_S g) (SUB_LIST(0,m) out)))
           OcFailed /\
         (~fw ==> tls_step P cfg fr fw g
           (s2n_imw_with_S g (APPEND (tls_g_S g) (SUB_LIST(0,m) out)))
           OcBlockedWrite) /\
         (tls_head_ok P cfg g
          ==> tls_head_ok P cfg
           (s2n_imw_with_S g (APPEND (tls_g_S g) (SUB_LIST(0,m) out))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tls_is_prefix (tls_g_S g) (APPEND (tls_g_S g) (SUB_LIST(0,m) (out:byte
     list)))`
   ASSUME_TAC THENL
   [REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `SUB_LIST(0,m) (out:byte list)`
     THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tls_is_prefix (APPEND (tls_g_S g) (SUB_LIST(0,m) (out:byte list)))
                  (tls_g_wire P g)` ASSUME_TAC THENL
   [REWRITE_TAC[tls_is_prefix] THEN
    EXISTS_TAC `SUB_LIST(m,LENGTH (out:byte list) - m) out` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `tls_g_wire P g`)) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC] THEN AP_TERM_TAC THEN
    REWRITE_TAC[SUB_LIST_TOPSPLIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(APPEND (tls_g_S g) (SUB_LIST(0,m) (out:byte list)) = tls_g_wire P g)`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `tls_g_wire
     P g`
                  then SUBST1_TAC(SYM th) else NO_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
    UNDISCH_TAC `m < LENGTH (out:byte list)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMW_STEP_FAILED_S THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC S2N_IMW_STEP_BLOCKED_S THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC S2N_IMW_HEAD_OK_WITH_S THEN
      ASM_REWRITE_TAC[]]);;


(* ---- pure lemmas: the environment, the regions and the frame ------------ *)

let S2N_IWF_ENV_GOT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes64(word(pc + got_errno_location))) s =
         imp "__errno_location" /\
         read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
              s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xff9f8; 0xffd30]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

let S2N_IWF_PAIRWISE_HD = prove
 (`!(a:int64#num) l. PAIRWISE nonoverlapping (CONS a l)
                     ==> ALL (nonoverlapping a) l`,
  REWRITE_TAC[PAIRWISE] THEN MESON_TAC[]);;

let S2N_IWF_OB_NOV = prove
 (`!(b:int64#num) (X:int64#num) regions.
     (SND b = 0 \/ EX (contained b) regions) /\ ALL (nonoverlapping X) regions
     ==> nonoverlapping b X`,
  REWRITE_TAC[FORALL_PAIR_THM; SND] THEN
  MAP_EVERY X_GEN_TAC [`ya:int64`; `yn:num`; `xa:int64`; `xn:num`;
                       `regions:(int64#num)list`] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

let S2N_IWF_AGREE = prove
 (`!(sp:int64) (tlsb:int64) (blocked:int64) (io:int64) iol (eloc:int64)
    (conn:int64) sk n cbw (s:armstate) s'.
     128 + cbw <= sk + n /\ sk + n < 2 EXP 64 /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r)
        [word_sub sp (word(128 + cbw)),128 + cbw; tlsb,36; blocked,4;
         conn,4; word_add conn (word 1776),8; word_add conn (word 2104),8;
         io,iol; eloc,4])) s s'
     ==> !a. ALL (nonoverlapping (a,1))
              [word_sub sp (word(sk + n)),sk + n; tlsb,36; blocked,4;
               eloc,4; io,iol; conn,4; word_add conn (word 1776),8;
               word_add conn (word 2104),8]
             ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const_named "ALL" (concl th)))
    THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (a:int64,1)
                  (word_sub (sp:int64) (word(128 + cbw)),128 + cbw)`
   ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_sub (sp:int64) (word(sk + n)),sk + n)` THEN CONJ_TAC
      THENL
     [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN ASM_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`[word_sub (sp:int64) (word(128 + cbw)),128 + cbw;
                   tlsb:int64,36; blocked:int64,4; conn:int64,4;
                   word_add conn (word 1776),8;
                   word_add conn (word 2104),8; io:int64,iol; eloc:int64,4]`;
                 `a:int64`; `s:armstate`; `s':armstate`]
                (CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_IWF_READ_BYTES16 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_IWF_FRAME_KEEP16 = prove
 (`!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,2)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_FRAME_BYTES) THEN
  REWRITE_TAC[S2N_IWF_READ_BYTES16] THEN DISCH_THEN SUBST1_TAC THEN
  REFL_TAC);;

let S2N_IWF_BYTELIST_READ = prove
 (`!(a:int64) n (m:int64->byte).
     read (bytelist(a,n)) m = bytelist_of_num n (read (bytes(a,n)) m)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; read; through; FST]);;

let S2N_IWF_BYTELIST_KEEP = prove
 (`!(a:int64) n (s:armstate) s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_IWF_BYTELIST_READ] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_IWF_NE_1132 = prove
 (`~(word 11:int32 = word 32)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_IWF_NE_ERR = prove
 (`~(word 67108864:int32 = word 201326592)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_IWF_BUF_NOV = prove
 (`!(buf:int64#num) (ob:int64#num) (X:int64#num).
     contained buf ob /\ nonoverlapping ob X ==> nonoverlapping buf X`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `ob:int64#num` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC);;


(* ---- the keep part of the invariant after the flush --------------------- *)

let S2N_IWF_VAL_ADD2 = prove
 (`!(a:int64) k S0. val a = S0 MOD 2 EXP 64
                    ==> val(word_add a (word k)) = (S0 + k) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MOD_ADD_MOD] THEN REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[MOD_ADD_MOD]);;

let S2N_IWF_KEEP_SUCC_STMT =
 `!pc P cfg conn io iol inpf outpf (live:H->(int64#num)list) (h:H) g
   (s:armstate) s'.
   tls_inv_abs P cfg g /\
   s2n_iwf_keep pc P conn io iol inpf outpf live h g s /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s)) (tls_g_out P g) /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = word 0 /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' =
   read (memory :> bytes32 (word_add conn (word 1784))) s /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s)
            (word (LENGTH (tls_g_out P g))) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' =
   read (memory :> bytes64 (word_add conn (word 1752))) s /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' =
   read (memory :> bytes32 (word_add conn (word 1760))) s /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' =
   read (memory :> bytes32 (word_add conn (word 1764))) s /\
   read (memory :> bytes8 (word_add conn (word 1768))) s' =
   read (memory :> bytes8 (word_add conn (word 1768))) s /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' =
   read (memory :> bytes8 (word_add conn (word 1788))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s
   ==> s2n_iwf_keep pc P conn io iol inpf outpf live h
         (s2n_imw_flushed P g) s'`;;

let S2N_IWF_KEEP_SUCC = prove(S2N_IWF_KEEP_SUCC_STMT,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IWF_WIRE_SPLIT) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_iwf_keep" th then MP_TAC th
                          else NO_TAC) THEN
  REWRITE_TAC[s2n_iwf_keep; s2n_srv_out; s2n_iwf_wbo; s2n_iwf_outk;
              s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_imw_flushed; s2n_iwf_keep; s2n_srv_out; s2n_iwf_wbo;
              s2n_iwf_outk; s2n_int_stuffer; LET_DEF; LET_END_DEF;
              S2N_IMW_WITH_S_FIELDS; S2N_IWF_OUT_FULL] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  SUBGOAL_THEN
   `val(word_add (read (memory :> bytes64
          (word_add (conn:int64) (word 2104))) s)
          (word (LENGTH (tls_g_out P g)))) =
    (LENGTH (tls_g_S g) + LENGTH (tls_g_out P g)) MOD 2 EXP 64` ASSUME_TAC
      THENL
   [MATCH_MP_TAC S2N_IWF_VAL_ADD2 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1752))) s = word 0
    ==> tls_g_out P g = []` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `read (memory :> bytes64
          (word_add (conn:int64) (word 1752))) s = word 0` &&
        (try is_conj(rand(concl th)) with _ -> false) then
        MP_TAC(MP th (ASSUME `read (memory :> bytes64
          (word_add (conn:int64) (word 1752))) s = word 0`))
        else NO_TAC) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if (try has_const_named "bytelist" (concl th)
                                with _ -> false) then MP_TAC th
                            else NO_TAC) THEN
    ASM_REWRITE_TAC[SUB_REFL; S2N_HSL_BYTELIST_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `APPEND (tls_g_S g) (tls_g_out P g) = tls_g_wire P g` then
      (RULE_ASSUM_TAC(REWRITE_RULE[SYM th]) THEN REWRITE_TAC[SYM th])
    else NO_TAC) THEN
  ASM_REWRITE_TAC[S2N_HSL_BYTELIST_0; SUB_REFL; VAL_WORD_0; LE_REFL;
                  LENGTH_APPEND; LE_0] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
         (try has_const_named "bit" (lhand(concl th)) with _ -> false)
         then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
    REWRITE_TAC[];
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `read (memory :> bytes64
          (word_add (conn:int64) (word 1752))) s = word 0` &&
        (try is_conj(rand(concl th)) with _ -> false) then
        MP_TAC(MP th (ASSUME `read (memory :> bytes64
          (word_add (conn:int64) (word 1752))) s = word 0`))
        else NO_TAC) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `read (memory :> bytes64
          (word_add (conn:int64) (word 1752))) s = word 0` &&
        rand(concl th) = `tls_g_out P g = []` then
        MP_TAC(MP th (ASSUME `read (memory :> bytes64
          (word_add (conn:int64) (word 1752))) s = word 0`))
        else NO_TAC) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[APPEND]]);;

let S2N_IWF_KEEP_PART_STMT =
 `!pc P cfg conn io iol inpf outpf (live:H->(int64#num)list) (h:H) g
   (s:armstate) s' m (odata:int64) (orc:int32) (owc:int32).
   tls_inv_abs P cfg g /\ m < LENGTH (tls_g_out P g) /\
   s2n_iwf_keep pc P conn io iol inpf outpf live h g s /\
   read (memory :> bytes64 (word_add conn (word 1752))) s = odata /\
   read (memory :> bytes32 (word_add conn (word 1776))) s = orc /\
   read (memory :> bytes32 (word_add conn (word 1780))) s = owc /\
   inpf (read (memory :> bytes(io,iol)) s') =
   inpf (read (memory :> bytes(io,iol)) s) /\
   outpf (read (memory :> bytes(io,iol)) s') =
   APPEND (outpf (read (memory :> bytes(io,iol)) s))
          (SUB_LIST(0,m) (tls_g_out P g)) /\
   read (memory :> bytes32 (word_add conn (word 1776))) s' =
   word (val orc + m) /\
   read (memory :> bytes32 (word_add conn (word 1780))) s' = owc /\
   read (memory :> bytes32 (word_add conn (word 1784))) s' =
   read (memory :> bytes32 (word_add conn (word 1784))) s /\
   read (memory :> bytes64 (word_add conn (word 2104))) s' =
   word_add (read (memory :> bytes64 (word_add conn (word 2104))) s)
            (word m) /\
   read (memory :> bytes64 (word_add conn (word 1752))) s' = odata /\
   read (memory :> bytes32 (word_add conn (word 1760))) s' =
   read (memory :> bytes32 (word_add conn (word 1760))) s /\
   read (memory :> bytes32 (word_add conn (word 1764))) s' =
   read (memory :> bytes32 (word_add conn (word 1764))) s /\
   read (memory :> bytes8 (word_add conn (word 1768))) s' =
   read (memory :> bytes8 (word_add conn (word 1768))) s /\
   read (memory :> bytes8 (word_add conn (word 1788))) s' =
   read (memory :> bytes8 (word_add conn (word 1788))) s /\
   read (memory :> bytes16 (word_add conn (word 2064))) s' =
   read (memory :> bytes16 (word_add conn (word 2064))) s /\
   read (memory :> bytelist(word_add odata (word (val orc)),
                            val owc - val orc)) s' =
   read (memory :> bytelist(word_add odata (word (val orc)),
                            val owc - val orc)) s
   ==> s2n_iwf_keep pc P conn io iol inpf outpf live h
         (s2n_imw_with_S g (APPEND (tls_g_S g)
                              (SUB_LIST(0,m) (tls_g_out P g)))) s'`;;

let S2N_IWF_KEEP_PART = prove(S2N_IWF_KEEP_PART_STMT,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IWF_WIRE_SPLIT) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_iwf_keep" th then MP_TAC th
                          else NO_TAC) THEN
  REWRITE_TAC[s2n_iwf_keep; s2n_srv_out; s2n_iwf_wbo; s2n_iwf_outk;
              s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_iwf_keep; s2n_srv_out; s2n_iwf_wbo; s2n_iwf_outk;
              s2n_int_stuffer; LET_DEF; LET_END_DEF; S2N_IMW_WITH_S_FIELDS]
                THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  (* the facts of the entry state in terms of the ghosts *)
  W(fun (asl,_) ->
    let eqs = filter (fun th -> let c = concl th in is_eq c && is_var(rand c)
      &&
                mem (fst(dest_var(rand c))) ["odata";"orc";"owc"])
                (map snd asl) in
    RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(rand(concl th))
                             then th else REWRITE_RULE eqs th)) THEN
  SUBGOAL_THEN `LENGTH (tls_g_out P g) = val(owc:int32) - val(orc:int32)`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (odata:int64) (word (val(orc:int32)))`;
                  `val(owc:int32) - val(orc:int32)`; `s:armstate`]
           S2N_HSL_LENGTH_BYTELIST) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(orc:int32) + m < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `owc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `m < LENGTH (tls_g_out P g)` THEN
    UNDISCH_TAC `LENGTH (tls_g_out P g) = val(owc:int32) - val(orc:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word (val(orc:int32) + m):int32) = val orc + m`
   ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add (odata:int64) (word (val(orc:int32) +
     m)),
                             val(owc:int32) - (val orc + m))) s' =
    SUB_LIST(m,LENGTH (tls_g_out P g) - m) (tls_g_out P g)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (odata:int64) (word (val(orc:int32)))`;
                  `tls_g_out P g`; `m:num`; `s':armstate`]
                 S2N_IWF_BYTELIST_TAIL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th ->
          if (try has_const_named "bytelist" (concl th) with _ -> false) &&
             is_eq(concl th) && rand(concl th) = `tls_g_out P g` &&
             not (iwf_contains_sub (string_of_term (lhand(concl th))) "s'")
          then ACCEPT_TAC th else NO_TAC) THEN NO_TAC;
        UNDISCH_TAC `m < LENGTH (tls_g_out P g)` THEN ARITH_TAC];
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      SUBGOAL_THEN `val(owc:int32) - (val(orc:int32) + m) =
                    LENGTH (tls_g_out P g) - m` SUBST1_TAC THENL
       [UNDISCH_TAC `LENGTH (tls_g_out P g) = val(owc:int32) - val(orc:int32)`
        THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add (read (memory :> bytes64
          (word_add (conn:int64) (word 2104))) s) (word m)) =
    (LENGTH (tls_g_S g) + m) MOD 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IWF_VAL_ADD2 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `tls_g_out P (s2n_imw_with_S g (APPEND (tls_g_S g)
       (SUB_LIST(0,m) (tls_g_out P g)))) =
    SUB_LIST(m,LENGTH (tls_g_out P g) - m) (tls_g_out P g)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IWF_OUT_PARTIAL THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `m < LENGTH (tls_g_out P g)` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `odata:int64 = word 0 ==> tls_g_out P g = []` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `odata:int64 = word 0` &&
        (try is_conj(rand(concl th)) with _ -> false) then
        MP_TAC(MP th (ASSUME `odata:int64 = word 0`)) else NO_TAC) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if (try has_const_named "bytelist" (concl th) with _ -> false) &&
         is_eq(concl th) && rand(concl th) = `tls_g_out P g` &&
         not (iwf_contains_sub (string_of_term (lhand(concl th))) "s'")
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[SUB_REFL; S2N_HSL_BYTELIST_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0; S2N_HSL_BYTELIST_0]
    THEN
  SUBGOAL_THEN `val(orc:int32) + m <= val(owc:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `m < LENGTH (tls_g_out P g)` THEN
    UNDISCH_TAC `LENGTH (tls_g_out P g) = val(owc:int32) - val(orc:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
         (try has_const_named "bit" (lhand(concl th)) with _ -> false) &&
         (try has_const_named "MEM" (rand(concl th)) with _ -> false)
         then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
    REWRITE_TAC[];
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `F` (fun th -> CONTR_TAC th) THEN
    UNDISCH_TAC `val(orc:int32) + m <= val(owc:int32)` THEN
    UNDISCH_TAC `~(m <= val(owc:int32) - val(orc:int32))` THEN ARITH_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `odata:int64 = word 0` &&
        (try is_conj(rand(concl th)) with _ -> false) then
        MP_TAC(MP th (ASSUME `odata:int64 = word 0`)) else NO_TAC) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `F` (fun th -> CONTR_TAC th) THEN
    UNDISCH_TAC `m < LENGTH (tls_g_out P g)` THEN
    UNDISCH_TAC `LENGTH (tls_g_out P g) = val(owc:int32) - val(orc:int32)` THEN
    UNDISCH_TAC `val(owc:int32) = 0` THEN ARITH_TAC]);;

let S2N_IWF_BLOCKED_OF = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
    (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx io iol
    inpf outpf (live:H->(int64#num)list) (h:H) g (s:armstate).
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) /\
     s2n_iwf_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx live h g s /\
     s2n_iwf_keep pc P conn io iol inpf outpf live h g s
     ==> s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx
           cfg (tls_g_tr g) (tls_g_rest g) s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h
           g s /\
         s2n_srv_heap conn live h s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_iwf_rest" th then MP_TAC th
                          else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_iwf_keep" th then MP_TAC th
                          else NO_TAC) THEN
  REWRITE_TAC[s2n_iwf_rest; s2n_iwf_keep; s2n_srv_int2; s2n_srv_int_core;
              S2N_IWF_MISC_SPLIT; S2N_IWF_BUFS_SPLIT; S2N_IWF_OUT_SPLIT;
              s2n_drv_secrets] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;


(* ---- the callee theorem at the connection and the ghosts ---------------- *)

let S2N_IWF_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
    THEN
  S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `cfl:int32` `read (memory :> bytes32 conn)` THEN
  GHOST_INTRO_TAC `odata:int64`
   `read (memory :> bytes64 (word_add conn (word 1752)))` THEN
  GHOST_INTRO_TAC `osize:int32`
   `read (memory :> bytes32 (word_add conn (word 1760)))` THEN
  GHOST_INTRO_TAC `orc:int32`
   `read (memory :> bytes32 (word_add conn (word 1776)))` THEN
  GHOST_INTRO_TAC `owc:int32`
   `read (memory :> bytes32 (word_add conn (word 1780)))` THEN
  GHOST_INTRO_TAC `ohwm:int32`
   `read (memory :> bytes32 (word_add conn (word 1784)))` THEN
  GHOST_INTRO_TAC `wbo:int64`
   `read (memory :> bytes64 (word_add conn (word 2104)))` THEN
  GHOST_INTRO_TAC `st:num` `read (memory :> bytes(io,iol))`;;

let s2n_iwf_thm0 =
  SPECL [`conn:int64`; `blocked:int64`; `cfl:int32`; `odata:int64`;
         `osize:int32`; `orc:int32`; `owc:int32`; `ohwm:int32`;
         `tls_g_out (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) g`;
           `wbo:int64`; `sendf:int64`; `sctx:int64`; `st:num`;
         `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
         `imp "__tls_get_addr":int64`; `imp "__errno_location":int64`;
         `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
         `io:int64`; `iol:num`; `outpf:num->byte list`; `intr:num->num`;
         `inpf:num->byte list`; `fair_w:bool`; `cbw:num`]
        S2N_IWF_FLUSH_FAIR_WB;;

let s2n_iwf_thm =
  REWRITE_RULE[ASSUME `~(conn:int64 = word 0)`;
               ASSUME `~(blocked:int64 = word 0)`] s2n_iwf_thm0;;


(* ---- the antecedent of the callee --------------------------------------- *)

(* helpers *)
let iwf_pick (p:term->bool) th = find (fun t -> p (concl t)) (CONJUNCTS th);;

let iwf_ghost_thms asl =
  filter (fun th ->
    let c = concl th in
    is_eq c && is_var(rand c) &&
    mem (fst(dest_var(rand c)))
        ["cfl";"odata";"osize";"orc";"owc";"ohwm";"wbo";"st"] &&
    has_const_named "read" (lhand c)) (map snd asl);;

let iwf_norm =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
  REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];;

(* the invariant in parts at the entry state, with the ghosts *)
let S2N_IWF_PRE_FACTS_TAC =
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_drv_inv" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[S2N_IWF_INV_SPLIT] th) else NO_TAC) THEN
  W(fun (asl,_) ->
    let gh = iwf_ghost_thms asl in
    FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_iwf_keep" th then
      STRIP_ASSUME_TAC(REWRITE_RULE gh (iwf_norm (REWRITE_RULE[s2n_iwf_keep;
        s2n_srv_out; s2n_iwf_wbo; LET_DEF; LET_END_DEF] th))) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
      STRIP_ASSUME_TAC(REWRITE_RULE gh (iwf_norm (REWRITE_RULE[s2n_int_stuffer;
        LET_DEF; LET_END_DEF] th))) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_iwf_outk" th then
      STRIP_ASSUME_TAC(REWRITE_RULE gh (iwf_norm (REWRITE_RULE[s2n_iwf_outk;
        LET_DEF; LET_END_DEF] th))) else NO_TAC)) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_iwf_rest" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_iwf_rest] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_drv_mem" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_drv_mem] th) else NO_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP S2N_IWF_ENV_GOT th)) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_cb" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_cb] th) else NO_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_cfg_ok") (fun th ->
    ASSUME_TAC(iwf_pick (fun c -> c =
      `read (memory :> bytes8 (word_add conn (word 1858))) s = word 0`)
      (REWRITE_RULE[s2n_cfg_ok; s2n_pol_ecdhe_only; s2n_pol_tls13;
                    LET_DEF; LET_END_DEF] th))) THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_srv_heap" th then
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_heap; LET_DEF; LET_END_DEF] th)
     else NO_TAC);;

(* the out block, the connection block and the nonoverlap facts *)
let S2N_IWF_OB1 =
  SUBGOAL_THEN `~(odata:int64 = word 0)
                ==> MEM (odata,val(osize:int32)) (live (h:H))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        (try has_const_named "bit" (lhand(concl th)) with _ -> false) &&
        (try has_const_named "MEM" (rand(concl th)) with _ -> false)
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC];;

let S2N_IWF_OB2 =
  SUBGOAL_THEN `SND (odata:int64,val(osize:int32)) = 0 \/
                EX (contained (odata:int64,val osize)) regions` ASSUME_TAC
                  THENL
   [ASM_CASES_TAC `odata:int64 = word 0` THENL
     [DISJ1_TAC THEN REWRITE_TAC[SND] THEN
      FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
          lhand(concl th) = `odata:int64 = word 0` then
          ACCEPT_TAC(CONJUNCT1(MP th (ASSUME `odata:int64 = word 0`)))
          else NO_TAC);
      DISJ2_TAC THEN
      FIRST_ASSUM(fun th -> if concl th =
          `~(odata:int64 = word 0) ==> MEM (odata,val(osize:int32)) (live
            (h:H))`
          then ASSUME_TAC(MP th (ASSUME `~(odata:int64 = word 0)`))
          else NO_TAC) THEN
      MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                    `heap_repr:H->armstate->bool`;
                    `live:H->(int64#num)list`;
                    `alloc:H->num->int64#H`; `free:H->int64->H`;
                    `h:H`; `s:armstate`; `odata:int64`; `val(osize:int32)`]
                   S2N_IMW_LIVE_REGION) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

let S2N_IWF_OB3 =
  SUBGOAL_THEN `EX (contained (conn:int64,4280)) regions` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`; `conn:int64`; `4280`]
                 S2N_IMW_LIVE_REGION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_IWF_OB4 =
  SUBGOAL_THEN `nonoverlapping (conn:int64,4280)
    (odata:int64,val(osize:int32))`
   ASSUME_TAC THENL
   [ASM_CASES_TAC `odata:int64 = word 0` THENL
     [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ2_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
          lhand(concl th) = `odata:int64 = word 0` then
          ACCEPT_TAC(CONJUNCT1(MP th (ASSUME `odata:int64 = word 0`)))
          else NO_TAC);
      W(fun (asl,_) ->
        let gh = iwf_ghost_thms asl in
        let ih = snd(find (fun (_,th) -> hsl_is_app "s2n_int_heap" th) asl) in
        let pw = iwf_pick (fun c -> has_const_named "PAIRWISE" c)
                   (REWRITE_RULE[s2n_int_heap] ih) in
        let owned = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                      (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pw) in
        let all = REWRITE_RULE[ALL] (MATCH_MP S2N_IWF_PAIRWISE_HD owned) in
        let pick = iwf_pick (fun c -> iwf_contains_sub (string_of_term c)
          "1788") all in
        MP_TAC(REWRITE_RULE gh pick) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
        REWRITE_TAC[s2n_fp_blk] THEN ASM_REWRITE_TAC[])];
    ALL_TAC];;

let S2N_IWF_OB5 =
  SUBGOAL_THEN `val(odata:int64) + val(osize:int32) <= 2 EXP 64` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th -> if concl th =
        `SND (odata:int64,val(osize:int32)) = 0 \/
         EX (contained (odata:int64,val osize)) regions` then MP_TAC th
        else NO_TAC) THEN
    REWRITE_TAC[SND] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES] THEN MP_TAC(ISPEC `odata:int64` VAL_BOUND)
       THEN
      REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC;
      HSL_NOWRAP_TAC `odata:int64`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(conn:int64) + 4280 <= 2 EXP 64` ASSUME_TAC THENL
   [HSL_NOWRAP_TAC hsl_conn_v; ALL_TAC];;

let S2N_IWF_NOV_FACTS_TAC =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let alls = filter hsl_is_all_nov_regions ths in
    let exc = find (fun th -> concl th =
      `EX (contained (conn:int64,4280)) regions`) ths in
    let ob = find (fun th -> concl th =
      `SND (odata:int64,val(osize:int32)) = 0 \/
       EX (contained (odata:int64,val osize)) regions`) ths in
    MAP_EVERY (fun a ->
      ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ exc a)) THEN
      ASSUME_TAC (MATCH_MP S2N_IWF_OB_NOV (CONJ ob a))) alls);;

let iwf_stack_big = `word_sub (stackpointer:int64) (word(sk + n)),sk + n`;;
let iwf_stack_small = `word_sub (stackpointer:int64) (word(128 + cbw)),128 +
  cbw`;;
let iwf_p0 = `word 0:int64,4096`;;

let S2N_IWF_STACK_FACTS_TAC =
  SUBGOAL_THEN `contained (word_sub (stackpointer:int64) (word(128 + cbw)),128
    + cbw)
                          (word_sub stackpointer (word(sk + n)),sk + n)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [UNDISCH_TAC `128 + cbw <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word 0:int64,1) (word 0:int64,4096)` ASSUME_TAC
    THENL
   [REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    let cont_s = find (fun th -> concl th =
      `contained (word_sub (stackpointer:int64) (word(128 + cbw)),128 + cbw)
                 (word_sub stackpointer (word(sk + n)),sk + n)`) ths in
    let cont_0 = find (fun th -> concl th =
      `contained (word 0:int64,1) (word 0:int64,4096)`) ths in
    let nov = filter (fun th ->
      try fst(dest_const(rator(rator(concl th)))) = "nonoverlapping" with _ ->
        false) ths in
    let big = iwf_stack_big and p0 = iwf_p0 in
    let sym th = ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th in
    let facts = ref [] in
    List.iter (fun th ->
      let a = rand(rator(concl th)) and b = rand(concl th) in
      if a = big && b <> iwf_stack_small then
        facts := MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cont_s (sym th)) ::
          !facts;
      if b = big && a <> iwf_stack_small then
        facts := MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cont_s th) :: !facts;
      if b = p0 && a <> p0 then
        facts := MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cont_0 th) :: !facts;
      if a = p0 && b <> p0 then
        facts := MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cont_0 (sym th)) ::
          !facts) nov;
    MAP_EVERY ASSUME_TAC !facts);;

(* the antecedent of the callee and its precondition *)
let S2N_IWF_NOV_ATOM_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
         NONOVERLAPPING_TAC];;

let S2N_IWF_ANT_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN S2N_IWF_PRE_FACTS_TAC THEN
  S2N_IWF_OB1 THEN S2N_IWF_OB2 THEN S2N_IWF_OB3 THEN S2N_IWF_OB4 THEN
  S2N_IWF_OB5 THEN S2N_IWF_NOV_FACTS_TAC THEN S2N_IWF_STACK_FACTS_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
         UNDISCH_TAC `128 + cbw <= n` THEN ARITH_TAC;
         UNDISCH_TAC `val(owc:int32) <= val(ohwm:int32)` THEN
         UNDISCH_TAC `val(ohwm:int32) <= val(osize:int32)` THEN ARITH_TAC;
         UNDISCH_TAC `256 <= cbw` THEN ARITH_TAC;
         REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
         REPEAT CONJ_TAC THEN S2N_IWF_NOV_ATOM_TAC];;


(* ---- the state after the call ------------------------------------------- *)

(* the footprint of the callee as regions W', and the bytes outside it *)
let iwf_w' =
 `[word_sub (stackpointer:int64) (word(128 + cbw)),128 + cbw;
   tlsb:int64,36; blocked:int64,4; conn:int64,4;
   word_add conn (word 1776),8; word_add conn (word 2104),8;
   io:int64,iol; eloc:int64,4]`;;

let S2N_IWF_KEEP_PROOF kth a =
  MP_TAC(SPECL [iwf_w'; a; `s:armstate`; `s':armstate`] kth) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSL_NOVLIST_TAC;
      FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                            else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let S2N_IWF_ARITH_TAC =
  SUBGOAL_THEN `128 + cbw <= sk + n` ASSUME_TAC THENL
   [UNDISCH_TAC `128 + cbw <= n` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sk + n < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC];;

(* the frame of the callee as the regions W', and the agreement outside the  *)
(* footprint of the blindness lemma                                          *)
let S2N_IWF_FRAME_AGREE_TAC =
  SUBGOAL_THEN
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       [word_sub (stackpointer:int64) (word(128 + cbw)),128 + cbw;
        tlsb:int64,36; blocked:int64,4; conn:int64,4;
        word_add conn (word 1776),8; word_add conn (word 2104),8;
        io:int64,iol; eloc:int64,4])) s s'` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if hsl_is_c_frame th then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `tlsb:int64`; `blocked:int64`;
                `io:int64`; `iol:num`; `eloc:int64`; `conn:int64`; `sk:num`;
                `n:num`; `cbw:num`; `s:armstate`; `s':armstate`]
               S2N_IWF_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC;;

(* the blindness lemma at the entry state, before the invariant is taken     *)
(* apart (the original invariant stays among the assumptions)                *)
let S2N_IWF_BLIND_TAC =
  MP_TAC(s2n_imw_spec S2N_IWF_BLIND ["P",imwP; "s",`s:armstate`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC];;

(* the pieces of the connection lie in live blocks and in the regions *)
let iwf_pieces =
  [`conn:int64,4`; `word_add (conn:int64) (word 1776),8`;
   `word_add (conn:int64) (word 2104),8`];;

let S2N_IWF_PIECES_TAC =
  SUBGOAL_THEN `EX (contained (conn:int64,4280)) ((live:H->(int64#num)list)
    (h:H))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(conn:int64,4280)` THEN
    ASM_REWRITE_TAC[CONTAINED_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (conn:int64,4) (conn,4280)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `0`; `4`; `4280`] S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 1776),8) (conn,4280)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 2104),8) (conn,4280)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun piece ->
    SUBGOAL_THEN
      (mk_comb(mk_comb(`EX:((int64#num)->bool)->(int64#num)list->bool`,
                  mk_comb(`contained:(int64#num)->(int64#num)->bool`, piece)),
                  `(live:H->(int64#num)list) (h:H)`)) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN
      EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
      (mk_comb(mk_comb(`EX:((int64#num)->bool)->(int64#num)list->bool`,
                  mk_comb(`contained:(int64#num)->(int64#num)->bool`, piece)),
                  `regions:(int64#num)list`)) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN
      EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]) iwf_pieces;;

(* heap_repr h s' and the bytes (ea,el) *)
let S2N_IWF_COMMON_TAC =
  SUBGOAL_THEN
   `ALL (\w. ALL (nonoverlapping w) regions \/ EX (contained w)
     ((live:H->(int64#num)list) (h:H)))
        [word_sub (stackpointer:int64) (word(sk + n)),sk + n; tlsb:int64,36;
         blocked:int64,4; eloc:int64,4; io:int64,iol; conn:int64,4;
         word_add conn (word 1776),8; word_add conn (word 2104),8]`
   ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) s'` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
     hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      hsl_with_asm hsl_is_agree (fun ag ->
       hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
                               has_const_named "EX" (concl th) &&
                               has_const_named "contained" (concl th))
        (fun win ->
          ACCEPT_TAC(MATCH_MP S2N_HSL_HEAP_KEEP
            (CONJ am (CONJ hr (CONJ win ag))))))));
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(ea:int64,el)) s' = ev` ASSUME_TAC THENL
   [MP_TAC(SPECL [iwf_w'; `ea:int64`; `el:num`; `s:armstate`;
                  `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [HSL_NOVLIST_TAC;
        FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                              else NO_TAC)];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* the frame of the statement: the frame of the callee is subsumed by it    *)
let S2N_IWF_FRAME_TAC =
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (stackpointer:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (stackpointer:int64) (word(128 + cbw)),128 +
                        cbw)`] c' in
    let sub = mk_comb(mk_comb(hsl_subsumed_tm, c'), cwin) in
    let stack_elem_tac =
      MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
      REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC in
    SUBGOAL_THEN sub ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [stack_elem_tac; MATCH_ACCEPT_TAC SUBSUMED_REFL];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let fc = rator(rator w) in
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let sub1 = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "subsumed"
      with _ -> false) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;

(* the fields of the connection that the callee does not write *)
let S2N_IWF_KEEP_FACTS_TAC =
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s' =
    read (memory :> bytes32 (word_add (conn:int64) (word 2028))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2028)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s' =
    read (memory :> bytes32 (word_add (conn:int64) (word 2032))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2032)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s' =
    read (memory :> bytes32 (word_add (conn:int64) (word 2060))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 2060)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (conn:int64) (word 1752))) s' =
    read (memory :> bytes64 (word_add (conn:int64) (word 1752))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF hsl_k64 `word_add (conn:int64) (word 1752)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1760))) s' =
    read (memory :> bytes32 (word_add (conn:int64) (word 1760))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1760)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1764))) s' =
    read (memory :> bytes32 (word_add (conn:int64) (word 1764))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF hsl_k32 `word_add (conn:int64) (word 1764)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1768))) s' =
    read (memory :> bytes8 (word_add (conn:int64) (word 1768))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1768)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (conn:int64) (word 1788))) s' =
    read (memory :> bytes8 (word_add (conn:int64) (word 1788))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF hsl_k8 `word_add (conn:int64) (word 1788)`; ALL_TAC]
     THEN
  SUBGOAL_THEN
   `read (memory :> bytes16 (word_add (conn:int64) (word 2064))) s' =
    read (memory :> bytes16 (word_add (conn:int64) (word 2064))) s` ASSUME_TAC
      THENL
   [S2N_IWF_KEEP_PROOF S2N_IWF_FRAME_KEEP16 `word_add (conn:int64) (word
     2064)`; ALL_TAC];;

(* the entry state: the keep part of the invariant, folded *)
let S2N_IWF_KEEP_SAVE_TAC =
  W(fun (asl,_) ->
    let inv = snd(find (fun (_,th) -> hsl_is_app "s2n_drv_inv" th) asl) in
    ASSUME_TAC(iwf_pick (fun c -> has_const_named "s2n_iwf_keep" c)
                 (REWRITE_RULE[S2N_IWF_INV_SPLIT] inv)));;

(* the callee's outcome: success or failure *)
let S2N_IWF_CASES_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       iwf_contains_sub (string_of_term (concl th)) "word 4294967295"
    then DISJ_CASES_THEN STRIP_ASSUME_TAC th else NO_TAC);;


(* ---- the outcomes ------------------------------------------------------- *)

(* the invariant at the flushed state *)
let S2N_IWF_SUCC_INV_TAC =
  REWRITE_TAC[S2N_IWF_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_imw_flushed] THEN MATCH_MP_TAC S2N_IMW_INV_ABS_WITH_S THEN
    ASM_REWRITE_TAC[TLS_IS_PREFIX_REFL];
    REWRITE_TAC[s2n_imw_flushed] THEN MATCH_MP_TAC S2N_IMW_HEAD_OK_WITH_S THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> if hsl_is_app "tls_inv_abs" th then
                    ACCEPT_TAC(MATCH_MP S2N_IMW_S_PREFIX_WIRE th)
                  else NO_TAC)];
    REWRITE_TAC[s2n_imw_flushed; S2N_IMW_WITH_S_FIELDS; S2N_IMW_WIRE_WITH_S];
    REWRITE_TAC[s2n_imw_flushed; S2N_IWF_REST_WITH_S] THEN
    FIRST_X_ASSUM(fun bth -> if hsl_is_app "s2n_hsl_blind" bth then
      hsl_with_asm hsl_is_agree (fun ag ->
        MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
          (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind] bth)) ag)))
      else NO_TAC) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(s2n_imw_spec S2N_IWF_KEEP_SUCC ["P",imwP]) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];;

(* the failed flush: some of the bytes pending were sent (m), the code is    *)
(* S2N_ERR_IO_BLOCKED (errno 11, the state of the machine is blocked on      *)
(* write) or S2N_ERR_IO (failed)                                             *)
let iwf_out = `tls_g_out (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) g`;;
let iwf_gc =
  `s2n_imw_with_S g (APPEND (tls_g_S g)
     (SUB_LIST(0,m) (tls_g_out (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
                                  dps) g)))`;;

(* the bytes of the buffer of out that are pending are not written *)
let S2N_IWF_BUF_TAC =
  SUBGOAL_THEN
   `contained (word_add (odata:int64) (word (val(orc:int32))),
               val(owc:int32) - val orc) (odata,val(osize:int32))` ASSUME_TAC
                 THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
    MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `val(owc:int32) <= val(ohwm:int32)` THEN
    UNDISCH_TAC `val(ohwm:int32) <= val(osize:int32)` THEN
    UNDISCH_TAC `val(orc:int32) <= val(owc:int32)` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add (odata:int64) (word (val(orc:int32))),
                             val(owc:int32) - val orc)) s' =
    read (memory :> bytelist(word_add odata (word (val orc)),
                             val owc - val orc)) s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IWF_BYTELIST_KEEP THEN
    MP_TAC(SPECL [iwf_w'; `word_add (odata:int64) (word (val(orc:int32)))`;
                  `val(owc:int32) - val(orc:int32)`; `s:armstate`;
                  `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               MATCH_MP_TAC S2N_IWF_BUF_NOV THEN
               EXISTS_TAC `(odata:int64,val(osize:int32))` THEN
               CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
               ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
               FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC]];
        FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                              else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* with nothing in flight everything was sent: a flush that fails has a      *)
(* message in flight                                                         *)
let S2N_IWF_FL_TAC =
  SUBGOAL_THEN `~(tls_g_fl g = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    W(fun (asl,_) ->
      let ths = map snd asl in
      let fs = find (fun th -> let c = concl th in
        is_imp c && lhand c = `tls_g_fl g = []` &&
        has_const_named "tls_g_wire" (rand c)) ths in
      let fw = find (fun th -> let c = concl th in
        is_eq c && has_const_named "tls_g_wire" (rand c) &&
        not (has_const_named "SUB_LIST" c) &&
        (try fst(dest_const(rator(rator(lhand c)))) = "APPEND"
         with _ -> false)) ths in
      let fm = find (fun th -> let c = concl th in
        try lhand c = `m:num` && fst(dest_const(rator(rator c))) = "<"
        with _ -> false) ths in
      let th1 = MP fs (ASSUME `tls_g_fl g = []`) in
      let th3 = TRANS fw (SYM th1) in
      let th4 = REWRITE_RULE[LENGTH_APPEND]
                  (AP_TERM `LENGTH:byte list->num` th3) in
      MP_TAC th4 THEN MP_TAC fm THEN ARITH_TAC);
    ALL_TAC];;

(* the facts of the failed outcome *)
let S2N_IWF_FAIL_FACTS_TAC =
  S2N_IWF_KEEP_FACTS_TAC THEN S2N_IWF_BUF_TAC THEN
  FIRST_ASSUM(fun th -> if hsl_is_app "tls_inv_abs" th then
    ASSUME_TAC(MATCH_MP S2N_IWF_WIRE_SPLIT th) else NO_TAC) THEN
  MP_TAC(s2n_imw_spec S2N_IWF_PARTIAL_STEPS
    ["P",imwP; "fr",`fair_r:bool`; "fw",`fair_w:bool`; "out",iwf_out;
     "m",`m:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  S2N_IWF_FL_TAC;;

(* the outcomes: the flush returns 0 with everything sent *)
let S2N_IWF_SUCC_TAC =
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    DISJ1_TAC THEN S2N_IWF_KEEP_FACTS_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      S2N_IWF_SUCC_INV_TAC]];;

(* the failure: the outcome failed (errno other than 11) *)
let S2N_IWF_FAILED_TAC =
  REWRITE_TAC[s2n_drv_post; S2N_IMW_WITH_S_FIELDS; distinctness "tls_oc"] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ASM_REWRITE_TAC[S2N_IWF_NE_ERR] THEN NO_TAC];;

(* the failure: the outcome blocked on write (errno 11) *)
let S2N_IWF_BLOCKED_TAC =
  SUBGOAL_THEN `~fair_w` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
                    lhand(concl th) = `fair_w:bool` then MP_TAC th
                  else NO_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(s2n_imw_spec S2N_IWF_BLOCKED_OF
    ["P",imwP; "g",iwf_gc; "s",`s':armstate`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[S2N_IMW_WITH_S_FIELDS; S2N_IWF_REST_WITH_S] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun bth -> if hsl_is_app "s2n_hsl_blind" bth then
        hsl_with_asm hsl_is_agree (fun ag ->
          MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
            (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind] bth)) ag)))
        else NO_TAC) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[S2N_IWF_NE_1132];
      MP_TAC(s2n_imw_spec S2N_IWF_KEEP_PART ["P",imwP]) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o
               REWRITE_RULE[S2N_IMW_WITH_S_FIELDS])] THEN
  REWRITE_TAC[s2n_drv_post; S2N_IMW_WITH_S_FIELDS; distinctness "tls_oc"] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
         FIRST_ASSUM(fun th -> if is_imp(concl th) &&
                       lhand(concl th) = `~fair_w` then
                       ACCEPT_TAC(MP th (ASSUME `~fair_w`)) else NO_TAC);
         FIRST_ASSUM(fun th -> if is_imp(concl th) &&
                       has_const_named "tls_head_ok" (rand(concl th)) then
                       MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC
                     else NO_TAC);
         (ASM_REWRITE_TAC[] THEN NO_TAC)];;

(* the failure *)
let S2N_IWF_FAIL_POST_TAC =
  ASM_CASES_TAC `read (memory :> bytes32 (eloc:int64)) s' = word 11` THENL
   [EXISTS_TAC iwf_gc THEN EXISTS_TAC `OcBlockedWrite` THEN CONJ_TAC THENL
     [DISJ1_TAC THEN REFL_TAC; S2N_IWF_BLOCKED_TAC];
    EXISTS_TAC iwf_gc THEN EXISTS_TAC `OcFailed` THEN CONJ_TAC THENL
     [DISJ2_TAC THEN REFL_TAC; S2N_IWF_FAILED_TAC]];;


(* ---- the lift ----------------------------------------------------------- *)

let S2N_IWF_AFTER_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IWF_BLIND_TAC THEN S2N_IWF_PRE_FACTS_TAC THEN
  S2N_IWF_OB1 THEN S2N_IWF_OB2 THEN S2N_IWF_OB3 THEN S2N_IWF_OB4 THEN
  S2N_IWF_OB5 THEN S2N_IWF_ARITH_TAC THEN S2N_IWF_NOV_FACTS_TAC THEN
  S2N_IWF_STACK_FACTS_TAC THEN S2N_IWF_FRAME_AGREE_TAC THEN
  S2N_IWF_PIECES_TAC THEN S2N_IWF_COMMON_TAC THEN S2N_IWF_KEEP_SAVE_TAC THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      S2N_IWF_CASES_TAC THENL
       [S2N_IWF_SUCC_TAC;
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          DISJ2_TAC THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            S2N_IWF_FAIL_FACTS_TAC THEN S2N_IWF_FAIL_POST_TAC]]]];
    S2N_IWF_FRAME_TAC];;

let S2N_IWF_TAC =
  S2N_IWF_INTRO_TAC THEN HSL_LIFT_TAC s2n_iwf_thm THEN
  CONJ_TAC THENL [S2N_IWF_ANT_TAC; S2N_IWF_AFTER_TAC];;

let S2N_IMW_FLUSH = prove(S2N_IMW_FLUSH_STMT, S2N_IWF_TAC);;
