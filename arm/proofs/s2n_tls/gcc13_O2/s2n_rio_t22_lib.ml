(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* TOOLS AND LEMMAS OF THE PROOF OF THE TAIL FOR HANDSHAKE RECORDS (T22 of   *)
(* s2n_rio_stmts_spec.ml) of s2n_handshake_read_io.                          *)
(*                                                                           *)
(* The code of the tail (offset 776 of the function) compares the write      *)
(* cursor of `in` with its read cursor: when they are equal the record has   *)
(* no data and the function reports S2N_ERR_BAD_MESSAGE and returns -1; else *)
(* it calls s2n_handshake_message_process (mp) with the connection and       *)
(* returns -1 when the result of mp is negative, 0 otherwise.                *)
(*                                                                           *)
(* The proof (s2n_rio_t22_proof.ml) cuts the tail in the parts               *)
(*  - E: the cursors are equal (the record has no data): the error report;   *)
(*  - A: up to the entry of mp (the invariant of the record is carried);     *)
(*  - B: the theorem of mp, for the stack window below the frame of the      *)
(*    function and the stack pointer of mp, with the saved registers, the    *)
(*    code and the callbacks' region kept by its frame;                      *)
(*  - C: the return of the function, from the outcomes of mp.                *)
(* This file has the lemmas about the record that was read (the cursors of   *)
(* `in`, the facts that the call of mp needs from s2n_rio_rdok), about the   *)
(* frame of mp, the statements of the parts and their tools.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_main_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_pure_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rt_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t22_cfg_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The cursors of `in` and the pure facts of a handshake record that has     *)
(* been read.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_LAST_APPEND1 = prove
 (`!(l:tls_rec list) x. LAST (APPEND l [x]) = x`,
  GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`l:tls_rec list`,`l:tls_rec list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LAST] THEN
  ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; COND_CLAUSES; AND_CLAUSES]);;

(* the read cursor of `in` is 0, its write cursor is the length of the data *)

let S2N_RIO_T22_CURSORS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) stackpointer g
    (ty:byte) (d:byte list) (p:bool) (k:num) (hb:byte list) (h':H) s.
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr
       live stackpointer g ty d p k hb h' s
     ==> read (memory :> bytes32 (word_add conn (word 1736))) s = word 0 /\
         val(read (memory :> bytes32 (word_add conn (word 1740))) s) =
         LENGTH d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_rdok; s2n_rio_recm; s2n_drv_mem_mid; s2n_drv_in_rec;
              LET_DEF; LET_END_DEF; s2n_rio_g1; tls_g_ri;
              S2N_RIO_LAST_APPEND1; s2n_rec_len] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RIO_T22_CURSOR_NE = prove
 (`!(w:int32) (d:byte list). val w = LENGTH d /\ ~(d = []) ==> ~(w = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_MESON_TAC[VAL_WORD_0; LENGTH_EQ_NIL]);;

let S2N_RIO_T22_PURE = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) stackpointer g
    (ty:byte) (d:byte list) (p:bool) (k:num) (hb:byte list) (h':H) s.
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr
       live stackpointer g ty d p k hb h' s /\ ty = word 22
     ==> k <= LENGTH (tls_g_inp g) /\ 0 < k /\ hb = tls_g_hb g /\
         tls_hs_incomplete hb /\ s2n_rio_wire P (s2n_rio_g1 g ty d p k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_rdok; s2n_rio_recm] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `s2n_rio_acc g (ty:byte) (d:byte list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_rio_acc]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* the pure facts of the ghost state that the parts of the tail use, as one *)
(* atom (the rewriting with the assumptions does not use its equations)     *)

let s2n_rio_pf22 = new_definition
 `s2n_rio_pf22 (P:tls_prims) (cfg:tls_cfg) (g:tls_ghost) (d:byte list)
    (p:bool) (k:num) (hb:byte list) <=>
    tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
    tls_g_S g = tls_g_wire P g /\
    k <= LENGTH (tls_g_inp g) /\ 0 < k /\ hb = tls_g_hb g /\
    tls_hs_incomplete hb /\ s2n_rio_wire P (s2n_rio_g1 g (word 22) d p k)`;;

let S2N_RIO_T22_PURE3 = prove
 (`!P cfg g d p k hb.
     s2n_rio_pf22 P cfg g d p k hb
     ==> tls_g_fl g = [] /\ 0 < k /\ k <= LENGTH (tls_g_inp g) /\
         hb = tls_g_hb g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rio_pf22; tls_srv_reads] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the record for the call of mp: the invariant at the entry of *)
(* s2n_handshake_message_process, for the ghost state after the read.        *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_T22_MIDPRE = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) stackpointer g
    (d:byte list) (p:bool) (k:num) (hb:byte list) (h':H) s.
     s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx io iol inpf outpf heap_repr
       live stackpointer g (word 22) d p k hb h' s /\
     s2n_rio_pf22 P cfg g d p k hb
     ==> heap_repr h' s /\
         tls_srv_reads P cfg (s2n_rio_g1 g (word 22) d p k) /\
         tls_g_S (s2n_rio_g1 g (word 22) d p k) =
           tls_g_wire P (s2n_rio_g1 g (word 22) d p k) /\
         tls_g_ri (s2n_rio_g1 g (word 22) d p k) =
           APPEND (tls_g_ri g) [TlsRec (word 22) d p] /\
         val(read (memory :> bytes32 (word_add conn (word 1736))) s) = 0 /\
         (s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
            kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h'
            (s2n_rio_g1 g (word 22) d p k) hb d s /\
          s2n_srv_pos_ok conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_rio_pf22]) THEN
  SUBGOAL_THEN `tls_g_fl g = []` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_reads P cfg g` THEN REWRITE_TAC[tls_srv_reads] THEN
    SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_rio_acc g (word 22:byte) (d:byte list)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_rio_acc]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if has_const_named "s2n_rio_rdok" (concl th) then
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rio_rdok] th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_imp (concl th) &&
      has_const_named "s2n_rio_acc" (lhand (concl th)) then
      MP_TAC th else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhand(concl th) = `hb:byte list` then SUBST_ALL_TAC th else NO_TAC) THEN
  SUBGOAL_THEN
   `s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
      (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx io iol
      inpf outpf (live:H->(int64#num)list) (h':H)
      (s2n_rio_g1 g (word 22) d p k) (tls_g_hb g) d s /\
    s2n_srv_pos_ok conn s` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RIO_INV_MID_REC] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[S2N_RPU_G1_FIELDS];
      REWRITE_TAC[S2N_RPU_G1_FIELDS];
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                    `d:byte list`; `p:bool`; `k:num`;
                    `s2n_rio_g1 g (word 22) d p k`] S2N_RIO_PURE_VIEW_MID) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST [REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_RIO_PURE_READS THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_RIO_PURE_WIRE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_RPU_G1_FIELDS];
    ASM_REWRITE_TAC[VAL_WORD_0];
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1);
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* The postcondition of the function from that of mp: the outcome of mp for *)
(* the ghost state after the read is an outcome of the function for the      *)
(* ghost state before it (the abstract lemmas of s2n_rio_pure_proof.ml), and *)
(* the postcondition of the statement from the registers and that outcome.   *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_T22_RD_OF_MP = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf
    outpf (heap_repr:H->armstate->bool) (live:H->(int64#num)list) g
    (d:byte list) (p:bool) (k:num) (g'':tls_ghost) s.
     tls_g_fl g = [] /\ 0 < k /\ k <= LENGTH (tls_g_inp g) /\
     s2n_drv_mp_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
       cfg fair_r fair_w conn recvf sendf rctx sctx tlsb io iol inpf outpf
       heap_repr live (s2n_rio_g1 g (word 22) d p k)
       (APPEND (tls_g_hb g) d) g'' s
     ==> s2n_drv_rd_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
           P cfg fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol
           inpf outpf heap_repr live g g'' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_mp_post; s2n_drv_rd_post] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `h':H` THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISJ1_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                    `word 22:byte`; `d:byte list`; `p:bool`; `k:num`;
                    `g'':tls_ghost`] S2N_RIO_PURE_CONT) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`g:tls_ghost`; `d:byte list`; `p:bool`; `k:num`;
                    `g'':tls_ghost`] S2N_RIO_PURE_RD_SHAPE) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    EXISTS_TAC `h':H` THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISJ2_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`;
                      `fair_w:bool`; `g:tls_ghost`; `word 22:byte`;
                      `d:byte list`; `p:bool`; `k:num`; `g'':tls_ghost`;
                      `OcFailed`] S2N_RIO_PURE_STEP) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]]]);;

let S2N_RIO_T22_POST_RD_STMT =
  let facts = parse_term
   "read PC s = returnaddress /\\ read SP s = stackpointer /\\
    read X29 s = x29_0 /\\ read X30 s = returnaddress /\\
    read X19 s = x19_0 /\\ read X20 s = x20_0 /\\ read X21 s = x21_0 /\\
    read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ read X24 s = x24_0 /\\
    read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ read X27 s = x27_0 /\\
    read X28 s = x28_0 /\\
    s2n_drv_rd_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
      (cipv:num->int64->C option) kv P cfg fair_r fair_w conn recvf sendf
      rctx sctx tlsb eloc io iol inpf outpf (heap_repr:H->armstate->bool)
      (live:H->(int64#num)list) g (g'':tls_ghost) s" in
  list_mk_forall(s2n_rio_vars @ [`g'':tls_ghost`; `s:armstate`],
    mk_imp(facts,s2n_rt_post_body));;

let S2N_RIO_T22_POST_RD = prove(S2N_RIO_T22_POST_RD_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `g'':tls_ghost` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frame of mp: the bytes apart from the regions that it may change are  *)
(* kept (the frame has the stack window below the frame of the function, the *)
(* thread-local block, AWS-LC's region, the errno location and the regions   *)
(* of the allocator), the code stays loaded, and the bundle of the function  *)
(* has that of mp.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_MAYCHANGE_APPEND = prove
 (`!(l1:((armstate,N)component)list) l2.
     MAYCHANGE (APPEND l1 l2) = MAYCHANGE l1 ,, MAYCHANGE l2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; MAYCHANGE; SEQ_ID] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[SEQ_ASSOC]);;

let S2N_RIO_MP_KEEP = prove
 (`!(sp:int64) sk (tlsb:int64) (ka:int64) kl (eloc:int64)
    (regions:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k))
       (APPEND [word_sub sp (word (sk + 130832)),sk + 130720;
                tlsb,libs2n_tls_size; ka,kl; eloc,4] regions) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word (sk + 130832)),
                                 sk + 130720);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(ka,kl);
                 memory :> bytes(eloc,4)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) regions)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_RT_FRAME_BYTES THEN
  EXISTS_TAC `APPEND [word_sub sp (word (sk + 130832)),sk + 130720;
                      tlsb,libs2n_tls_size; ka,kl; eloc,4]
                     (regions:(int64#num)list)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAP_APPEND; S2N_RIO_MAYCHANGE_APPEND; MAP] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  FIRST_X_ASSUM ACCEPT_TAC);;

let S2N_RIO_LOADED_KEEP = prove
 (`!(s:armstate) s' pc.
     aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     read (memory :> bytes(word pc,libs2n_size)) s' =
     read (memory :> bytes(word pc,libs2n_size)) s
     ==> aligned_bytes_loaded s' (word pc) s2n_tls_libs2n_gcc13_O2_mc`,
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES;
              LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* the bundle of the driver of the reads has the bundle of mp (its first    *)
(* four conjuncts)                                                           *)

let S2N_RIO_HYPS_MP_OF_RIO =
  let rd = SPEC_ALL s2n_drv_hyps_rio and md = SPEC_ALL s2n_drv_hyps_mp in
  let a = lhs(concl rd) in
  let cs = CONJUNCTS (EQ_MP rd (ASSUME a)) in
  let mpbody = end_itlist CONJ (butlast cs) in
  let th = DISCH a (EQ_MP (SYM md) mpbody) in
  GENL (snd(strip_comb a)) th;;

(* ------------------------------------------------------------------------- *)
(* The environment of the statement of the function for the stack window of  *)
(* a callee (the window below the frame of the function) and its stack       *)
(* pointer.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_W_NONOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y ==> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_RIO_W_ALL_NONOV_SUB = prove
 (`!(l:(int64#num)list) (w1:int64#num) (w2:int64#num).
     contained w1 w2 /\ ALL (nonoverlapping w2) l
     ==> ALL (nonoverlapping w1) l`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `w2:int64#num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_RIO_W_NONOV_SYM THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RIO_W_STACK_SHIFT = prove
 (`!(sp:int64) sk w w' d.
     w' + d <= w /\ sk + w < 2 EXP 64
     ==> contained (word_sub (word_sub sp (word d)) (word(sk + w')),sk + w')
                   (word_sub sp (word(sk + w)),sk + w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub (word_sub sp (word d)) (word a)) (word_sub sp (word b))
     =
    word_sub (word b) (word (d + a))`] THEN
  SUBGOAL_THEN `d + (sk + w') <= sk + w` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word(sk + w)) (word(d + (sk + w'))):int64 =
                word((sk + w) - (d + (sk + w')))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[WORD_SUB]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `((sk + w) - (d + (sk + w'))) MOD 2 EXP 64 =
                (sk + w) - (d + (sk + w'))` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_RIO_W_ENV_SHIFT = prove
 (`!(n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (n1:num) (d:num).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     n1 + d <= n /\ cbw <= n1 /\ d MOD 16 = 0
     ==> s2n_srv_env_hyp pc imp sk n1 cbw (word_sub stackpointer (word d)) tlsb
       ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_srv_env_stack;
              s2n_srv_apart_stack] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d <= val(stackpointer:int64)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub stackpointer (word d):int64) =
                val stackpointer - d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `d MOD 2 EXP 64 = d` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_sub stackpointer (word d):int64)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_SUB THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[aligned; DIMINDEX_64; VAL_WORD] THEN
    SUBGOAL_THEN `d MOD 2 EXP 64 = d` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
      REWRITE_TAC[DIVIDES_LMUL] THEN CONV_TAC NUM_DIVIDES_CONV;
      ASM_REWRITE_TAC[DIVIDES_MOD]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_RIO_W_ALL_NONOV_SUB THEN
    EXISTS_TAC `(word_sub stackpointer (word(sk + n)),sk + n):int64#num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_RIO_W_STACK_SHIFT THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Apartness of regions from the window of the function: a region inside     *)
(* the window is apart from whatever the window is apart from, and a region  *)
(* apart from the window is apart from every region inside it.               *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_NONOV_SUBWIN = prove
 (`!(x:int64#num) y z. contained x z /\ nonoverlapping z y
     ==> nonoverlapping x y /\ nonoverlapping y x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (x:int64#num) y` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `z:int64#num` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
  ASM_REWRITE_TAC[]);;

let s2n_rio_t22_win =
 `word_sub stackpointer (word (sk + 130832)):int64,sk + 130832`;;

(* nonoverlapping x y with one of x, y inside the window of the function    *)
(* and the other apart from it (in either orientation)                       *)
let S2N_RIO_NONOV_WIN_TAC =
  W(fun (asl,w) ->
    let (nx,y) = dest_comb w in
    let (_,x) = dest_comb nx in
    let via a b =
      MP_TAC(SPECL [a; b; s2n_rio_t22_win] S2N_RIO_NONOV_SUBWIN) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [S2N_RIO_CONTAINED_TAC; FIRST_ASSUM ACCEPT_TAC];
        STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC] in
    via x y ORELSE via y x);;

(* a region apart from every region of the frame of mp (the list of its     *)
(* statement: the window below the frame of the function, the TLS block,    *)
(* AWS-LC's region, the errno location, then the regions of the allocator)   *)
let S2N_RIO_T22_ALL_TAC =
  REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         S2N_RIO_NONOV_WIN_TAC;
         NONOVERLAPPING_TAC;
         MATCH_MP_TAC S2N_RIO_W_ALL_NONOV_SUB THEN
         EXISTS_TAC s2n_rio_t22_win THEN CONJ_TAC THENL
          [S2N_RIO_CONTAINED_TAC; FIRST_ASSUM ACCEPT_TAC]];;

(* ------------------------------------------------------------------------- *)
(* The statements of the parts A, B and C of the tail (the record has type   *)
(* 22 and data: ty = word 22, d <> []; the pure facts of the ghost state are *)
(* the atom s2n_rio_pf22). A goes from the label of the tail to the entry of *)
(* s2n_handshake_message_process, B is the theorem of mp (the post is that   *)
(* of mp with the code, the event region and the saved registers kept), C    *)
(* the return of the function.                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_t22_extras = [`d:byte list`; `p:bool`; `k:num`; `hb:byte list`;
                          `h':H`];;

(* the registers inside the frame of the function, at the PC given *)
let s2n_rio_inner2 (pcs:string) (x30:string) (x20:string) : term =
  parse_term
   ("read PC s = " ^ pcs ^ " /\\ read X30 s = " ^ x30 ^ " /\\ \
     read SP s = word_sub stackpointer (word 112) /\\ \
     read X29 s = word_sub stackpointer (word 112) /\\ \
     read X19 s = conn /\\ read X20 s = " ^ x20 ^ " /\\ \
     read X21 s = x21_0 /\\ read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ \
     read X24 s = x24_0 /\\ read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ \
     read X27 s = x27_0 /\\ read X28 s = x28_0 /\\ \
     read (memory :> bytes64 (word_sub stackpointer (word 112))) s = \
       x29_0 /\\ \
     read (memory :> bytes64 (word_sub stackpointer (word 104))) s = \
       returnaddress /\\ \
     read (memory :> bytes64 (word_sub stackpointer (word 96))) s = x19_0 /\\ \
     read (memory :> bytes64 (word_sub stackpointer (word 88))) s = x20_0");;

let s2n_rio_t22_rdok_txt =
  "s2n_rio_rdok pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv \
     (cipv:num->int64->C option) kv P cfg fair_r fair_w conn recvf sendf \
     rctx sctx io iol inpf outpf (heap_repr:H->armstate->bool) \
     (live:H->(int64#num)list) stackpointer g (word 22:byte) (d:byte list) \
     (p:bool) (k:num) (hb:byte list) (h':H) s";;

let s2n_rio_t22_pf_txt = "s2n_rio_pf22 P cfg g d p k hb";;

let s2n_rio_t22_ev_txt = "read (memory :> bytes(ea,el)) s = ev";;

let s2n_rio_t22a_pre = parse_term
  (s2n_rio_loaded ^ " /\\ " ^
   string_of_term (s2n_rio_inner 776
     "word(pc + s2n_handshake_read_io + 80)" "word 0") ^ " /\\ " ^
   s2n_rio_t22_ev_txt ^ " /\\ " ^ s2n_rio_t22_rdok_txt ^ " /\\ " ^
   s2n_rio_t22_pf_txt ^ " /\\ ~(d = []:byte list)");;

let s2n_rio_t22_mid1 = parse_term
  (s2n_rio_loaded ^ " /\\ " ^
   string_of_term (s2n_rio_inner2 "word(pc + s2n_handshake_message_process)"
     "word(pc + s2n_handshake_read_io + 800)" "word 0") ^
   " /\\ read X0 s = conn /\\ " ^
   s2n_rio_t22_ev_txt ^ " /\\ " ^ s2n_rio_t22_rdok_txt ^ " /\\ " ^
   s2n_rio_t22_pf_txt);;

let S2N_RIO_T22A_STMT =
  s2n_rio_mk_stmt s2n_rio_t22_extras s2n_rio_t22a_pre s2n_rio_t22_mid1;;

(* the theorem of mp for the call: the stack pointer is that inside the      *)
(* frame of the function, the return address that of the call, the ghost     *)
(* state that after the read, the heap that of the record, the saved         *)
(* registers those of the function                                           *)

let s2n_rio_t22_mp_args =
  let g1 = `s2n_rio_g1 g (word 22) d p k` in
  let value v =
    match fst(dest_var v) with
      "stackpointer" -> `word_sub stackpointer (word 112):int64`
    | "returnaddress" -> `word(pc + s2n_handshake_read_io + 800):int64`
    | "h" -> `h':H`
    | "g" -> g1
    | "x29_0" -> `word_sub stackpointer (word 112):int64`
    | "x19_0" -> `conn:int64`
    | "x20_0" -> `word 0:int64`
    | _ -> v in
  let rec split l =
    match l with
      [] -> [],[]
    | v::t -> if fst(dest_var v) = "g" then [v],t
              else let (a,b) = split t in (v::a,b) in
  let (a,b) = split s2n_rio_vars in
  map value a @ [`hb:byte list`; `d:byte list`; `tls_g_ri g`; `p:bool`] @
  map value b;;

(* its stack window is the window of the function below the frame of the    *)
(* function                                                                  *)
let s2n_rio_t22_mp_eq1 =
  prove(`word_sub (word_sub stackpointer (word 112):int64)
           (word (sk + 130720)) =
         word_sub stackpointer (word (sk + 130832))`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let s2n_rio_t22_mp_spec =
  REWRITE_RULE[s2n_rio_t22_mp_eq1]
    (SPECL s2n_rio_t22_mp_args
       S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let (s2n_rio_t22_mp_hyps, s2n_rio_t22_mp_ens) =
  dest_imp (concl s2n_rio_t22_mp_spec);;

let (s2n_rio_t22_mp_pre, s2n_rio_t22_mp_post, s2n_rio_t22_mp_frame) =
  let args = snd(strip_comb s2n_rio_t22_mp_ens) in
  (el 1 args, el 2 args, el 3 args);;

let s2n_rio_t22_qmp =
  let (sv,b) = dest_abs s2n_rio_t22_mp_post in
  vsubst [`s:armstate`,sv] b;;

(* what B keeps: the code, the event region and the saved registers *)
let s2n_rio_t22_jb = parse_term
  (s2n_rio_loaded ^ " /\\ " ^ s2n_rio_t22_ev_txt ^ " /\\ \
   read (memory :> bytes64 (word_sub stackpointer (word 112))) s = x29_0 /\\ \
   read (memory :> bytes64 (word_sub stackpointer (word 104))) s = \
     returnaddress /\\ \
   read (memory :> bytes64 (word_sub stackpointer (word 96))) s = x19_0 /\\ \
   read (memory :> bytes64 (word_sub stackpointer (word 88))) s = x20_0");;

let s2n_rio_t22_pf = parse_term s2n_rio_t22_pf_txt;;

let s2n_rio_t22_mid2 =
  mk_conj(s2n_rio_t22_qmp,mk_conj(s2n_rio_t22_jb,s2n_rio_t22_pf));;

let S2N_RIO_T22B_STMT =
  s2n_rio_mk_stmt s2n_rio_t22_extras s2n_rio_t22_mid1 s2n_rio_t22_mid2;;

let S2N_RIO_T22C_STMT =
  s2n_rio_mk_stmt s2n_rio_t22_extras s2n_rio_t22_mid2
    (snd(dest_abs s2n_rio_post));;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then
    failwith (n ^ " has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t))))
 ["T22A",S2N_RIO_T22A_STMT; "T22B",S2N_RIO_T22B_STMT;
  "T22C",S2N_RIO_T22C_STMT];;

(* the instance of the theorem of mp, from the hypotheses of the statement *)

let s2n_rio_t22_vn name =
  find (fun v -> fst(dest_var v) = name) s2n_rio_vars;;

let s2n_rio_t22_args_of th numbers =
  let (vs,_) = strip_forall (concl th) in
  map (fun v ->
        let nm = fst(dest_var v) in
        try assoc nm numbers with Failure _ -> s2n_rio_t22_vn nm) vs;;

let S2N_RIO_T22_ARITH =
  let a1 = EQT_ELIM(NUM_REDUCE_CONV `130720 + 112 <= 130832`)
  and a3 = EQT_ELIM(NUM_REDUCE_CONV `112 MOD 16 = 0`)
  and a2 = ARITH_RULE
    `!cbw. (256 <= cbw /\ cbw <= 120000) ==> cbw <= 130720` in
  (a1,a2,a3);;

let s2n_rio_t22_mp_inst (asl:(string*thm)list) : thm =
  let h0 = s2n_rio_h0 asl in
  let cs = CONJUNCTS h0 in
  let pick p = find (fun th -> p (concl th)) cs in
  let env = pick (has_const_named "s2n_srv_env_hyp")
  and h256 = pick (fun c -> c = `256 <= cbw`)
  and hcbw = pick (fun c -> c = `cbw <= 120000`)
  and hrio = pick (has_const_named "s2n_drv_hyps_rio") in
  let (a1,a2,a3) = S2N_RIO_T22_ARITH in
  let sh = SPECL (s2n_rio_t22_args_of S2N_RIO_W_ENV_SHIFT
                    ["n",`130832`; "n1",`130720`; "d",`112`])
                 S2N_RIO_W_ENV_SHIFT in
  let env' = MP sh (CONJ env
    (CONJ a1 (CONJ (MP (SPEC `cbw:num` a2) (CONJ h256 hcbw)) a3))) in
  let hm = SPECL (s2n_rio_t22_args_of S2N_RIO_HYPS_MP_OF_RIO
                    ["n",`130624`]) S2N_RIO_HYPS_MP_OF_RIO in
  let hmp = MP hm hrio in
  let facts = env' :: hmp :: cs in
  let rec prove_conj tm =
    if is_conj tm then CONJ (prove_conj (lhand tm)) (prove_conj (rand tm))
    else find (fun th -> aconv (concl th) tm) facts in
  MP s2n_rio_t22_mp_spec (prove_conj s2n_rio_t22_mp_hyps);;

(* ------------------------------------------------------------------------- *)
(* Tools of the proofs of the parts.                                         *)
(* ------------------------------------------------------------------------- *)

(* the invariants carried by a lemma of blindness with its own tail *)
let S2N_RIO_INV_TAC2 (jcs:term list) (extra:term list) (blind:goal -> thm)
  (dtac:tactic) (tail:tactic) : tactic =
  fun (asl,w as g) ->
    let _,args = strip_comb w in
    let p = el 1 args and q = el 2 args in
    let sv,pb = dest_abs p and _,qb = dest_abs q in
    let rest b = list_mk_conj (filter (fun t -> not (mem t jcs)) (conjuncts b))
      in
    let jj = list_mk_conj jcs in
    let pnew = mk_abs(sv,mk_conj(mk_conj(rest pb,list_mk_conj extra),jj))
    and qnew = mk_abs(sv,mk_conj(rest qb,jj)) in
    (MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
     EXISTS_TAC pnew THEN EXISTS_TAC qnew THEN
     REPEAT CONJ_TAC THENL
      [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN S2N_RIO_CONJS_TAC THEN
       REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; dtac];
       X_GEN_TAC `s:armstate` THEN BETA_TAC THEN S2N_RIO_CONJS_TAC THEN
       REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
        [MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
         STRIP_TAC THEN (fun g' -> MATCH_MP_TAC(blind g') g') THEN tail;
         ALL_TAC]]) g;;

(* BLIND_REC for the record of type 22 *)
let blind_rec22 (asl,w) =
  S2N_RIO_INST S2N_RIO_BLIND_REC
   [`word 22:byte`; `d:byte list`; `p:bool`; `k:num`; `hb:byte list`;
    `h':H`; `word_sub stackpointer (word (sk + 130832)):int64`;
    `sk + 130720`; `s:armstate`; `s':armstate`] asl;;

(* BLIND_HEAD for the head invariant at the ghost state g'' and the heap h'' *)
let blind_head_gh (asl,w) =
  let sub = map (fun v ->
    match fst(dest_var v) with
      "h" -> `h'':H` | "g" -> `g'':tls_ghost` | _ -> v) s2n_rio_vars in
  MP (SPECL (sub @ [`word_sub stackpointer (word (sk + 130832)):int64`;
                    `sk + 130832`; `s:armstate`; `s':armstate`])
             S2N_RIO_BLIND_HEAD) (s2n_rio_h0 asl);;

(* The epilogue writes registers only: the memory at the end of the function *)
(* is that of the state of the return of mp. The predicates of the memory    *)
(* that the failed outcome of mp has (the heap, the callbacks' region,       *)
(* s2n_cfg_ok and the block of the configuration) therefore hold at the end. *)

let S2N_RIO_T22_REGS_J = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free (h:H) io iol (inpf:num->byte list) (outpf:num->byte list)
    (x:byte list) (y:byte list) pc conn (s:armstate) s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     inpf (read (memory :> bytes(io,iol)) s) = x /\
     outpf (read (memory :> bytes(io,iol)) s) = y /\
     s2n_cfg_ok pc conn s /\
     MEM (read (memory :> bytes64
            (word_add conn (word s2n_connection__config))) s,
          s2n_config_size) (live h) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29;
                 X30; SP]) s s'
     ==> heap_repr h s' /\
         inpf (read (memory :> bytes(io,iol)) s') = x /\
         outpf (read (memory :> bytes(io,iol)) s') = y /\
         s2n_cfg_ok pc conn s' /\
         MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s',
              s2n_config_size) (live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a k. read (memory :> bytes(a:int64,k:num)) (s':armstate) =
          read (memory :> bytes(a,k)) (s:armstate)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(SPEC_ALL(MATCH_MP S2N_RT_REGS_KEEP th)));
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
      `s':armstate`; `[]:(int64#num)list`] S2N_HSL_HEAP_KEEP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL; S2N_HSL_READ_BYTES8] THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RIO_T22_CFG_REGS THEN EXISTS_TAC `s:armstate` THEN
    ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_HSL_READ_BYTES64]) THEN
    REWRITE_TAC[S2N_HSL_READ_BYTES64] THEN ASM_REWRITE_TAC[]]);;

(* the frame of the epilogue: the registers of the statements *)
let s2n_rio_t22_cregs = parse_term
 "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; SP]";;

(* the facts of the failed outcome that the registers' frame keeps *)
let blind_fa (asl,w) =
  SPECL [`regions:(int64#num)list`; `align:num`;
         `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`; `h'':H`; `io:int64`;
         `iol:num`; `inpf:num->byte list`; `outpf:num->byte list`;
         `tls_g_inp g''`; `tls_g_S g''`; `pc:num`; `conn:int64`;
         `s:armstate`; `s':armstate`] S2N_RIO_T22_REGS_J;;

(* the intermediate postconditions of C: the registers of the return, the   *)
(* result of mp and the facts of its outcome; the invariants are the last   *)
(* conjuncts. Success: the head invariant at the new ghost state; failure:  *)
(* the heap and the callbacks' region.                                      *)

let s2n_rio_t22_ret2 = parse_term
 "read PC s = returnaddress /\\ read SP s = stackpointer /\\
  read X29 s = x29_0 /\\ read X30 s = returnaddress /\\
  read X19 s = x19_0 /\\ read X20 s = x20_0 /\\ read X21 s = x21_0 /\\
  read X22 s = x22_0 /\\ read X23 s = x23_0 /\\ read X24 s = x24_0 /\\
  read X25 s = x25_0 /\\ read X26 s = x26_0 /\\ read X27 s = x27_0 /\\
  read X28 s = x28_0";;

let s2n_rio_t22_su_post () =
  let (asl,w) = s2n_rio_top_gl () in
  let pre = el 1 (snd(strip_comb w)) in
  let (sv,body) = dest_abs pre in
  let cs = conjuncts body in
  let sf p t = try p t with Failure _ -> false in
  let f p = find (sf p) cs in
  let has v t = can (find_term (fun u -> u = v)) t in
  let x0 = f (fun t -> is_eq t && lhand t = `read X0 s`)
  and inp = f (fun t -> is_eq t && has `inpf:num->byte list` t)
  and outp = f (fun t -> is_eq t && has `outpf:num->byte list` t &&
                         not (has `inpf:num->byte list` t))
  and mem = f (fun t -> fst(dest_const(fst(strip_comb t))) = "MEM")
  and cont = f (fun t -> has_const_named "tls_cont" t)
  and shape = f (fun t -> has_const_named "tls_mp_shape" t)
  and pf = f (fun t -> has_const_named "s2n_rio_pf22" t)
  and ev = f (fun t -> t = `read (memory :> bytes(ea,el)) s = ev`)
  and hr = f (fun t -> fst(dest_var(fst(strip_comb t))) = "heap_repr")
  and hd' = f (fun t -> has_const_named "s2n_drv_head" t) in
  (list_mk_conj [s2n_rio_t22_ret2; x0; inp; outp; mem; cont; shape; pf; ev;
                 hr; hd'],
   [ev; hr; hd']);;

let s2n_rio_t22_fa_post () =
  let (asl,w) = s2n_rio_top_gl () in
  let pre = el 1 (snd(strip_comb w)) in
  let (sv,body) = dest_abs pre in
  let cs = conjuncts body in
  let sf p t = try p t with Failure _ -> false in
  let f p = find (sf p) cs in
  let has v t = can (find_term (fun u -> u = v)) t in
  let is_mem t = fst(dest_const(fst(strip_comb t))) = "MEM" in
  let mem_arg t = fst(dest_pair(hd(snd(strip_comb t)))) in
  let x0 = f (fun t -> is_eq t && lhand t = `read X0 s`)
  and inp = f (fun t -> is_eq t && has `inpf:num->byte list` t)
  and outp = f (fun t -> is_eq t && has `outpf:num->byte list` t &&
                         not (has `inpf:num->byte list` t))
  and mem = f (fun t -> is_mem t && mem_arg t = `conn:int64`)
  and memc = f (fun t -> is_mem t && not (mem_arg t = `conn:int64`))
  and errno = f (fun t -> is_neg t)
  and step = f (fun t -> has_const_named "tls_step" t)
  and cfgok = f (fun t -> has_const_named "s2n_cfg_ok" t)
  and pf = f (fun t -> has_const_named "s2n_rio_pf22" t)
  and hr = f (fun t -> fst(dest_var(fst(strip_comb t))) = "heap_repr") in
  (list_mk_conj [s2n_rio_t22_ret2; x0; errno; mem; step; pf; hr; inp; outp;
                 cfgok; memc],
   [hr; inp; outp; cfgok; memc]);;

(* the conversion of the precondition of a goal *)
let s2n_rio_pre_conv c = CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV c)));;

(* a frame between two states from a frame that is subsumed by it *)
let s2n_rio_mono_pth = prove
 (`!(R:armstate->armstate->bool) R' s s'.
     R s s' ==> R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_RIO_MONO_FRAME_TAC =
  W(fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    FIRST_ASSUM(MATCH_MP_TAC o GEN `R':armstate->armstate->bool` o
                MATCH_MP (SPEC_ALL s2n_rio_mono_pth) o
                check (is_frame_between s s')) THEN
    REWRITE_TAC[ETA_AX; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC);;

let S2N_RIO_CONTRA_TAC =
  FIRST_ASSUM(fun th ->
    if is_neg(concl th) then
      let p = dest_neg(concl th) in
      FIRST_ASSUM(fun th2 ->
        if concl th2 = p then ACCEPT_TAC(MP (NOT_ELIM th) th2) else NO_TAC)
    else NO_TAC);;
