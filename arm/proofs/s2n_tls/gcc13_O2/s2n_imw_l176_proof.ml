(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE LABEL LEMMA L176 of the write iteration of s2n_negotiate_impl: the    *)
(* state after s2n_flush returned 0 (offset 176; s2n_negotiate_impl_write_   *)
(* spec.ml has the statement). What the code does from there:               *)
(*  - it asks s2n_connection_check_io_status whether the connection is open *)
(*    for both directions; if it is not (the result 0) it goes to the        *)
(*    report of the closed connection (offset 1360, the lemma L1360);        *)
(*  - it tests the flag of a paused handshake (clear by the invariant), reads
  *)
(*    the entry of the table of the state machine for the handshake type and *)
(*    the message number (the record type, the message type and the handler) *)
(*    and compares the writer of the entry with the side of this connection  *)
(*    (the server, 'S': the statement says that it is the writer);           *)
(*  - it stores 2 in *blocked and 0 in the local that the send of a message  *)
(*    gets the address of, and reads the high water mark of handshake.io:    *)
(*    non-zero means that a message is in flight from an earlier call and    *)
(*    the code goes to the send of the message (offset 928, the lemma L928); *)
(*  - otherwise the record type of the entry decides: a handshake message    *)
(*    (22): s2n_handshake_write_header (the assumed lift WRITE_HEADER), then *)
(*    the call of the handler of the entry through the table (the lemma      *)
(*    L1320); the change_cipher_spec record (20): the call of the handler of *)
(*    the entry (s2n_ccs_send) with handshake.io empty, through the contract *)
(*    of the bundle (s2n_hs_ccs_send_contract_rep): it fails (the result -1, *)
(*    the site 848 of s2n_drv_ufail) or it succeeds and the lemma L848C      *)
(*    goes on.                                                               *)
(* The case split of the proof is on the exit class of the entry ghost state *)
(* (the escape: the statement is then true at the entry), the result of the *)
(* check of the status, the high water mark, and the entry of the table, all *)
(* decided by facts about the ghost state: S2N_ENT_SEND (the entry of the    *)
(* table), ENTRY_FLIGHT and HB_NIL, FLIGHT_NONNIL, CCS_PRE (assumed lemmas   *)
(* of the spec file). After the call of the handler the words of the        *)
(* handshake state and of the input side come from the list that the        *)
(* contract keeps (s2n_hsl_keepo: the lemmas S2N_HSL_KEEPO_* of             *)
(* s2n_hsl_keep.ml), through facts for any state with the same list that   *)
(* the proof establishes before the call.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_check_io_status_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;

let S2N_IMW_SMADDR = prove
 (`!(b:int64) i k. i < 4294967296
     ==> word_add (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))
         (word k) = word_add b (word(24 * i + k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_zx (word i:int32):int64 = word i` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `i MOD 2 EXP 32 = i` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[]; REFL_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `2 EXP 3 * (i + 2 EXP 1 * i) = 24 * i` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]);;

let S2N_IMW_SMADDR0 = prove
 (`!(b:int64) i. i < 4294967296
     ==> word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3) =
         word_add b (word(24 * i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `i:num`; `0`] S2N_IMW_SMADDR) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

(* the facts of the entry i of the table of the state machine, in the forms  *)
(* that the loads of the code have: base b, and the zero-extended index      *)
let S2N_IMW_SM_FACTS = prove
 (`!(s:armstate) (b:int64) pc i.
     read (memory :> bytes(b,504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\ i < 21
     ==> read (memory :> bytes8 (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))) s =
         word(tls13_sm_record_type_gcc13_O2 i) /\
         read (memory :> bytes8 (word_add (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))
           (word 1))) s = word(tls13_sm_message_type_gcc13_O2 i) /\
         read (memory :> bytes8 (word_add (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))
           (word 2))) s = word(tls13_sm_writer_gcc13_O2 i) /\
         read (memory :> bytes64 (word_add (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))
           (word 8))) s = tls13_sm_handler_gcc13_O2 pc i 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `s:armstate`;
                 `b:int64`; `pc:num`; `i:num`]
         TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i < 4294967296` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `i < 21` then MP_TAC th else NO_TAC)
    THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_IMW_SMADDR; S2N_IMW_SMADDR0] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SIMP_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_L176_BUFS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> s2n_int_bufs conn live h s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_int_core] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_L176_IO_NUM = prove
 (`!conn (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s
     ==> val(read (memory :> bytes32 (word_add conn (word 1896))) s) <=
         val(read (memory :> bytes32 (word_add conn (word 1900))) s) /\
         val(read (memory :> bytes32 (word_add conn (word 1900))) s) <=
         val(read (memory :> bytes32 (word_add conn (word 1904))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_bufs; ALL; s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_L176_BYTELIST_NIL = prove
 (`!(a:int64) n (s:armstate). read (memory :> bytelist(a,n)) s = [] ==> n = 0`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; NOT_CONS_NIL;
              NOT_SUC]);;

(* the high water mark of handshake.io from the state of the invariant      *)
let S2N_IMW_L176_HWM = prove
 (`!conn (fl:tls_ev list) (hb:byte list) (s:armstate).
     s2n_srv_io_state conn fl hb s /\
     (fl = [EvCcs F] ==> s2n_srv_io_ccs conn s) /\
     val(read (memory :> bytes32 (word_add conn (word 1896))) s) <=
     val(read (memory :> bytes32 (word_add conn (word 1900))) s) /\
     val(read (memory :> bytes32 (word_add conn (word 1900))) s) <=
     val(read (memory :> bytes32 (word_add conn (word 1904))) s)
     ==> (fl = [] /\ hb = []
          ==> read (memory :> bytes32 (word_add conn (word 1904))) s =
              word 0) /\
         (!m. fl = [EvMsg F m] /\ ~(m = [])
              ==> ~(read (memory :> bytes32 (word_add conn (word 1904))) s =
                    word 0)) /\
         (fl = [EvCcs F]
          ==> ~(read (memory :> bytes32 (word_add conn (word 1904))) s =
                word 0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_io_state; s2n_srv_io_ccs; s2n_srv_hs_in;
              s2n_srv_io_sending; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `hb:byte list = []` then SUBST_ALL_TAC th else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `fl:tls_ev list = []`
      then STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `fl:tls_ev list = []`))
      else NO_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_IMW_L176_BYTELIST_NIL o
      check (fun th -> is_eq(concl th) && rand(concl th) = `[]:byte list`))
        THEN
    DISCH_TAC THEN
    S2N_IMW_ARITH_FROM
     [`val(read (memory :> bytes32 (word_add conn (word 1896))) s) = 0`;
      `val(read (memory :> bytes32 (word_add conn (word 1900))) s) =
       val(read (memory :> bytes32 (word_add conn (word 1904))) s)`;
      `val(read (memory :> bytes32 (word_add conn (word 1900))) s) -
       val(read (memory :> bytes32 (word_add conn (word 1896))) s) = 0`];
    X_GEN_TAC `m:byte list` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) then
        STRIP_ASSUME_TAC(MATCH_MP (SPEC `m:byte list` th)
                           (ASSUME `fl = [EvMsg F m]`))
      else NO_TAC) THEN
    SUBGOAL_THEN `~(LENGTH(m:byte list) = 0)` ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_EQ_NIL] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    S2N_IMW_ARITH_FROM
     [`val(read (memory :> bytes32 (word_add conn (word 1900))) s) <=
       val(read (memory :> bytes32 (word_add conn (word 1904))) s)`;
      `val(read (memory :> bytes32 (word_add conn (word 1900))) s) =
       LENGTH(m:byte list)`;
      `~(LENGTH(m:byte list) = 0)`];
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `fl:tls_ev list = [EvCcs F]`
      then STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `fl:tls_ev list = [EvCcs F]`))
      else NO_TAC) THEN
    SUBGOAL_THEN `LENGTH [word 1:byte] = 1` ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH; ARITH]; ALL_TAC] THEN
    S2N_IMW_ARITH_FROM
     [`val(read (memory :> bytes32 (word_add conn (word 1900))) s) <=
       val(read (memory :> bytes32 (word_add conn (word 1904))) s)`;
      `val(read (memory :> bytes32 (word_add conn (word 1900))) s) =
       LENGTH [word 1:byte]`;
      `LENGTH [word 1:byte] = 1`]]);;

let S2N_IMW_L176_CCSIO = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> (tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_inv] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMW_L176_REL_FL = prove
 (`!g gF. s2n_imw_rel g gF
          ==> tls_g_fl gF = [] \/ (?m. tls_g_fl gF = [EvMsg F m]) \/
              tls_g_fl gF = [EvCcs F]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imw_rel] THEN STRIP_TAC THEN
  ASM_MESON_TAC[]);;

(* the high water mark of handshake.io is zero iff nothing is in flight     *)
let S2N_IMW_L176_FLHWM = prove
 (`!P cfg g gF (iohwm:int32).
     s2n_imw_rel g gF /\ tls_inv_abs P cfg gF /\
     (tls_g_fl gF = [] ==> tls_g_hb gF = []) /\
     (tls_g_fl gF = [] /\ tls_g_hb gF = [] ==> iohwm = word 0) /\
     (!m. tls_g_fl gF = [EvMsg F m] /\ ~(m = []) ==> ~(iohwm = word 0)) /\
     (tls_g_fl gF = [EvCcs F] ==> ~(iohwm = word 0))
     ==> (iohwm = word 0 <=> tls_g_fl gF = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:tls_ghost`; `gF:tls_ghost`] S2N_IMW_L176_REL_FL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `gF:tls_ghost`]
         S2N_IMW_FLIGHT_NONNIL) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  MESON_TAC[NOT_CONS_NIL]);;

let S2N_IMW_L176_REL_MID = prove
 (`!g g1. s2n_imw_rel g g1 /\ ~(tls_g_fl g1 = []) ==> s2n_imw_mid g g1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imw_rel; s2n_imw_mid] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `e:tls_ev` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_IMW_L176_FLIGHT_MSG = prove
 (`!t mn tr m.
     (t = 35 \/ t = 51) /\ mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
     s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvMsg F m]) /\
     tls13_sm_writer_gcc13_O2
       (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83
     ==> tls13_sm_record_type_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) = 22`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`t:num`; `mn:num`; `tr:tls_ev list`; `EvMsg F m`]
               S2N_IMW_ENTRY_FLIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[distinctness "tls_ev"] THEN MESON_TAC[]);;

let S2N_IMW_L176_FLIGHT_CCS = prove
 (`!t mn tr.
     (t = 35 \/ t = 51) /\ mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
     s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvCcs F]) /\
     tls13_sm_writer_gcc13_O2
       (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83
     ==> tls13_sm_record_type_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) = 20`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`t:num`; `mn:num`; `tr:tls_ev list`; `EvCcs F`]
               S2N_IMW_ENTRY_FLIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[distinctness "tls_ev"] THEN MESON_TAC[]);;

let S2N_IMW_BYTE_ZX3 = prove
 (`!x:byte. word_subword
              (word_subword
                 (word_zx (word_zx (word_zx x:int32):int64):int32)
                 (0,16):int16) (0,8):byte = x`,
  GEN_TAC THEN BITBLAST_TAC);;

(* a 32-bit word with a given value *)
let S2N_IMW_L176_VAL_WORD = prove
 (`!(x:int32) n. val x = n ==> x = word n`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL]);;

let S2N_IMW_L176_VAL2 = prove
 (`val(word 2:int32) = 2`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the parts of the invariant of the drivers that sinv does not have        *)
let S2N_IMW_L176_DRVONLY_OF_INV = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> s2n_imw_drvonly P cfg conn g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_imw_drvonly] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the records written carry the trace when nothing is in flight (the       *)
(* change_cipher_spec record that the handler makes is not written yet)      *)
let S2N_IMW_L176_RO_OF_INV = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     tls_g_fl g = []
     ==> tls_ro_ok F (tls_items T [] (tls_g_tr g)) (tls_g_ro g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; tls_inv_abs; tls_inv_st;
              tls_srv_view] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> has_const_named "tls_ro_ok" (concl th))) THEN
  ASM_REWRITE_TAC[APPEND_NIL]);;

(* the pending input of the invariant inside a call *)
let S2N_IMW_L176_SINV_PENDING = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> s2n_srv_pending_in_h conn (tls_g_ri g) (tls_g_rest g) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_inv_send_in; s2n_srv_mem_in] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the head of the ghost state with a ccs record in flight *)
let S2N_IMW_L176_HEAD_CCS = prove
 (`!P cfg g.
     tls_g_hb g = [] /\ tls_g_fl g = []
     ==> tls_head_ok P cfg
           (TlsGhost (tls_g_ss g) (tls_g_tr g) [EvCcs F] (tls_g_ri g)
                     (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
                     (tls_g_inp g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[tls_g_hb]) ASSUME_TAC)
  THEN REWRITE_TAC[tls_head_ok; tls_hb; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
                   tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `EvCcs F` THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* the result of s2n_connection_check_io_status at state sv: split on the    *)
(* condition of its conditional (open: 1, closed: 0) and resolve X0         *)
let S2N_IMW_L176_IO_SPLIT_TAC (sv:term) =
  W(fun (asl,w) ->
    let x0 = mk_comb(`read X0`,sv) in
    let x0th = snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && lhand c = x0 && is_cond(rand c)) asl) in
    let (c,_) = dest_cond(rand(concl x0th)) in
    let resolve cc =
      FIRST_ASSUM(fun cth ->
        if concl cth = cc then
          FIRST_X_ASSUM(fun th ->
            if concl th = concl x0th then ASSUME_TAC(REWRITE_RULE[cth] th)
            else NO_TAC)
        else NO_TAC) in
    ASM_CASES_TAC c THENL [resolve c; resolve (mk_neg c)]);;

let s2n_imw_l176_newstmt =
  let vs,b = strip_forall S2N_IMW_L176_STMT in
  let h,c = dest_imp b in
  list_mk_forall(vs,mk_imp(mk_conj(h,`t0 < 4294967296 /\ m0 <
    4294967296`),c));;

(* pure facts about the numbers of the position, from the invariant at s0 *)
let S2N_IMW_L176_NUM_TAC =
  SUBGOAL_THEN `val(word t0:int32) = t0 /\ val(word m0:int32) = m0`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `t0 < 4294967296` then
        FIRST_ASSUM(fun th2 ->
          if concl th2 = `m0 < 4294967296` then
            CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
            CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC
          else NO_TAC)
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `t0 < 256 /\ m0 < 30` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `val(read (memory :> bytes32 (word_add conn (word 2028)))
        s0) < 256`
      then
        FIRST_ASSUM(fun th2 ->
          if concl th2 = `val(read (memory :> bytes32 (word_add conn (word
            2032))) s0) < 30`
          then
            FIRST_ASSUM(fun e1 ->
              if concl e1 = `read (memory :> bytes32 (word_add conn (word
                2028))) s0 = word t0`
              then
                FIRST_ASSUM(fun e2 ->
                  if concl e2 = `read (memory :> bytes32 (word_add conn (word
                    2032))) s0 = word m0`
                  then
                    FIRST_ASSUM(fun v ->
                      if concl v = `val(word t0:int32) = t0 /\ val(word
                        m0:int32) = m0`
                      then
                        MP_TAC(REWRITE_RULE[e1] th) THEN
                        MP_TAC(REWRITE_RULE[e2] th2) THEN
                        REWRITE_TAC[CONJUNCT1 v; CONJUNCT2 v] THEN
                        REPEAT DISCH_TAC THEN CONJ_TAC THEN FIRST_ASSUM
                          ACCEPT_TAC
                      else NO_TAC)
                  else NO_TAC)
              else NO_TAC)
          else NO_TAC)
      else NO_TAC);
    ALL_TAC];;

(* the measure in numbers (the fields at s0 are those of the lemma)          *)
let S2N_IMW_L176_MEAS_TAC =
  SUBGOAL_THEN `32 * LENGTH(tls_g_inp gF) + (32 - val(word m0:int32)) = n`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_drv_measure conn gF (s0:armstate) = n` then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s0 =
                    word m0` then REWRITE_TAC[e] else NO_TAC) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC];;

(* from the invariant at s0: the three implications about the high water    *)
(* mark of handshake.io (state-free, for the ghost iohwm)                    *)
let S2N_IMW_L176_HWM_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s0:armstate`) asl) in
    let bufs = MATCH_MP S2N_IMW_L176_BUFS inv in
    let ionum = MATCH_MP S2N_IMW_L176_IO_NUM bufs in
    let ccs = MATCH_MP S2N_IMW_L176_CCSIO inv in
    let iost = snd(find (fun (_,th) ->
      has_const_named "s2n_srv_io_state" (concl th) &&
      rand(concl th) = `s0:armstate`) asl) in
    let geq = S2N_IMW_ghost_eqs asl in
    let th = MATCH_MP
      (SPECL [`conn:int64`; `tls_g_fl gF`; `tls_g_hb gF`; `s0:armstate`]
         S2N_IMW_L176_HWM) (CONJ iost (CONJ ccs ionum)) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE geq th)));;

(* HB_NIL for the state after the flush (nothing in flight, outside the     *)
(* exit classes): no handshake bytes pend, and no second Finished           *)
let S2N_IMW_L176_HB_TAC =
  W(fun (asl,w) ->
    let find_s0 f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let e2028 = find_s0 (fun c -> c =
      `read (memory :> bytes32 (word_add conn (word 2028))) s0 = word t0`)
    and e2032 = find_s0 (fun c -> c =
      `read (memory :> bytes32 (word_add conn (word 2032))) s0 = word m0`)
    and e2060 = find_s0 (fun c -> c =
      `read (memory :> bytes32 (word_add conn (word 2060))) s0 = word 2`)
    and vth = find_s0 (fun c ->
      c = `val(word t0:int32) = t0 /\ val(word m0:int32) = m0`) in
    let v2 = CONV_RULE(RAND_CONV NUM_REDUCE_CONV)
      (REWRITE_CONV[VAL_WORD; DIMINDEX_32] `val(word 2:int32)`) in
    let rw = [e2028; e2032; e2060; CONJUNCT1 vth; CONJUNCT2 vth; v2] in
    let is_imp_with a1 c = is_imp c && lhand c = a1 in
    let a60 = `val (read (memory :> bytes32 (word_add conn (word 2060))) s0)
               = 2` in
    let fields = find_s0 (fun c -> is_imp_with a60 c &&
      can (find_term (fun t -> t = `35`)) c)
    and lenf = find_s0 (fun c -> is_imp_with a60 c &&
      can (find_term (fun t -> t = `LENGTH:(num list)->num`)) c)
    and relf = find_s0 (fun c ->
      match c with
        Comb(Comb(Comb(Comb(Const("s2n_rel_progress",_),_),_),_),_) -> true
      | _ -> false)
    and flposf = find_s0 (fun c ->
      is_imp c && lhand c = `~(tls_g_fl gF = [])` &&
      can (find_term (fun t -> t = `s2n_rel_progress`)) c) in
    let fields' = REWRITE_RULE rw fields
    and lenf' = REWRITE_RULE rw lenf
    and relf' = REWRITE_RULE rw relf
    and flposf' = REWRITE_RULE rw flposf in
    MAP_EVERY ASSUME_TAC ([fields'; relf'; flposf'] @ CONJUNCTS lenf') THEN
    SUBGOAL_THEN
     `tls_g_fl gF = []
      ==> tls_g_hb gF = [] /\
          ~(tls_nfin (tls_ev_msgs (tls_g_tr gF)) = 2)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MATCH_MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `gF:tls_ghost`; `t0:num`;
                          `m0:num`] S2N_IMW_HB_NIL) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

(* the iteration is already in an exit class: the escape at the entry state *)
let S2N_IMW_L176_EXIT_TAC =
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[s2n_drv_escape] THEN EXISTS_TAC `gF:tls_ghost` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TLS_STEP_ADV; tls_oc_post] THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMW_REL_ADV THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[]];;

let S2N_IMW_L176_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN REWRITE_TAC[s2n_imw_regs] THEN
  GHOST_INTRO_TAC `pause8:byte`
    `read (memory :> bytes8 (word_add conn (word 2056)))` THEN
  GHOST_INTRO_TAC `iohwm:int32`
    `read (memory :> bytes32 (word_add conn (word 1904)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_SLOTS_TAC THEN S2N_IMW_CONTRACTS_TAC;;

let S2N_IMW_L176_PRE1_TAC =
  S2N_IMW_L176_START_TAC THEN S2N_IMW_FACTS_TAC THEN S2N_IMW_HEAP_TAC THEN
  S2N_IMW_ENV_ASSUME_TAC THEN S2N_IMW_L176_NUM_TAC THEN
  S2N_IMW_L176_MEAS_TAC THEN S2N_IMW_L176_HWM_TAC THEN
  ASM_CASES_TAC `tls_srv_exit (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps)
                   cfg (tls_g_R gF) (tls_g_S gF)` THENL
   [S2N_IMW_L176_EXIT_TAC; ALL_TAC] THEN
  S2N_IMW_L176_HB_TAC THEN
  SUBGOAL_THEN `(iohwm:int32) = word 0 <=> tls_g_fl gF = []` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`; `gF:tls_ghost`;
                        `iohwm:int32`] S2N_IMW_L176_FLHWM) THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_imp c && lhand c = `tls_g_fl gF = []` &&
         is_conj(rand c) && lhand(rand c) = `tls_g_hb gF = []`
      then ACCEPT_TAC(DISCH `tls_g_fl gF = []` (CONJUNCT1(UNDISCH th)))
      else NO_TAC));
    ALL_TAC] THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_INV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`gF:tls_ghost`;
           "h",`h:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_inv")] THEN
  ARM_STEPS_TAC ex (1--3) THEN
  SUBGOAL_THEN
   `nonoverlapping (conn:int64,4280)
      (word_sub (word_sub stackpointer (word 128)) (word 48):int64,48)`
   ASSUME_TAC THENL [S2N_IMW_WIN_APART_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC ex [4] THEN
  SUBGOAL_THEN `read W1 s4 = word 2:int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `word 2:int32`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__read_closed))) s`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__write_closed))) s`;
     `read (memory :> bytes8 (word_add conn
        (word s2n_connection__actual_protocol_version))) s`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__mode))) s`;
     `read (memory :> bytes8 (word_add conn
        (word s2n_connection__client_protocol_version))) s`;
     `read (memory :> bytes8 (word_add conn
        (word s2n_connection__server_protocol_version))) s`;
     `pc:num`; `read X30 s`; `read SP s`] 5 THEN
  S2N_IMW_NEST_NORM_TAC THEN S2N_IMW_L176_IO_SPLIT_TAC `s5:armstate`;;

(* the registers set by an adrp and an add of the image's addresses: the     *)
(* simulation gives word_add (word pc) (word n), the facts word(pc + n)      *)
let S2N_IMW_PCNORM_TAC (sv:term) (regs:term list) =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && mem (lhand c) (map (fun r -> list_mk_icomb "read" [r;sv])
      regs)
    then CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
           (REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC] th)
    else th);;

let S2N_IMW_L176_OPEN1_TAC =
  ARM_STEPS_TAC ex (6--8) THEN
  S2N_PC_TAC [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64;
              ARITH] THEN
  ARM_STEPS_TAC ex (9--23) THEN
  MP_TAC(SPECL [`pc:num`; `word m0:int32`; `word t0:int32`; `s23:armstate`]
         S2N_IMW_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if concl th = `m0 < 30` then MP_TAC th
                          else NO_TAC) THEN ARITH_TAC;
    FIRST_ASSUM(fun th ->
      if concl th = `val(word t0:int32) = t0 /\ val(word m0:int32) = m0`
      then DISCH_THEN(fun e -> ASSUME_TAC(REWRITE_RULE[CONJUNCT1 th;
                                                       CONJUNCT2 th] e))
      else NO_TAC)];;

let S2N_IMW_L176_OPEN2_TAC =
  ABBREV_TAC `i = EL m0 (tls13_handshake_row_gcc13_O2 t0)` THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN
    FIRST_ASSUM(fun th -> if concl th = `m0 < 30` then MP_TAC th
                          else NO_TAC) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s26:armstate`; `word(pc + 1140240):int64`; `pc:num`;
                 `i:num`] S2N_IMW_SM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MAP_EVERY ASSUME_TAC o
    CONJUNCTS)];;

(* the entry of the table of handshakes and the fields of the entry i of the *)
(* state machine at the state sv (the stores of the iteration drop the facts *)
(* about the symbolic addresses: derive them right before the loads)         *)
let S2N_IMW_L176_ENTRY_AT (sv:term) =
  MP_TAC(SPECL [`pc:num`; `word m0:int32`; `word t0:int32`; sv]
         S2N_IMW_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if concl th = `m0 < 30` then MP_TAC th
                          else NO_TAC) THEN ARITH_TAC;
    FIRST_ASSUM(fun th ->
      if concl th = `val(word t0:int32) = t0 /\ val(word m0:int32) = m0`
      then DISCH_THEN(fun e -> ASSUME_TAC(REWRITE_RULE[CONJUNCT1 th;
                                                       CONJUNCT2 th;
                                           ] e))
      else NO_TAC)];;

let S2N_IMW_L176_SM_AT (sv:term) =
  MP_TAC(ISPECL [sv; `word(pc + 1140240):int64`; `pc:num`; `i:num`]
         S2N_IMW_SM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MAP_EVERY ASSUME_TAC o
    CONJUNCTS)];;

(* the open case up to the test of the high water mark (offset 776)          *)
let S2N_IMW_L176_OPEN_TAC =
  S2N_IMW_L176_OPEN1_TAC THEN
  ARM_STEPS_TAC ex (24--26) THEN
  S2N_IMW_L176_OPEN2_TAC THEN
  ARM_STEPS_TAC ex (27--35) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (36--38) THEN
  S2N_IMW_PCNORM_TAC `s38:armstate` [`X0`;`X1`] THEN
  ARM_STEPS_TAC ex (39--44) THEN
  S2N_IMW_L176_ENTRY_AT `s44:armstate` THEN
  ARM_STEPS_TAC ex (45--48) THEN
  S2N_IMW_L176_SM_AT `s48:armstate` THEN
  ARM_STEPS_TAC ex [49];;

let S2N_IMW_L176_A_TAC =
  SUBGOAL_THEN `~(tls_g_fl gF = [])` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `(iohwm:int32) = word 0 <=> tls_g_fl gF = []`
      then MP_TAC th else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `~((iohwm:int32) = word 0)` then MP_TAC th else NO_TAC)
        THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex [50] THEN
  S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0];;

(* the record type of the entry i when the event etm is in flight *)
let S2N_IMW_L176_EF_TAC (flem:thm) (etm:term) (margs:term list) =
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let tdisj = find (fun c -> c = `t0 = 35 \/ t0 = 51`)
    and lenth = find (fun c -> c = `m0 < LENGTH (tls13_handshake_gcc13_O2 t0)`)
    and flpos = find (fun c -> is_imp c && lhand c = `~(tls_g_fl gF = [])` &&
                      can (find_term (fun t -> t = `s2n_rel_progress`)) c &&
                      can (find_term (fun t -> t = `t0:num`)) c)
    and nofl = find (fun c -> c = `~(tls_g_fl gF = [])`)
    and fleq = find (fun c -> c = mk_eq(`tls_g_fl
      gF`,mk_list([etm],`:tls_ev`)))
    and wr = find (fun c -> c = `tls13_sm_writer_gcc13_O2 i = 83`)
    and ieq = find (fun c ->
      c = `EL m0 (tls13_handshake_row_gcc13_O2 t0) = i`) in
    let relp = REWRITE_RULE[fleq] (MP flpos nofl) in
    let wr' = REWRITE_RULE[SYM ieq] wr in
    let th = MP (SPECL ([`t0:num`; `m0:num`; `tls_g_tr gF`] @ margs) flem)
                (CONJ tdisj (CONJ lenth (CONJ relp wr'))) in
    ASSUME_TAC (REWRITE_RULE[ieq] th));;

let s2n_imw_l176_l928_il =
  s2n_imw_ilist S2N_IMW_L928
   ["P",imwP; "g1",`gF:tls_ghost`; "h1",`h:H`];;

(* the facts of the state at offset 928 for L928: X20, the invariant, the  *)
(* heap, the measure and the pure facts about the ghost state              *)
let S2N_IMW_L176_A_STATE_TAC (sv:term) (recct:term) =
  SUBGOAL_THEN `s2n_imw_mid g gF` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_L176_REL_MID THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && lhand c = mk_comb(`read X20`,sv)
    then ASSUME_TAC(CONV_RULE(RAND_CONV WORD_REDUCE_CONV)
                      (REWRITE_RULE[ASSUME recct] th))
    else NO_TAC) THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV sv THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`heap_repr:H->armstate->bool`,`h:H`),sv))
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(list_mk_comb(`s2n_drv_measure`,
           [`conn:int64`;`gF:tls_ghost`;sv]),`n:num`))
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = mk_eq(mk_comb(`read (memory :> bytes32 (word_add conn (word
        2032)))`,sv),`word m0:int32`)
      then REWRITE_TAC[e] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `32 * LENGTH(tls_g_inp gF) + (32 - val(word m0:int32)) = n`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC];;

(* the case split on the event in flight (a message or the ccs record)      *)
let S2N_IMW_L176_A_SPLIT_TAC =
  MP_TAC(SPECL [`g:tls_ghost`; `gF:tls_ghost`] S2N_IMW_L176_REL_FL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (fun th -> FIRST_ASSUM(fun nf -> if concl nf = `~(tls_g_fl gF = [])` then
                 MP_TAC(REWRITE_RULE[th] nf) else NO_TAC) THEN REWRITE_TAC[])
    (DISJ_CASES_THEN2 (X_CHOOSE_THEN `m:byte list` ASSUME_TAC) ASSUME_TAC));;

let S2N_IMW_L176_A_MSG_TAC =
  S2N_IMW_L176_EF_TAC S2N_IMW_L176_FLIGHT_MSG `EvMsg F m` [`m:byte list`] THEN
  S2N_IMW_L176_A_STATE_TAC `s50:armstate`
    `tls13_sm_record_type_gcc13_O2 i = 22` THEN
  SUBGOAL_THEN `((?m'. EvMsg F m = EvMsg F m') /\ 22 = 22 \/
                 EvMsg F m = EvCcs F /\ 22 = 20)` ASSUME_TAC THENL
   [DISJ1_TAC THEN CONJ_TAC THENL [EXISTS_TAC `m:byte list` THEN REFL_TAC;
                                   REFL_TAC];
    ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L928)
    (s2n_imw_ilist S2N_IMW_L928
       ["P",imwP; "g1",`gF:tls_ghost`; "h1",`h:H`; "e",`EvMsg F m`;
        "ct",`22`]) 51;;

let S2N_IMW_L176_A_CCS_TAC =
  S2N_IMW_L176_EF_TAC S2N_IMW_L176_FLIGHT_CCS `EvCcs F` [] THEN
  S2N_IMW_L176_A_STATE_TAC `s50:armstate`
    `tls13_sm_record_type_gcc13_O2 i = 20` THEN
  SUBGOAL_THEN `((?m. EvCcs F = EvMsg F m) /\ 20 = 22 \/
                 EvCcs F = EvCcs F /\ 20 = 20)` ASSUME_TAC THENL
   [DISJ2_TAC THEN CONJ_TAC THEN REFL_TAC; ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L928)
    (s2n_imw_ilist S2N_IMW_L928
       ["P",imwP; "g1",`gF:tls_ghost`; "h1",`h:H`; "e",`EvCcs F`;
        "ct",`20`]) 51;;

(* check_io_status returned 0: the closed connection (offset 1360) *)
let S2N_IMW_L176_CLOSED_TAC =
  ARM_STEPS_TAC ex [6] THEN
  S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s6:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s6:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s6:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    MAP_EVERY ASSUME_TAC
      [el 0 parts; el 2 parts; el 3 parts; el 4 parts]) THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L1360)
    (s2n_imw_ilist S2N_IMW_L1360 ["P",imwP; "gF",`gF:tls_ghost`]) 7;;

(* no handshake bytes in flight: the entry of the table at the position     *)
(* (S2N_ENT_SEND): nothing in flight, no bytes pending                     *)
let S2N_IMW_L176_B_PURE_TAC =
  SUBGOAL_THEN `tls_g_fl gF = []` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `(iohwm:int32) = word 0 <=> tls_g_fl gF = []`
      then MP_TAC th else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `(iohwm:int32) = word 0` then MP_TAC th else NO_TAC) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let hbimp = find (fun c ->
      c = `tls_g_fl gF = []
           ==> tls_g_hb gF = [] /\ ~(tls_nfin (tls_ev_msgs (tls_g_tr gF)) =
             2)`)
    and flnil = find (fun c -> c = `tls_g_fl gF = []`)
    and absth = find (fun c ->
      c = `tls_inv_abs (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg
        gF`)
    and tdisj = find (fun c -> c = `t0 = 35 \/ t0 = 51`)
    and lenth = find (fun c -> c = `m0 < LENGTH (tls13_handshake_gcc13_O2 t0)`)
    and relp = find (fun c -> c = `s2n_rel_progress 2 t0 m0 (tls_g_tr gF)`)
    and wr = find (fun c -> c = `tls13_sm_writer_gcc13_O2 i = 83`)
    and ieq = find (fun c ->
      c = `EL m0 (tls13_handshake_row_gcc13_O2 t0) = i`) in
    let hbf = MP hbimp flnil in
    let wr' = REWRITE_RULE[SYM ieq] wr in
    let es = MP (SPECL [imwP; `cfg:tls_cfg`; `gF:tls_ghost`; `t0:num`;
                        `m0:num`] S2N_ENT_SEND)
                (end_itlist CONJ [absth; flnil; tdisj; lenth; relp; wr']) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS hbf @ [REWRITE_RULE[ieq] es]));;

(* the registers X20 (the record type) as a numeral *)
let S2N_IMW_L176_X20_TAC (sv:term) (recct:term) =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && lhand c = mk_comb(`read X20`,sv)
    then ASSUME_TAC(CONV_RULE(RAND_CONV WORD_REDUCE_CONV)
                      (REWRITE_RULE[ASSUME recct] th))
    else NO_TAC);;

let s2n_imw_wh_il = s2n_imw_ilist S2N_IMW_WRITE_HEADER
  ["n",`130832`; "stackpointer",`read SP s`; "returnaddress",`read X30 s`;
   "P",imwP; "g",`gF:tls_ghost`; "h",`h:H`;
   "mt",`word(tls13_sm_message_type_gcc13_O2 i):byte`;
   "kepto",`kepto:num list`;
   "ht",`read (memory :> bytes32 (word_add conn (word 2028))) s`;
   "mn",`read (memory :> bytes32 (word_add conn (word 2032))) s`;
   "sm",`read (memory :> bytes32 (word_add conn (word 2060))) s`];;

let s2n_imw_wh_lits =
  `[(word_sub stackpointer (word(sk + 130960)):int64),sk + 130832;
    (tlsb:int64),libs2n_tls_size]`;;

(* the call of s2n_handshake_write_header (offset 1316) *)

(* the bounds of the callback window as the context has them: the            *)
(* conjunction of the statement or its two parts (the environment gives      *)
(* 256 <= cbw)                                                               *)
let S2N_IMW_L176_CBW_TAC =
  FIRST [S2N_IMW_ARITH_FROM [`(256 <= cbw /\ cbw <= 120000)`];
         S2N_IMW_ARITH_FROM [`256 <= cbw`; `cbw <= 120000`]];;

let S2N_IMW_L176_WH_TAC =
  S2N_IMW_L176_SM_AT `s52:armstate` THEN
  ARM_STEPS_TAC ex (53--54) THEN ARM_STEPS_TAC ex [55] THEN
  S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s55:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s55:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  SUBGOAL_THEN
   `read (W1 :> bottom_16 :> bottom_8) s55 =
    word(tls13_sm_message_type_gcc13_O2 i):byte` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                bottom_16; bottom_8; bottomhalf; READ_SUBWORD; DIMINDEX_16;
                DIMINDEX_8] THEN
    ASM_REWRITE_TAC[S2N_IMW_BYTE_ZX3];
    ALL_TAC] THEN
  ABBREV_TAC `kepto:num list = s2n_hsl_keepo conn s55` THEN
  SUBGOAL_THEN `EL 4 kepto = 0 /\ EL 5 kepto = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `s2n_hsl_keepo conn s55 = kepto` then
        SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[s2n_hsl_keepo] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[VAL_WORD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `cbw <= 130832` ASSUME_TAC THENL
   [S2N_IMW_L176_CBW_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `128 + cbw <= 130832` ASSUME_TAC THENL
   [S2N_IMW_L176_CBW_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `208 <= sk + 130832` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  S2N_IMW_ENV_AT 130832 128 THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imw_wh_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMW_WRITE_HEADER) s2n_imw_wh_il 56 THEN
  S2N_IMW_SLOT_FACTS_DROP;;

(* after the lift: the label lemma L1320 *)
let S2N_IMW_L176_B1_TAIL_TAC =
  SUBGOAL_THEN `s2n_drv_measure conn gF (s56:armstate) = n` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s56 =
                    word m0` then REWRITE_TAC[e] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `32 * LENGTH(tls_g_inp gF) + (32 - val(word m0:int32)) = n`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L1320)
    (s2n_imw_ilist S2N_IMW_L1320
       ["P",imwP; "gF",`gF:tls_ghost`; "i",`EL m0 (tls13_handshake_row_gcc13_O2
         t0)`;
        "kepto",`kepto:num list`]) 57;;

(* the change_cipher_spec entry: up to the call of the handler (offset 844) *)
let S2N_IMW_L176_C_PRE_TAC =
  S2N_IMW_L176_X20_TAC `s49:armstate` `tls13_sm_record_type_gcc13_O2 i = 20`
    THEN
  ARM_STEPS_TAC ex (50--55) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (56--58) THEN
  S2N_IMW_PCNORM_TAC `s58:armstate` [`X0`;`X4`] THEN
  ARM_STEPS_TAC ex (59--61) THEN
  S2N_IMW_L176_ENTRY_AT `s61:armstate` THEN
  ARM_STEPS_TAC ex (62--65) THEN
  S2N_IMW_L176_SM_AT `s65:armstate` THEN
  ARM_STEPS_TAC ex (66--67);;

(* the call of the handler of the change_cipher_spec record (blr at offset   *)
(* 844, step 67) through the contract of the bundle                          *)
let S2N_IMW_L176_C_CALL_TAC =
  (* the target of the call *)
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let hoff = find (fun c ->
      c = `tls13_sm_handler_offset_gcc13_O2 i 0 = 321636`) in
    let nz = EQF_INTRO(ARITH_RULE `~(321636 = 0)`) in
    let norm th =
      REWRITE_RULE[COND_CLAUSES; nz]
        (REWRITE_RULE[tls13_sm_handler_gcc13_O2; hoff] th) in
    RULE_ASSUM_TAC(fun th ->
      let c = concl th in
      if is_eq c && (lhand c = `read PC s67` || lhand c = `read X1 s67`)
      then norm th else th)) THEN
  S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s67:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s67:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  (* the invariant inside a call, the empty handshake.io, the room *)
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let inv = find (fun c -> has_const_named "s2n_drv_inv" c &&
                             rand c = `s67:armstate`)
    and flnil = find (fun c -> c = `tls_g_fl gF = []`)
    and hbnil = find (fun c -> c = `tls_g_hb gF = []`)
    and nfin = find (fun c ->
      c = `~(tls_nfin (tls_ev_msgs (tls_g_tr gF)) = 2)`) in
    let th = MATCH_MP (SPEC_ALL S2N_IMW_CCS_PRE)
               (end_itlist CONJ [inv; flnil; hbnil; nfin]) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s67:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    MAP_EVERY ASSUME_TAC [el 2 parts; el 3 parts]) THEN
  ABBREV_TAC `iocont:num = read (memory :> bytes(io,iol)) s67` THEN
  ABBREV_TAC `kepto:num list = s2n_hsl_keepo conn s67` THEN
  SUBGOAL_THEN `EL 4 kepto = 0 /\ EL 5 kepto = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `s2n_hsl_keepo conn s67 = kepto` then
        SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[s2n_hsl_keepo] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[VAL_WORD_0];
    ALL_TAC] THEN
  (* what the state after the call keeps (D9, D10: the list keepo has the    *)
  (* three words of the position and the five words of the input side):    *)
  (* facts for any state with the same keepo, before the call              *)
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let inv = find (fun c -> has_const_named "s2n_drv_inv" c &&
                             rand c = `s67:armstate`) in
    let dparts = CONJUNCTS(REWRITE_RULE[s2n_imw_drvonly]
                   (MATCH_MP S2N_IMW_L176_DRVONLY_OF_INV inv)) in
    MAP_EVERY ASSUME_TAC (tl dparts)) THEN
  SUBGOAL_THEN
   `!s'. s2n_hsl_keepo conn s' = kepto
         ==> read (memory :> bytes32 (word_add conn (word 2028))) s' =
             word t0 /\
             read (memory :> bytes32 (word_add conn (word 2032))) s' =
             word m0 /\
             read (memory :> bytes32 (word_add conn (word 2060))) s' =
             word 2` ASSUME_TAC THENL
   [X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s67:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_WORDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s'. s2n_hsl_keepo conn s' = kepto ==> s2n_srv_in_rel conn s'`
   ASSUME_TAC THENL
   [X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s67:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_IN_REL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s'. s2n_hsl_keepo conn s' = kepto ==> s2n_srv_pos_ok conn s'`
   ASSUME_TAC THENL
   [X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s67:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_POS_OK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s'. s2n_hsl_keepo conn s' = kepto ==> s2n_srv_in_status conn s'`
   ASSUME_TAC THENL
   [X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s67:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_IN_STATUS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ri s'. s2n_hsl_keepo conn s' = kepto /\
            s2n_srv_pending_in_h conn ri (tls_g_rest gF) s'
            ==> s2n_srv_pending_in conn s' = tls_g_rest gF` ASSUME_TAC THENL
   [X_GEN_TAC `ri:tls_rec list` THEN X_GEN_TAC `s':armstate` THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `ri:tls_rec list`; `tls_g_rest gF`;
                  `s67:armstate`; `s':armstate`] S2N_HSL_KEEPO_PENDING_IN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `cbw <= 130624` ASSUME_TAC THENL
   [S2N_IMW_L176_CBW_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `130624 + 128 <= 130960` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  S2N_IMW_ENV_AT 130624 128 THEN
  (* the blindness of the rest to the footprint of the handler *)
  MP_TAC(s2n_imw_spec S2N_IMW_KBLIND_CCS
          ["n",`130624`; "P",imwP; "stackpointer",`word_sub stackpointer (word
            128):int64`;
           "h",`h:H`; "g",`gF:tls_ghost`; "s",`s67:armstate`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE REFL_TAC); ALL_TAC]
     THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "blind_ccs" (CONV_RULE(DEPTH_CONV S2N_IMW_G_WIN_CONV) th));;

let S2N_IMW_L176_SLOT_WIN_N = prove
 (`!(sp:int64) sk k n.
     8 <= k /\ k <= 128 /\ sk + n + 128 <= val sp
     ==> nonoverlapping (word_sub sp (word k),8)
                        (word_sub sp (word(sk + (n + 128))),sk + n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub (sp:int64) (word 128),128)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMW_SLOT_IN_FRAME THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`word_sub (sp:int64) (word 128)`; `sk + n`; `128`]
                 ALLOC_STACK_DISJOINT) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `word_sub (word_sub (sp:int64) (word 128)) (word(sk + n)) =
      word_sub sp (word(sk + (n + 128)))` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(sk + n) + 128 = sk + (n + 128)`] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(MATCH_MP S2N_IMW_NONOV_SYM th))]);;

let S2N_IMW_L176_SLOT_APART_TAC =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST
   [(MATCH_MP_TAC S2N_IMW_SLOT_WIN THEN
     REPEAT CONJ_TAC THEN
     (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC ORELSE
      S2N_IMW_ARITH_FROM [`sk + 130960 <= val(stackpointer:int64)`]));
    W(fun (asl,w) ->
      match w with
        Comb(Comb(Const("nonoverlapping",_),
                  Comb(Comb(Const(",",_),
                    Comb(Comb(Const("word_sub",_),sp),
                         Comb(Const("word",_),k))),
                    _)),
             Comb(Comb(Const(",",_),_),
                  Comb(Comb(Const("+",_),_),nn))) when is_numeral nn ->
          MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
            (ISPECL [sp; `sk:num`; k; nn] S2N_IMW_L176_SLOT_WIN_N)) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN
            (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC ORELSE
             S2N_IMW_ARITH_FROM [`sk + 130960 <= val(stackpointer:int64)`]);
            DISCH_THEN ACCEPT_TAC]
      | _ -> NO_TAC);
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC S2N_IMW_PWIN THEN CONJ_TAC THENL
     [S2N_IMW_SLOT_IN_PWIN_TAC;
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       (MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN FIRST_ASSUM ACCEPT_TAC))]];;

let S2N_IMW_L176_SLOT_FACTS_TAC (lits:term) =
  let ls = dest_list lits in
  MAP_EVERY (fun k ->
    let sl = s2n_imw_slot k in
    MAP_EVERY (fun l ->
      SUBGOAL_THEN
        (mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,sl),l))
        ASSUME_TAC THENL
       [S2N_IMW_L176_SLOT_APART_TAC; ALL_TAC]) ls THEN
    SUBGOAL_THEN
      (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,sl)),
        `regions:(int64#num)list`))
      ASSUME_TAC THENL [S2N_IMW_SLOT_REGIONS_TAC; ALL_TAC])
    S2N_IMW_SLOT_KS;;

let s2n_imw_ccs_lits =
  `[(word_sub stackpointer (word(sk + 130752)):int64),sk + 130624;
    (tlsb:int64),libs2n_tls_size; (ka:int64),kl; (eloc:int64),4]`;;

let S2N_IMW_L176_C_SUB_TAC =
  W(fun (asl,w) ->
    let bundle = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_hyps_impl" (concl th)) asl) in
    let conjs = CONJUNCTS (REWRITE_RULE[s2n_drv_hyps_impl] bundle) in
    let ccs = find (fun th ->
      has_const_named "s2n_hs_ccs_send_contract_rep" (concl th)) conjs in
    let th1 = MP ccs (ARITH_RULE `176 <= sk + 130624`) in
    let th2 = REWRITE_RULE[s2n_hs_ccs_send_contract_rep] th1 in
    S2N_IMW_L176_SLOT_FACTS_TAC s2n_imw_ccs_lits THEN
    S2N_IMW_G_SUB_TAC (ex,th2)
      [`read SP s`; `read X30 s`; `h:H`; `gF:tls_ghost`; `kepto:num list`] 68
    THEN S2N_IMW_SLOT_FACTS_DROP);;

(* the handler failed (X0 = -1): the site 848 of s2n_drv_ufail *)
let S2N_IMW_L176_C_FAIL_TAC =
  SUBGOAL_THEN
   `tls_step (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg fair_r
      fair_w g gF OcFailed` ASSUME_TAC THENL
   [MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
                  `g:tls_ghost`; `gF:tls_ghost`; `gF:tls_ghost`; `OcFailed`]
                 S2N_IMW_REL_STEP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC TLS_STEP_FAILED_REFL THEN FIRST_ASSUM ACCEPT_TAC]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `bit 31 (word 4294967295:int64)` ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  S2N_IMW_G_FINAL_TAC `s68:armstate` THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN REWRITE_TAC[s2n_drv_ufail] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `s2n_negotiate_impl + 848` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_drv_ufail_sites; MEM] THEN CONV_TAC NUM_REDUCE_CONV;
      S2N_IMW_NORM_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[];
    EXISTS_TAC `gF:tls_ghost` THEN ASM_REWRITE_TAC[]];;

let S2N_IMW_L176_REL_MID_CCS = prove
 (`!g gF. s2n_imw_rel g gF /\ tls_g_fl gF = []
          ==> s2n_imw_mid g
                (TlsGhost (tls_g_ss gF) (tls_g_tr gF) [EvCcs F]
                          (tls_g_ri gF) (tls_g_ro gF) (tls_g_R gF)
                          (tls_g_rest gF) (tls_g_S gF) (tls_g_inp gF))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imw_rel; s2n_imw_mid] THEN
  REWRITE_TAC[tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R;
              tls_g_rest; tls_g_S; tls_g_inp] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[NOT_CONS_NIL]);;

let s2n_imw_g1ccs =
  `TlsGhost (tls_g_ss gF) (tls_g_tr gF) [EvCcs F] (tls_g_ri gF) (tls_g_ro gF)
            (tls_g_R gF) (tls_g_rest gF) (tls_g_S gF) (tls_g_inp gF)`;;

(* the success outcome of the handler: the label lemma L848C *)
let S2N_IMW_L176_C_OK_TAC =
  SUBGOAL_THEN (mk_comb(`s2n_imw_mid g`,s2n_imw_g1ccs)) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_L176_REL_MID_CCS THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`tls_g_fl`,s2n_imw_g1ccs),`[EvCcs F]`)) ASSUME_TAC THENL
   [REWRITE_TAC[tls_g_fl]; ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_comb(`s2n_rel_progress`,
      [`2`; `t0:num`; `m0 + 1`;
       mk_comb(mk_comb(`APPEND:tls_ev list->tls_ev list->tls_ev list`,
                       mk_comb(`tls_g_tr`,s2n_imw_g1ccs)),
               mk_comb(`tls_g_fl`,s2n_imw_g1ccs))])) ASSUME_TAC THENL
   [REWRITE_TAC[tls_g_fl; tls_g_tr] THEN
    FIRST_ASSUM(fun ps ->
      if is_forall(concl ps) &&
         can (find_term (fun t -> t = `SendChangeCipherSpec`)) (concl ps)
      then MP_TAC(SPEC `EvCcs F` ps) else NO_TAC) THEN
    REWRITE_TAC[tls_ev_event];
    ALL_TAC];;

(* D9: the fields after the handler (named hypotheses until the contracts   *)
(* keep them), the cursors of out, the measure of the new ghost state       *)
(* the message [1] in handshake.io (the post of the contract of the handler *)
(* of the change_cipher_spec record) is the byte in flight                   *)
let S2N_IMW_L176_MSG_CCS = prove
 (`!conn (s:armstate).
     s2n_srv_io_msg conn [word 1:byte] s ==> s2n_srv_io_ccs conn s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_io_msg; s2n_srv_io_ccs; s2n_srv_io_sending; LET_DEF;
              LET_END_DEF; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_0; LE_0; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_IMW_L176_C_TAIL_TAC =
  SUBGOAL_THEN `s2n_srv_io_ccs conn s68` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_L176_MSG_CCS THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the three words after the handler, and the parts of the invariant of    *)
  (* the drivers that the invariant inside a call does not have (D9, D10)   *)
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let kepost = find (fun c -> c = `s2n_hsl_keepo conn s68 = kepto`)
    and g0 = find (fun c ->
      c = `!s'. s2n_hsl_keepo conn s' = kepto
             ==> read (memory :> bytes32 (word_add conn (word 2028))) s' =
                 word t0 /\
                 read (memory :> bytes32 (word_add conn (word 2032))) s' =
                 word m0 /\
                 read (memory :> bytes32 (word_add conn (word 2060))) s' =
                 word 2`)
    and g1 = find (fun c ->
      c = `!s'. s2n_hsl_keepo conn s' = kepto ==> s2n_srv_in_rel conn s'`)
    and g2 = find (fun c ->
      c = `!s'. s2n_hsl_keepo conn s' = kepto ==> s2n_srv_pos_ok conn s'`)
    and g3 = find (fun c ->
      c = `!ri s'. s2n_hsl_keepo conn s' = kepto /\
                   s2n_srv_pending_in_h conn ri (tls_g_rest gF) s'
                   ==> s2n_srv_pending_in conn s' = tls_g_rest gF`)
    and g4 = find (fun c ->
      c = `!s'. s2n_hsl_keepo conn s' = kepto ==> s2n_srv_in_status conn s'`)
    and sinv = find (fun c -> has_const_named "s2n_srv_inv_send_in" c &&
                              rand c = `s68:armstate`)
    and hbnil = find (fun c -> c = `tls_g_hb gF = []`)
    and flnil = find (fun c -> c = `tls_g_fl gF = []`) in
    let inv0 = find (fun c ->
      (try fst(dest_const(fst(strip_comb c))) = "s2n_drv_inv"
       with Failure _ -> false) && rand c = `s0:armstate`) in
    let ro_ok = MATCH_MP S2N_IMW_L176_RO_OF_INV (CONJ inv0 flnil) in
    (* the read cursor of handshake.io is 0 after the handler (the contract) *)
    let rc0 =
      (try find (fun c -> c = `read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__io__read_cursor))) s68 =
                word 0`)
       with Failure _ ->
         CONJUNCT1(REWRITE_RULE[s2n_srv_io_msg]
           (find (fun c -> c = `s2n_srv_io_msg conn [word 1:byte] s68`)))) in
    let words = MP (SPEC `s68:armstate` g0) kepost in
    let pendh = REWRITE_RULE[tls_g_ri; tls_g_rest]
                  (MATCH_MP S2N_IMW_L176_SINV_PENDING sinv) in
    let pend = MP (SPECL [`tls_g_ri gF`; `s68:armstate`] g3)
                  (CONJ kepost pendh) in
    let inrel = MP (SPEC `s68:armstate` g1) kepost
    and posok = MP (SPEC `s68:armstate` g2) kepost
    and instat = MP (SPEC `s68:armstate` g4) kepost in
    let head = MP (SPECL [imwP; `cfg:tls_cfg`; `gF:tls_ghost`]
                         S2N_IMW_L176_HEAD_CCS) (CONJ hbnil flnil) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS words) THEN
    SUBGOAL_THEN
     (mk_comb(list_mk_comb(`s2n_imw_drvonly`,
        [imwP; `cfg:tls_cfg`; `conn:int64`; s2n_imw_g1ccs]),`s68:armstate`))
     ASSUME_TAC THENL
     [REWRITE_TAC[s2n_imw_drvonly; tls_g_rest] THEN
      REPEAT CONJ_TAC THENL
       [ACCEPT_TAC head; ACCEPT_TAC pend; ACCEPT_TAC inrel;
        ACCEPT_TAC posok; ACCEPT_TAC instat;
        REWRITE_TAC[tls_g_fl; NOT_CONS_NIL];
        (* the tie of the records written to the part of the ccs sent: the *)
        (* read cursor is 0 and the records carry the trace                *)
        REWRITE_TAC[s2n_srv_io_ro; LET_DEF; LET_END_DEF; tls_g_fl; tls_g_tr;
                    tls_g_ro; CONS_11; distinctness "tls_ev"] THEN
        REWRITE_TAC[rc0; VAL_WORD_0; COND_CLAUSES] THEN
        ACCEPT_TAC ro_ok];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`s2n_drv_measure`,
           [`conn:int64`;s2n_imw_g1ccs;`s68:armstate`]),`n:num`))
   ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure; tls_g_inp] THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s68 =
                    word m0` then REWRITE_TAC[e] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `32 * LENGTH(tls_g_inp gF) + (32 - val(word m0:int32)) = n`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L848C)
    (s2n_imw_ilist S2N_IMW_L848C
       ["P",imwP; "g1",s2n_imw_g1ccs; "kepto",`kepto:num list`;
        "h1",`h':H`]) 69;;

let S2N_IMW_L176_B_TAC =
  S2N_IMW_L176_B_PURE_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 (MAP_EVERY ASSUME_TAC o CONJUNCTS)
                                  (MAP_EVERY ASSUME_TAC o CONJUNCTS) o
    check (fun th -> is_disj(concl th) &&
      can (find_term (fun t -> t = `tls13_sm_record_type_gcc13_O2`))
        (concl th))) THENL
   [S2N_IMW_L176_X20_TAC `s49:armstate`
      `tls13_sm_record_type_gcc13_O2 i = 22` THEN
    ARM_STEPS_TAC ex (50--52) THEN
    S2N_IMW_L176_WH_TAC THEN S2N_IMW_L176_B1_TAIL_TAC;
    S2N_IMW_L176_C_PRE_TAC THEN S2N_IMW_L176_C_CALL_TAC THEN
    S2N_IMW_L176_C_SUB_TAC THENL
     [S2N_IMW_L176_C_FAIL_TAC;
      S2N_IMW_L176_C_OK_TAC THEN S2N_IMW_L176_C_TAIL_TAC]];;

let S2N_IMW_L176_A_FULL_TAC =
  S2N_IMW_L176_A_TAC THEN S2N_IMW_L176_A_SPLIT_TAC THENL
   [S2N_IMW_L176_A_MSG_TAC; S2N_IMW_L176_A_CCS_TAC];;

let S2N_IMW_L176_TAC =
  S2N_IMW_L176_PRE1_TAC THENL
   [S2N_IMW_L176_OPEN_TAC THEN
    ASM_CASES_TAC `(iohwm:int32) = word 0` THENL
     [S2N_IMW_L176_B_TAC; S2N_IMW_L176_A_FULL_TAC];
    S2N_IMW_L176_CLOSED_TAC];;

let S2N_IMW_L176 = prove(S2N_IMW_L176_STMT, S2N_IMW_L176_TAC);;
