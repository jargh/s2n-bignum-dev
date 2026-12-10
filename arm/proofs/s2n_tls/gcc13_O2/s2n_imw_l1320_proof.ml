(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF THE HANDLER OF A HANDSHAKE MESSAGE IN THE WRITE ITERATION OF  *)
(* s2n_negotiate_impl (offsets 1320 to 848: the label lemma S2N_IMW_L1320 of *)
(* s2n_negotiate_impl_write_spec.ml).                                        *)
(*                                                                           *)
(* The header of the message has been written (s2n_handshake_write_header    *)
(* returned 0). The code tests the result, loads the handshake type, the     *)
(* message number and the state machine from the connection, reads the entry *)
(* of the table of handshakes at the position (4 bytes: the index i of the   *)
(* entry of the table of the state machine), the pointer of the handler for  *)
(* the server in the entry i of the table of the state machine (a relocated  *)
(* pointer: the 8 bytes at offset 8 of the entry of 24 bytes, for the mode   *)
(* 0), and calls the handler with the connection (offset 844).               *)
(*                                                                           *)
(* The proof is done once for a handler that is a parameter (the generic     *)
(* lemma S2N_IMY_L1320G: the offset off of the handler, the message type mt, *)
(* the flag sh that tells the ServerHello from the HelloRetryRequest, and    *)
(* the foot ft are variables; the contract of the handler s2n_hs_send_       *)
(* contract_rep and the conjunct of its foot are hypotheses), and the six    *)
(* handlers of the bundle s2n_drv_hyps_impl (the HelloRetryRequest, the      *)
(* ServerHello, the EncryptedExtensions, the Certificate, the                *)
(* CertificateVerify and the Finished senders) are its six instances.        *)
(*                                                                           *)
(* The state at the call (the entry state, with the register-only steps of   *)
(* the loads: the memory is that of the entry) satisfies the precondition of *)
(* the contract: the invariant (by the blindness lemma), the header in       *)
(* handshake.io, the room, the foot of the handler (the conjunct footok of   *)
(* the bundle), the fields of the output stuffer (keepo). The handler fails  *)
(* (X0 = -1: the site 848 of s2n_drv_ufail, the bytes read and sent are      *)
(* those of the entry ghost state, which steps to itself with the outcome    *)
(* failed) or returns 0 with the message in handshake.io and in flight; then *)
(* the position of the event in the tables (the premise of the label lemma   *)
(* S2N_IMW_L848) is that of the entry of the table with the event of the     *)
(* handler (the tie of the contract and the clause of the entry, PS), the    *)
(* ghost state is on the way from the entry state (s2n_imw_mid; for the      *)
(* ServerHello: no ServerHello has been sent before an event that the        *)
(* machine of RFC 8446, A.2 allows as the ServerHello of this flight), and   *)
(* the rest of the iteration is the label lemma S2N_IMW_L848.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;


(* ---- pure lemmas -------------------------------------------------------- *)

(* the invariant of a state inside a call, in parts *)
let S2N_IMY_SINV_PARTS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
       P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> tls_inv_abs P cfg g /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
         s2n_srv_env pc imp hs12 sm12 s /\
         s2n_srv_fields_in conn (tls_g_tr g) s /\
         s2n_cfg_ok pc conn s /\
         s2n_srv_heap conn live h s /\
         s2n_srv_pending_in_h conn (tls_g_ri g) (tls_g_rest g) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_inv_send_in; s2n_srv_mem_in] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* A ServerHello cannot be sent after a ServerHello (the state machine of    *)
(* RFC 8446, A.2 is past START and RECVD_CH after one): the trace before an  *)
(* event whose record event is SendServerHello has not sent one              *)
let S2N_IMY_SH_FRESH_STM =
 `!P cfg ss tr e st.
     tls_srv_trace P cfg ss (APPEND tr [e]) st /\
     tls_ev_event e = SOME (HandshakeEvent SendServerHello)
     ==> ~tls_sent_sh (tls_ev_msgs tr)`;;

let S2N_IMY_SH_FRESH_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MP_TAC(CONJUNCT2 th)) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`SOME:tls_server_record_event->
                    (tls_server_record_event)option`;
                 `MAP tls_ev_event tr`; `rs:tls_server_record_event list`;
                 `MAP tls_ev_event [e]`] TLS_MAP_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM MAP_APPEND] THEN
    FIRST_X_ASSUM(fun th ->
      if lhand(concl th) = `MAP tls_ev_event (APPEND tr [e])`
      then ACCEPT_TAC(SYM th) else NO_TAC);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ra:tls_server_record_event list`
    (X_CHOOSE_THEN `rc:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `rc = [HandshakeEvent SendServerHello]` ASSUME_TAC THENL
   [UNDISCH_TAC `MAP SOME (rc:tls_server_record_event list) =
                 MAP tls_ev_event [e]` THEN
    STRUCT_CASES_TAC(ISPEC `rc:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
    STRUCT_CASES_TAC(ISPEC `t:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
    ASM_REWRITE_TAC[injectivity "option"] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `tls_server_run S_START (tls_server_handshake_events rs) st` THEN
  ASM_REWRITE_TAC[TLS_HEVS_APPEND; TLS_SERVER_RUN_APPEND] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:tls_server_state` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `tls_sent_sh (tls_ev_msgs tr)`)) THEN
  REWRITE_TAC[tls_sent_sh; tls_ms_sh] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tls_dec_typed tls_msg_server_hello tls_get_server_hello`;
                  `tls_ev_msgs tr`; `sh:tls_server_hello`]
                 TLS_LAST_DEC_SOME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `m:byte list`] TLS_MEM_EV_MSGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:bool` ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `ra:tls_server_record_event list`;
                `r:bool`; `m:byte list`; `sh:tls_server_hello`]
               TLS_TRACE_SH_EVENT) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `MEM SendServerHello (tls_server_handshake_events ra)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`ra:tls_server_record_event list`; `SendServerHello`]
                 TLS_HEVS_MEM_REV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`tls_server_handshake_events ra`; `S_START`;
                `s0:tls_server_state`] TLS_SH_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tls_server_handshake_events rc`; `s0:tls_server_state`;
                `st:tls_server_state`] TLS_LATE_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) &&
    (let m = dest_neg(concl th) in
     is_comb m && is_comb(rator m) && rand(rator m) = `SendServerHello`))) THEN
  REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND; MEM];;

let S2N_IMY_SH_FRESH = prove(S2N_IMY_SH_FRESH_STM, S2N_IMY_SH_FRESH_TAC);;

(* the same from the abstract invariant of a ghost state with the event in   *)
(* flight                                                                    *)
let S2N_IMY_SH_FRESH_INV = prove
 (`!P cfg g1 e.
     tls_inv_abs P cfg g1 /\ tls_g_fl g1 = [e] /\
     tls_ev_event e = SOME (HandshakeEvent SendServerHello)
     ==> ~tls_sent_sh (tls_ev_msgs (tls_g_tr g1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g1`;
                `tls_g_tr g1`; `e:tls_ev`; `st:tls_server_state`]
               S2N_IMY_SH_FRESH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(fun th ->
      if has_const_named "tls_srv_trace" (concl th)
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;
(* the measure of the loop and the memory: the same at a state with the same *)
(* memory                                                                    *)
let S2N_IMY_MEASURE_SAME = prove
 (`!(conn:int64) (g:tls_ghost) (s:armstate) (s':armstate).
     read memory s' = read memory s
     ==> s2n_drv_measure conn g s' = s2n_drv_measure conn g s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_drv_measure; READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMY_VAL_WORD = prove
 (`!(x:int32) n. val x = n ==> x = word n`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL]);;

(* the address of an entry of the table of the state machine (24 bytes per   *)
(* entry: x + (x << 1) << 3) with the zero-extended index                    *)
let S2N_IMY_SMADDR = prove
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

let S2N_IMY_SMADDR0 = prove
 (`!(b:int64) i. i < 4294967296
     ==> word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3) =
         word_add b (word(24 * i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `i:num`; `0`] S2N_IMY_SMADDR) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

(* the facts of the entry i of the table of the state machine, in the forms  *)
(* that the loads of the code have: base b, and the zero-extended index      *)
let S2N_IMY_SM_FACTS = prove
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
  ASM_SIMP_TAC[S2N_IMY_SMADDR; S2N_IMY_SMADDR0] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SIMP_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* a frame of registers only keeps the whole memory *)
let S2N_IMY_MEMEQ = prove
 (`!(s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
        SP])
      s s'
     ==> read memory s' = read memory s`,
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,int64->byte)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!s s'. (R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,int64->byte)component) s' = read c s)
    ==> (R s s' ==> read c s' = read c s)`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

(* the memory predicates of the call, at a state with the same memory *)
let S2N_IMY_KEEP3 = prove
 (`!(conn:int64) (m:byte list) (live:H->(int64#num)list) (h:H)
    (tr:tls_ev list) (kepto:num list) (s:armstate) (s':armstate).
     read memory s' = read memory s /\
     s2n_srv_io_msg conn m s /\ s2n_hsl_hio_ok conn live h tr s /\
     s2n_hsl_keepo conn s = kepto
     ==> s2n_srv_io_msg conn m s' /\ s2n_hsl_hio_ok conn live h tr s' /\
         s2n_hsl_keepo conn s' = kepto`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_srv_io_msg conn m s' <=> s2n_srv_io_msg conn m s`
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_srv_io_msg; READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_hsl_hio_ok conn (live:H->(int64#num)list) (h:H) tr s' <=>
                s2n_hsl_hio_ok conn live h tr s` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsl_hio_ok; LET_DEF; LET_END_DEF;
                READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_hsl_keepo conn s' = s2n_hsl_keepo conn s` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsl_keepo; READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;
(* a save slot of the frame (8 bytes at sp - k) is apart from a window of a  *)
(* callee below the frame of the pass                                        *)
let S2N_IMY_SLOT_WIN_N = prove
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


(* the parts of the invariant of the drivers that the invariant inside a     *)
(* call does not have, at the state after the handler for the ghost state g1 *)
(* (the message in flight, the same trace and records as the entry state:    *)
(* nothing is pending of the bytes read)                                     *)
let S2N_IMY_HB_EQ = prove
 (`!g. tls_g_hb g = tls_hb (tls_g_tr g) (tls_g_ri g)`,
  REWRITE_TAC[tls_g_hb; tls_hb]);;


(* ---- the start and the steps to the call (offsets 1320 to 844) ---------- *)

let S2N_IMY_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN REWRITE_TAC[s2n_imw_regs] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_SLOTS_TAC THEN S2N_IMW_CONTRACTS_TAC;;
(* val of the 32-bit fields: t0, m0 < 2^32 *)
let S2N_IMY_VAL_TAC =
  SUBGOAL_THEN `val(word t0:int32) = t0 /\ val(word m0:int32) = m0 /\
                val(word 2:int32) = 2` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC MOD_LT) THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* the facts of the invariant at the state s0, with the fields of the       *)
(* position as the numbers t0, m0 and 2                                      *)
let S2N_IMY_FACTS_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_srv_inv_send_in" (concl th) &&
      rand(concl th) = `s0:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMY_SINV_PARTS inv) in
    let absth = el 0 parts and inpth = el 1 parts and outth = el 2 parts
    and envth = el 3 parts and fieldsth = el 4 parts and cfgth = el 5 parts
    and heapth = el 6 parts in
    let find_eq tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let geq = [find_eq `read (memory :> bytes32 (word_add conn (word 2028))) s0
                        = word t0`;
               find_eq `read (memory :> bytes32 (word_add conn (word 2032))) s0
                        = word m0`;
               find_eq `read (memory :> bytes32 (word_add conn (word 2060))) s0
                        = word 2`] in
    let vth = find_eq `val(word t0:int32) = t0 /\ val(word m0:int32) = m0 /\
                       val(word 2:int32) = 2` in
    let facts = CONJUNCTS(MATCH_MP S2N_IMW_FIELDS_FACTS fieldsth) @
                CONJUNCTS(MATCH_MP S2N_IMW_CFG_FACTS cfgth) @
                CONJUNCTS(MATCH_MP S2N_IMW_ENV_FACTS envth) @
                CONJUNCTS(MATCH_MP S2N_IMW_ENV_GOT envth) in
    let facts = map (REWRITE_RULE (geq @ CONJUNCTS vth)) facts in
    MAP_EVERY ASSUME_TAC ([absth; inpth; outth; heapth; envth] @ facts));;
(* i = the entry of the table at the position, i < 21 *)
let S2N_IMY_IDX_TAC =
  FIRST_X_ASSUM(fun th ->
    if concl th = `i = EL m0 (tls13_handshake_row_gcc13_O2 t0)`
    then ASSUME_TAC(SYM th) else NO_TAC) THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `EL m0 (tls13_handshake_row_gcc13_O2 t0) = i`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN
    FIRST_ASSUM(fun th -> if concl th = `m0 < 30` then MP_TAC th else NO_TAC)
    THEN ARITH_TAC;
    ALL_TAC];;

(* the entry of the table of handshakes and the fields of the entry i of the *)
(* state machine at the state sv (derived right before the loads)            *)
let S2N_IMY_ENTRY_AT (sv:term) =
  MP_TAC(SPECL [`pc:num`; `word m0:int32`; `word t0:int32`; sv]
         S2N_IMW_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if concl th = `m0 < 30` then MP_TAC th
                          else NO_TAC) THEN ARITH_TAC;
    FIRST_ASSUM(fun th ->
      if concl th = `val(word t0:int32) = t0 /\ val(word m0:int32) = m0 /\
                     val(word 2:int32) = 2`
      then
        FIRST_ASSUM(fun e ->
          if concl e = `EL m0 (tls13_handshake_row_gcc13_O2 t0) = i`
          then DISCH_THEN(fun e1 ->
                 ASSUME_TAC(REWRITE_RULE[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th);
                                         e] e1))
          else NO_TAC)
      else NO_TAC)];;

let S2N_IMY_SM_AT (sv:term) =
  MP_TAC(ISPECL [sv; `word(pc + 1140240):int64`; `pc:num`; `i:num`]
         S2N_IMY_SM_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;
(* the registers set by an adrp and an add of the image's addresses: the     *)
(* simulation gives word_add (word pc) (word n), the facts word(pc + n)      *)
let S2N_IMY_PCNORM_TAC (sv:term) (regs:term list) =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       mem (lhand c) (map (fun r -> list_mk_icomb "read" [r;sv]) regs)
    then CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
           (REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC] th)
    else th);;
(* The keepo equation of the entry is dropped by the call (it mentions the   *)
(* state of the call); the facts that follow from it are kept as guards on   *)
(* every state with the same keepo (the lemmas of s2n_hsl_keep.ml: a send    *)
(* handler keeps the three words of the position and the five words of the   *)
(* input side): the position, the relation of the cursors of the input side, *)
(* the position of a head state, and the pending input (when the state has   *)
(* s2n_srv_pending_in_h, which the postcondition of the handler gives)       *)
let S2N_IMY_GUARDS_TAC =
  SUBGOAL_THEN
   `!s':armstate.
      s2n_hsl_keepo conn s' = kepto
      ==> read (memory :> bytes32 (word_add conn (word 2028))) s' = word t0 /\
          read (memory :> bytes32 (word_add conn (word 2032))) s' = word m0 /\
          read (memory :> bytes32 (word_add conn (word 2060))) s' = word 2 /\
          s2n_srv_in_rel conn s' /\ s2n_srv_pos_ok conn s'`
   ASSUME_TAC THENL
   [X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    SUBGOAL_THEN `s2n_hsl_keepo conn s' = s2n_hsl_keepo conn s0` ASSUME_TAC
      THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_WORDS) THEN
    MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_IN_REL) THEN
    MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_POS_OK) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `s2n_imw_drvonly (s2n_prims_of H SEAL OPEN pub pt dh ptv
                       SIGN dps) cfg conn gF s0`
      then MP_TAC(REWRITE_RULE[s2n_imw_drvonly] th) else NO_TAC) THEN
    STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s':armstate.
      s2n_hsl_keepo conn s' = kepto ==> s2n_srv_in_status conn s'`
   ASSUME_TAC THENL
   [X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    SUBGOAL_THEN `s2n_hsl_keepo conn s' = s2n_hsl_keepo conn s0` ASSUME_TAC
      THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `s':armstate`]
                 S2N_HSL_KEEPO_IN_STATUS) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `s2n_imw_drvonly (s2n_prims_of H SEAL OPEN pub pt dh ptv
                       SIGN dps) cfg conn gF s0`
      then MP_TAC(REWRITE_RULE[s2n_imw_drvonly] th) else NO_TAC) THEN
    STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s':armstate.
      s2n_hsl_keepo conn s' = kepto /\
      s2n_srv_pending_in_h conn (tls_g_ri gF) (tls_g_rest gF) s'
      ==> s2n_srv_pending_in conn s' = tls_g_rest gF`
   ASSUME_TAC THENL
   [X_GEN_TAC `s':armstate` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `tls_g_ri gF`; `tls_g_rest gF`; `s0:armstate`;
                  `s':armstate`] S2N_HSL_KEEPO_PENDING_IN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        FIRST_ASSUM(fun th ->
          if concl th = `s2n_imw_drvonly (s2n_prims_of H SEAL OPEN pub pt dh
                           ptv SIGN dps) cfg conn gF s0`
          then MP_TAC(REWRITE_RULE[s2n_imw_drvonly] th) else NO_TAC) THEN
        STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_IMY_PRE_TAC =
  S2N_IMY_START_TAC THEN S2N_IMY_VAL_TAC THEN S2N_IMY_FACTS_TAC THEN
  S2N_IMY_GUARDS_TAC THEN S2N_IMY_IDX_TAC THEN
  ARM_STEPS_TAC ex (1--8) THEN ARM_STEPS_TAC ex [9] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (10--12) THEN
  S2N_IMY_PCNORM_TAC `s12:armstate` [`X0`;`X4`] THEN
  ARM_STEPS_TAC ex (13--15) THEN S2N_IMY_ENTRY_AT `s15:armstate` THEN
  ARM_STEPS_TAC ex (16--19) THEN S2N_IMY_SM_AT `s19:armstate` THEN
  ARM_STEPS_TAC ex (20--21);;

(* ---- the call of the handler through the contract of the bundle --------- *)

(* the memory is the same at s' as at s when the frame between them is made  *)
(* of registers only (the accumulated frame of the simulation)               *)
let S2N_IMY_MEMEQ_TAC (s0:term) (s1:term) =
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,int64->byte)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  W(fun (asl,w) ->
    let frth = snd(find (fun (_,th) -> is_frame_between s0 s1 th) asl) in
    let fr = rator(rator(concl frth)) in
    let stm = mk_forall(`s:armstate`,mk_forall(`s':armstate`,
      mk_imp(mk_comb(mk_comb(fr,`s:armstate`),`s':armstate`),
             `read memory s' = read memory s`))) in
    let lem = prove(stm,
      REPEAT GEN_TAC THEN
      MATCH_MP_TAC(MESON[]
       `(!s s'. (R:armstate->armstate->bool) s s' ==>
         read (c:(armstate,int64->byte)component) s' = read c s)
        ==> (R s s' ==> read c s' = read c s)`) THEN
      REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac) in
    ASSUME_TAC(MP (SPECL [s0;s1] lem) frth));;
(* the target of the call: the pointer of the table is word(pc + off) *)
let S2N_IMY_HPTR_TAC =
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let hoff = find (fun c ->
      c = `tls13_sm_handler_offset_gcc13_O2 i 0 = off`) in
    let nz = EQF_INTRO(find (fun c -> c = `~(off = 0)`)) in
    let norm th =
      REWRITE_RULE[COND_CLAUSES; nz]
        (REWRITE_RULE[tls13_sm_handler_gcc13_O2; hoff] th) in
    RULE_ASSUM_TAC(fun th ->
      let c = concl th in
      if is_eq c && (lhand c = `read PC s21` || lhand c = `read X1 s21`)
      then norm th else th));;

(* the memory predicates of the call at s21 *)
let S2N_IMY_KEEP3_TAC =
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "s2n_srv_io_msg" (concl th)
    then REWRITE_RULE
           [ASSUME `word(tls13_sm_message_type_gcc13_O2 i):byte = mt`] th
    else th) THEN
  MP_TAC(ISPECL [`conn:int64`; `[mt; word 0; word 0; word 0]:byte list`;
                 `live:H->(int64#num)list`; `h:H`; `tls_g_tr gF`;
                 `kepto:num list`; `s0:armstate`; `s21:armstate`]
         S2N_IMY_KEEP3) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the invariant at s21 from the blindness lemma at s0, and the heap *)
let S2N_IMY_SINV21_TAC =
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_SINV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`gF:tls_ghost`;
           "h",`h:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_sinv")] THEN
  S2N_IMW_UNBLIND_TAC "blind_sinv" S2N_IMW_WENV `s21:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s21:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC];;
(* the number of the position at the start: n = 32 |inp| + (32 - m0) as a    *)
(* fact about no state (the call drops the facts about the old states)       *)
let S2N_IMY_MEAS21_TAC =
  MP_TAC(ISPECL [`conn:int64`; `gF:tls_ghost`; `s0:armstate`; `s21:armstate`]
         S2N_IMY_MEASURE_SAME) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `32 * LENGTH(tls_g_inp gF) + (32 - m0) = n` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_drv_measure conn gF s0 = n` then MP_TAC th
      else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `s2n_drv_measure conn gF s21 = s2n_drv_measure conn gF s0`
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    REWRITE_TAC[s2n_drv_measure] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_IMY_SLOT_APART_TAC =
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
            (ISPECL [sp; `sk:num`; k; nn] S2N_IMY_SLOT_WIN_N)) THEN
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

let S2N_IMY_SLOT_FACTS_TAC (lits:term) =
  let ls = dest_list lits in
  MAP_EVERY (fun k ->
    let sl = s2n_imw_slot k in
    MAP_EVERY (fun l ->
      SUBGOAL_THEN
        (mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,sl),l))
        ASSUME_TAC THENL
       [S2N_IMY_SLOT_APART_TAC; ALL_TAC]) ls THEN
    SUBGOAL_THEN
      (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,sl)),
        `regions:(int64#num)list`))
      ASSUME_TAC THENL [S2N_IMW_SLOT_REGIONS_TAC; ALL_TAC])
    S2N_IMW_SLOT_KS;;

(* the callee frame: window below the frame, the TLS block, the AWS-LC       *)
(* region, errno                                                             *)
let s2n_imy_lits =
  `[(word_sub stackpointer (word(sk + 130752)):int64),sk + 130624;
    (tlsb:int64),libs2n_tls_size; (ka:int64),kl; (eloc:int64),4]`;;
(* the foot of the handler from the conjunct footok of the bundle *)
let S2N_IMY_FOOT_TAC =
  W(fun (asl,w) ->
    let fo = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_footok_send" (concl th)) asl) in
    let th1 = REWRITE_RULE[s2n_drv_footok_send] fo in
    let th2 = SPECL [`word_sub stackpointer (word 128):int64`;
                     `word (pc + 437776):int64`; `h:H`; `gF:tls_ghost`;
                     `s21:armstate`] th1 in
    MP_TAC th2 THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];
      DISCH_THEN ASSUME_TAC]);;

(* the bounds of the callback window as the context has them: the            *)
(* conjunction of the statement or its two parts (the environment gives      *)
(* 256 <= cbw)                                                               *)
let S2N_IMY_CBW_TAC =
  FIRST [S2N_IMW_ARITH_FROM [`(256 <= cbw /\ cbw <= 120000)`];
         S2N_IMW_ARITH_FROM [`256 <= cbw`; `cbw <= 120000`]];;

let S2N_IMY_CALL_SETUP_TAC =
  SUBGOAL_THEN `cbw <= 130624` ASSUME_TAC THENL
   [S2N_IMY_CBW_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `130624 + 128 <= 130960` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  S2N_IMW_ENV_AT 130624 128 THEN
  S2N_IMY_FOOT_TAC;;
let S2N_IMY_CALL_TAC =
  W(fun (asl,w) ->
    let c = snd(find (fun (_,th) ->
      has_const_named "s2n_hs_send_contract_rep" (concl th)) asl) in
    let th2 = REWRITE_RULE[s2n_hs_send_contract_rep] c in
    S2N_IMY_SLOT_FACTS_TAC s2n_imy_lits THEN
    S2N_IMW_G_SUB_TAC (ex,th2)
      [`read SP s`; `read X30 s`; `h:H`; `gF:tls_ghost`; `kepto:num list`] 22
    THEN S2N_IMW_SLOT_FACTS_DROP);;

(* ---- the failure of the handler (offset 848, the site of s2n_drv_ufail) - *)

(* the failure of the handler: the site 848 of s2n_drv_ufail, with the step  *)
(* of the entry ghost state to the state with what was sent so far           *)
let S2N_IMY_FAIL_STEP_TAC =
  SUBGOAL_THEN
   `tls_step (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg fair_r
      fair_w g (s2n_imw_with_S gF (tls_g_S gF)) OcFailed` ASSUME_TAC THENL
   [MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
                  `g:tls_ghost`; `gF:tls_ghost`;
                  `s2n_imw_with_S gF (tls_g_S gF)`; `OcFailed`]
                 S2N_IMW_REL_STEP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
                      `gF:tls_ghost`; `tls_g_S gF`]
                     S2N_IMW_STEP_FAILED_S) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            REWRITE_TAC[TLS_IS_PREFIX_REFL];
            MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `gF:tls_ghost`]
                         S2N_IMW_S_PREFIX_WIRE) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
          DISCH_THEN ACCEPT_TAC]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_IMY_FAIL_REST_TAC =
  S2N_IMW_G_FINAL_TAC `s22:armstate` THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN REWRITE_TAC[s2n_drv_ufail] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `s2n_negotiate_impl + 848` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_drv_ufail_sites; MEM] THEN CONV_TAC NUM_REDUCE_CONV;
      S2N_IMW_NORM_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[BIT_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    EXISTS_TAC `s2n_imw_with_S gF (tls_g_S gF)` THEN
    ASM_REWRITE_TAC[S2N_IMW_WITH_S_FIELDS]];;

(* ---- the success: the facts of the label lemma L848 and its application - *)

(* after the call: the position words, the relation of the cursors, the      *)
(* position of a head state and the pending input at the state after the     *)
(* handler (the guards at that state)                                        *)
let S2N_IMY_POS_AFTER_TAC =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       (let b = snd(dest_forall(concl th)) in
        is_imp b && has_const_named "s2n_srv_pos_ok" (rand b))
    then MP_TAC(SPEC `s22:armstate` th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       (let b = snd(dest_forall(concl th)) in
        is_imp b && has_const_named "s2n_srv_in_status" (rand b))
    then MP_TAC(SPEC `s22:armstate` th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN ASSUME_TAC;;

let S2N_IMY_G1_TAC =
  ABBREV_TAC
   `g1:tls_ghost =
    TlsGhost ss' (tls_g_tr gF) [EvMsg F (tls_handshake (mt,body))]
             (tls_g_ri gF) (tls_g_ro gF) (tls_g_R gF) (tls_g_rest gF)
             (tls_g_S gF) (tls_g_inp gF)` THEN
  SUBGOAL_THEN
   `tls_g_fl g1 = [EvMsg F (tls_handshake (mt,body))] /\
    tls_g_tr g1 = tls_g_tr gF /\ tls_g_ri g1 = tls_g_ri gF /\
    tls_g_ro g1 = tls_g_ro gF /\ tls_g_R g1 = tls_g_R gF /\
    tls_g_rest g1 = tls_g_rest gF /\ tls_g_S g1 = tls_g_S gF /\
    tls_g_inp g1 = tls_g_inp gF /\ tls_g_ss g1 = ss'`
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [EXPAND_TAC "g1" THEN
    REWRITE_TAC[tls_g_fl; tls_g_tr; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest;
                tls_g_S; tls_g_inp; tls_g_ss];
    ALL_TAC];;
(* the abstract invariant at the ghost state g1 after the call *)
let S2N_IMY_ABS1_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_srv_inv_send_in" (concl th) &&
      rand(concl th) = `s22:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMY_SINV_PARTS inv) in
    ASSUME_TAC(el 0 parts));;

(* the relation of the ghost state of the call to the entry ghost state of   *)
(* the generic lemma                                                         *)
let S2N_IMY_MID_GF_TAC =
  REWRITE_TAC[s2n_imw_mid] THEN ASM_REWRITE_TAC[TLS_IS_PREFIX_REFL] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `EvMsg F (tls_handshake (mt,body))` THEN REWRITE_TAC[] THEN
    DISJ1_TAC THEN EXISTS_TAC `tls_handshake (mt,body)` THEN REFL_TAC;
    REWRITE_TAC[APPEND_NIL] THEN
    ASM_CASES_TAC `sh:bool` THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `mt = tls_msg_server_hello` ASSUME_TAC THENL
       [FIRST_X_ASSUM(fun th ->
          if concl th = `sh ==> mt = tls_msg_server_hello`
          then MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC);
        ALL_TAC] THEN
      MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g1:tls_ghost`;
                    `EvMsg F (tls_handshake (mt,body))`]
                   S2N_IMY_SH_FRESH_INV) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th ->
          if concl th = `tls_ev_event (EvMsg F (tls_handshake (mt,body))) =
                         SOME (s2n_hsl_send_ev mt sh)`
          then MP_TAC th else NO_TAC) THEN
        ASM_REWRITE_TAC[s2n_hsl_send_ev; tls_msg_server_hello];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th ->
        if concl th = `~sh ==> ss' = tls_g_ss gF`
        then MP_TAC(MP th (ASSUME `~sh`)) else NO_TAC) THEN
      SIMP_TAC[]]];;
let S2N_IMY_MIDG_TAC =
  SUBGOAL_THEN `s2n_imw_mid g g1` ASSUME_TAC THENL
   [MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`; `gF:tls_ghost`;
                  `g1:tls_ghost`] S2N_IMW_REL_MID) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_IMY_POSF_TAC =
  SUBGOAL_THEN
   `s2n_rel_progress 2 t0 (m0 + 1) (APPEND (tls_g_tr g1) (tls_g_fl g1))`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_g_tr g1 = tls_g_tr gF` then
        FIRST_ASSUM(fun th2 ->
          if concl th2 = `tls_g_fl g1 = [EvMsg F (tls_handshake (mt,body))]`
          then REWRITE_TAC[th; th2] else NO_TAC)
      else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `!e. tls_ev_event e = SOME (s2n_hsl_send_ev mt sh)
                        ==> s2n_rel_progress 2 t0 (m0 + 1)
                              (APPEND (tls_g_tr gF) [e])`
      then
        FIRST_ASSUM(fun tie ->
          if concl tie = `tls_ev_event (EvMsg F (tls_handshake (mt,body))) =
                          SOME (s2n_hsl_send_ev mt sh)`
          then ACCEPT_TAC(MP (SPEC `EvMsg F (tls_handshake (mt,body))` th) tie)
          else NO_TAC)
      else NO_TAC);
    ALL_TAC];;

let S2N_IMY_NFIN_TAC =
  SUBGOAL_THEN `~(tls_nfin (tls_ev_msgs (tls_g_tr g1)) = 2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC];;

(* D1b-xv: the trace with the message in flight has no HelloRetryRequest     *)
(* with a cookie: the conjunct F5 of the post of the contract of the sender  *)
let S2N_IMY_NC_TAC =
  SUBGOAL_THEN
   `tls_hrr_nocookie (tls_ev_msgs (APPEND (tls_g_tr g1) (tls_g_fl g1)))`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_g_tr g1 = tls_g_tr gF` then
        FIRST_ASSUM(fun th2 ->
          if concl th2 = `tls_g_fl g1 = [EvMsg F (tls_handshake (mt,body))]`
          then REWRITE_TAC[th; th2] else NO_TAC)
      else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `tls_hrr_nocookie (tls_ev_msgs (APPEND (tls_g_tr gF)
                      [EvMsg F (tls_handshake (mt,body))]))`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC];;

(* what is carried from the entry of the pass to the facts of L848:          *)
(* the relation of the ghost states, the position of the event in flight in  *)
(* the tables (the entry of the table at the position has the event of the   *)
(* handler: the tie of the contract), the trace is not past the Finished and *)
(* the measure                                                               *)
let S2N_IMY_MEAS22_TAC =
  SUBGOAL_THEN `s2n_drv_measure conn g1 (s22:armstate) = n` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;
let s2n_imy_l848_il =
  s2n_imw_ilist S2N_IMW_L848
   ["P",imwP; "g1",`g1:tls_ghost`; "h1",`h':H`; "mt",`mt:byte`;
    "body",`body:byte list`; "kepto",`kepto:num list`; "t0",`t0:num`;
    "m0",`m0:num`];;
let S2N_IMY_FACTS848_TAC =
  S2N_IMY_MIDG_TAC THEN S2N_IMY_POSF_TAC THEN S2N_IMY_NFIN_TAC THEN
  S2N_IMY_NC_TAC THEN S2N_IMY_MEAS22_TAC;;

let S2N_IMY_PENDING_TAC =
  W(fun (asl,w) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_srv_inv_send_in" (concl th) &&
      rand(concl th) = `s22:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMY_SINV_PARTS inv) in
    ASSUME_TAC(REWRITE_RULE [find_c `tls_g_ri g1 = tls_g_ri gF`;
                             find_c `tls_g_rest g1 = tls_g_rest gF`]
                            (el 7 parts))) THEN
  SUBGOAL_THEN `s2n_srv_pending_in conn (s22:armstate) = tls_g_rest g1`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         (let b = snd(dest_forall(concl th)) in
          is_imp b && is_conj(lhand b) &&
          has_const_named "s2n_srv_pending_in_h" (rand(lhand b)))
      then MP_TAC(SPEC `s22:armstate` th) else NO_TAC) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC];;
(* the records written (D13, s2n_srv_io_ro) after the handler: the message  *)
(* in flight is in handshake.io with the read cursor 0, so the records       *)
(* carry the trace of the entry, which the invariant inside the call says    *)
(* at the entry (nothing in flight there); an item of an empty message is    *)
(* no item                                                                   *)
let S2N_IMY_RO_OF_SINV = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     tls_g_fl g = []
     ==> tls_ro_ok F (tls_items T [] (tls_g_tr g)) (tls_g_ro g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_inv_send_in; tls_inv_abs; tls_inv_st; tls_srv_view] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> has_const_named "tls_ro_ok" (concl th))) THEN
  ASM_REWRITE_TAC[APPEND_NIL]);;

let S2N_IMY_ITEMS_EMPTY_MSG = prove
 (`!tr b d. tls_items b d (APPEND tr [EvMsg F []]) = tls_items b d tr`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND; tls_items; tls_flush; APPEND_NIL] THEN
    REPEAT GEN_TAC THEN ASM_CASES_TAC `d:byte list = []` THEN
    ASM_REWRITE_TAC[COND_ID];
    STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
    REWRITE_TAC[APPEND; tls_items] THEN ASM_REWRITE_TAC[]]);;

let S2N_IMY_IO_RO_AFTER = prove
 (`!conn (g:tls_ghost) (gF:tls_ghost) (mt:byte) (body:byte list)
    (s:armstate).
     tls_g_fl g = [EvMsg F (tls_handshake (mt,body))] /\
     tls_g_tr g = tls_g_tr gF /\ tls_g_ro g = tls_g_ro gF /\
     tls_ro_ok F (tls_items T [] (tls_g_tr gF)) (tls_g_ro gF) /\
     s2n_srv_io_hmsg conn mt body s
     ==> s2n_srv_io_ro conn g s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[s2n_srv_io_hmsg; s2n_srv_io_msg] o
    check (fun th -> has_const_named "s2n_srv_io_hmsg" (concl th))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_srv_io_ro; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[CONS_11; injectivity "tls_ev"; distinctness "tls_ev";
                  VAL_WORD_0; SUB_LIST_CLAUSES; S2N_IMY_ITEMS_EMPTY_MSG] THEN
  ASM_MESON_TAC[]);;

(* the facts for s2n_srv_io_ro of the ghost state after the handler *)
let S2N_IMY_IO_RO_TAC =
  W(fun (asl,w) ->
    let find_c tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    let sinv = snd(find (fun (_,th) ->
      (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_inv_send_in"
       with Failure _ -> false) &&
      rand(concl th) = `s0:armstate`) asl) in
    let ro0 = MATCH_MP S2N_IMY_RO_OF_SINV
                (CONJ sinv (find_c `tls_g_fl gF = []`)) in
    ASSUME_TAC(MATCH_MP S2N_IMY_IO_RO_AFTER
      (end_itlist CONJ
        [find_c `tls_g_fl g1 = [EvMsg F (tls_handshake (mt,body))]`;
         find_c `tls_g_tr g1 = tls_g_tr gF`;
         find_c `tls_g_ro g1 = tls_g_ro gF`; ro0;
         find_c `s2n_srv_io_hmsg conn mt body (s22:armstate)`])));;

let S2N_IMY_DRVONLY_TAC =
  SUBGOAL_THEN
   `tls_head_ok (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg g1`
   ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_HEAD_OK_NIL THEN CONJ_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `EvMsg F (tls_handshake (mt,body))` THEN
      ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      EXISTS_TAC `tls_handshake (mt,body)` THEN REFL_TAC;
      REWRITE_TAC[GSYM S2N_IMY_HB_EQ] THEN
      SUBGOAL_THEN `tls_g_hb g1 = tls_g_hb gF` ASSUME_TAC THENL
       [REWRITE_TAC[tls_g_hb] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  S2N_IMY_PENDING_TAC THEN S2N_IMY_IO_RO_TAC THEN
  SUBGOAL_THEN
   `s2n_imw_drvonly (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg conn
      g1 (s22:armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_imw_drvonly] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (* nothing in flight is false: the message is in flight *)
           FIRST_ASSUM(fun th ->
             if concl th = `tls_g_fl g1 = [EvMsg F (tls_handshake (mt,body))]`
             then REWRITE_TAC[th; NOT_CONS_NIL] else NO_TAC)];
    ALL_TAC];;

(* ---- the generic statement: the handler is a parameter ---- *)

(* the statement S2N_IMW_L1320_STMT with the six cases of the handler        *)
(* replaced by one: the offset off, the message type mt, sh (ServerHello, as *)
(* opposed to HelloRetryRequest), the foot ft, with the contract of the      *)
(* handler and the conjunct of its foot as hypotheses (generated from the    *)
(* statement of the label lemma)                                             *)
let S2N_IMY_L1320G_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (gF:tls_ghost) (t0:num) (m0:num) (i:num) (kepto:num list)
    (off:num) (mt:byte) (sh:bool)
    (ft:int64->H->tls_ghost->armstate->bool).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_rel g gF /\
     tls_g_fl gF = [] /\
     tls_g_hb gF = [] /\
     t0 < 4294967296 /\ m0 < 4294967296 /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr gF)) = 2) /\
     i = EL m0 (tls13_handshake_row_gcc13_O2 t0) /\
     tls13_sm_record_type_gcc13_O2 i = TLS_HANDSHAKE /\
     word(tls13_sm_message_type_gcc13_O2 i):byte = mt /\
     tls13_sm_handler_offset_gcc13_O2 i 0 = off /\ ~(off = 0) /\
     (sh ==> mt = tls_msg_server_hello) /\
     tls_srv_next_event (tls_g_tr gF) (s2n_hsl_send_ev mt sh) /\
     (!e. tls_ev_event e = SOME (s2n_hsl_send_ev mt sh)
          ==> s2n_rel_progress 2 t0 (m0 + 1)
                (APPEND (tls_g_tr gF) [e])) /\
     s2n_hs_send_contract_rep off mt sh 130624 cbw pc imp hs12 sm12 sk tlsb
       ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf rctx
       sctx inpf outpf intr regions align heap_repr live alloc free mdr mo mds
       H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg ft /\
     s2n_drv_footok_send off mt sh 130624 cbw pc imp hs12 sm12 sk tlsb ea el
       ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx
       inpf outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
       mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg ft /\
     EL 4 kepto = 0 /\ EL 5 kepto = 0
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 1320) /\
               read X0 s = word 0 /\
               read X20 s = word 22 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               read (memory :> bytes32 blocked) s = word 2 /\
               read (memory :> bytes32 (word_add
                 (word_sub stackpointer (word 128)) (word 120))) s =
               word 0 /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h gF s /\
               s2n_imw_drvonly P cfg conn gF s /\
               s2n_srv_io_msg conn [word(tls13_sm_message_type_gcc13_O2 i);
                    word 0; word 0; word 0] s /\
               s2n_hsl_hio_ok conn live h (tls_g_tr gF) s /\
               s2n_hsl_keepo conn s = kepto /\
               s2n_drv_measure conn gF s = n)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;


let () = if frees S2N_IMY_L1320G_STMT <> []
         then failwith "S2N_IMY_L1320G_STMT: free variables";;

let S2N_IMY_G_TAC =
  S2N_IMY_PRE_TAC THEN S2N_IMY_HPTR_TAC THEN
  S2N_IMY_MEMEQ_TAC `s0:armstate` `s21:armstate` THEN
  S2N_IMY_KEEP3_TAC THEN S2N_IMY_MEAS21_TAC THEN
  S2N_IMY_SINV21_TAC THEN
  ABBREV_TAC `iocont:num = read (memory :> bytes(io,iol)) s21` THEN
  S2N_IMY_CALL_SETUP_TAC THEN
  S2N_IMY_CALL_TAC THENL
   [S2N_IMY_FAIL_STEP_TAC THEN S2N_IMY_FAIL_REST_TAC;
    S2N_IMY_POS_AFTER_TAC THEN S2N_IMY_G1_TAC THEN S2N_IMY_ABS1_TAC THEN
    SUBGOAL_THEN `s2n_imw_mid gF g1` ASSUME_TAC THENL
     [S2N_IMY_MID_GF_TAC; ALL_TAC] THEN
    S2N_IMY_FACTS848_TAC THEN S2N_IMY_DRVONLY_TAC THEN
    S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L848) s2n_imy_l848_il 23];;

let S2N_IMY_L1320G = prove(S2N_IMY_L1320G_STMT, S2N_IMY_G_TAC);;

(* ---- the six handlers of the bundle ---- *)

(* L1320 from the generic lemma: the six cases of the bundle *)
let S2N_IMY_CASE_TAC (offt:term) (mtt:term) (sht:term) (ftt:term) =
  W(fun (asl,w) ->
    let bundle = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_hyps_impl" (concl th)) asl) in
    let conjs = CONJUNCTS(REWRITE_RULE[s2n_drv_hyps_impl] bundle) in
    let pick name =
      find (fun th ->
        let c = concl th in
        let c' = if is_imp c then rand c else c in
        let h,args = strip_comb c' in
        is_const h && fst(dest_const h) = name && hd args = offt) conjs in
    let ctr = pick "s2n_hs_send_contract_rep"
    and fok = pick "s2n_drv_footok_send" in
    let ctr' =
      if is_imp(concl ctr)
      then MP ctr (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl ctr))))
      else ctr in
    MP_TAC(s2n_imw_spec S2N_IMY_L1320G
            ["off",offt; "mt",mtt; "sh",sht; "ft",ftt]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             ACCEPT_TAC ctr';
             ACCEPT_TAC fok;
             (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC);
             (REWRITE_TAC[tls_msg_server_hello] THEN NO_TAC);
             (ASM_REWRITE_TAC[] THEN NO_TAC)];
      DISCH_THEN ACCEPT_TAC]);;

let S2N_IMY_L1320_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [S2N_IMY_CASE_TAC `s2n_server_hello_retry_send:num` `word 2:byte` `F`
      `ft_hrr:int64->H->tls_ghost->armstate->bool`;
    S2N_IMY_CASE_TAC `s2n_server_hello_send:num` `word 2:byte` `T`
      `ft_sh:int64->H->tls_ghost->armstate->bool`;
    S2N_IMY_CASE_TAC `s2n_encrypted_extensions_send:num` `word 8:byte` `F`
      `ft_ee:int64->H->tls_ghost->armstate->bool`;
    S2N_IMY_CASE_TAC `s2n_server_cert_send:num` `word 11:byte` `F`
      `ft_cert:int64->H->tls_ghost->armstate->bool`;
    S2N_IMY_CASE_TAC `s2n_tls13_cert_verify_send:num` `word 15:byte` `F`
      `ft_cv:int64->H->tls_ghost->armstate->bool`;
    S2N_IMY_CASE_TAC `s2n_tls13_server_finished_send:num` `word 20:byte` `F`
      `ft_fin:int64->H->tls_ghost->armstate->bool`];;

let S2N_IMW_L1320 = prove(S2N_IMW_L1320_STMT, S2N_IMY_L1320_TAC);;
