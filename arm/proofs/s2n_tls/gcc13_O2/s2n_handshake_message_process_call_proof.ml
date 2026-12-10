(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT  *)
(* (s2n_handshake_message_process_spec.ml): the entry of the function from   *)
(* the statement of its loop (the label at offset 80) and the tail of the    *)
(* function (the label at offset 708).                                       *)
(*                                                                           *)
(* WHAT THE CODE DOES BEFORE THE LOOP. It pushes a frame of 96 bytes (the    *)
(* frame pointer and the return address at the bottom), compares its         *)
(* argument, the connection, with NULL (the statement has the connection     *)
(* non-NULL in its environment, so that the error block at offset 1472 is    *)
(* not reachable), reads the read and the write cursor of the stuffer `in`   *)
(* (conn + 1736, conn + 1740), saves x19 (which gets the connection), x20,   *)
(* x23 and x24 and writes a zero byte in the frame; if the cursors are equal *)
(* (`in` has nothing left to read) it goes to the end of the function at     *)
(* offset 708: the wipe of the record and the return of 0 with the saved     *)
(* registers restored (x21, x22, x25 and x26 have not been saved nor         *)
(* changed). Otherwise it saves x21, x22, x25 and x26, computes the          *)
(* addresses of the tables of the state machines in x20 to x24 and falls     *)
(* into the loop at offset 80.                                               *)
(*                                                                           *)
(* THE PROOF. The cursors are equal iff d = [] (the content d of the record  *)
(* is what `in` has from its read cursor to its write cursor: S2N_CALL_      *)
(* INREC).                                                                   *)
(*                                                                           *)
(*  - d <> []: the prologue (20 instructions, simulated) takes the entry     *)
(*    state to the precondition of the statement of the loop, whose theorem  *)
(*    (an instance with n = LENGTH d) is the rest. The invariant (s2n_drv_   *)
(*    inv_mid, s2n_srv_pos_ok) and the heap hold at the state of the label   *)
(*    because the prologue only writes its frame, which is inside the stack  *)
(*    window: S2N_MP_MIDBLIND for the invariant, the preservation of the     *)
(*    allocator state by writes outside its regions for the heap (together:  *)
(*    S2N_CALL_JINV).                                                        *)
(*  - d = []: if the bytes read and sent are in an exit class (tls_srv_exit) *)
(*    the escape of the postcondition holds at the entry state itself. If    *)
(*    not, the room of the message that the incomplete tail in handshake.io  *)
(*    begins is bounded (S2N_CALL_ROOM_OF_NOEXIT), and the prologue (12      *)
(*    instructions) takes the state to the precondition of the tail          *)
(*    (S2N_MP_TAIL708: the wipe of the record by s2n_record_wipe, the        *)
(*    return of 0, the head invariant for the same ghost state g), whose     *)
(*    postcondition is that of the statement with g' = g (S2N_CALL_EQ_POST). *)
(*                                                                           *)
(* THE MACHINERY of the proofs of the paths of the loop is used for the      *)
(* tail and for the frames: the theorem S2N_MP_TAIL708 (from the label at    *)
(* offset 708 to the return, for the incomplete tail hb in handshake.io and  *)
(* nothing left in `in`), the abstract facts S2N_MP_OK_ABS and S2N_MP_HEAD_  *)
(* TIES, S2N_MP_ESCAPE_AT_HEAD, S2N_MP_LIVE_REGION (a live block of the      *)
(* allocator is inside one of its regions), S2N_MP_FRAME_KEEP (the bytes     *)
(* outside the regions of a frame are kept), the conversion of the frame     *)
(* that the simulation accumulated to that form (s2n_mp_frames, s2n_mp_cur_  *)
(* state, S2N_MP_FRAME_FACT_TO_TAC), S2N_MP_STACK_CANON_FROM (the stack      *)
(* addresses of the frame relative to the window), S2N_MP_STACK_EQS and      *)
(* S2N_MP_FINAL_TAC (the end of a path and its frame). The other lemmas of   *)
(* this file are new.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_midblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_loop_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_10.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;
needs "common/tls13_server_nfin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CALL_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_message_process"];;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas about ensures: a case split on a condition of the ghost    *)
(* state, the use of a fact that every state of the precondition has, and    *)
(* the sequence of two statements with the same frame (the frame of the      *)
(* statement has symbolic regions: its idempotence is S2N_HSL_FRAME_         *)
(* IDEMPOT_RULE, not MAYCHANGE_IDEMPOT_TAC).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_ENSURES_SPLIT = prove
 (`!(B:armstate->bool) P Q C.
     ensures arm (\s. P s /\ B s) Q C /\ ensures arm (\s. P s /\ ~B s) Q C
     ==> ensures arm P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_CALL_PURE = prove
 (`!(P:armstate->bool) Q C (A:bool).
     (!s. P s ==> A) /\ (A ==> ensures arm P Q C) ==> ensures arm P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_CALL_SEQ = prove
 (`!(program_decodes:armstate->bool) (pcounter:(armstate,int64)component)
    pc' (Q:armstate->bool).
     (C:armstate->armstate->bool) ,, C = C /\
     ensures arm (\s. program_decodes s /\ read pcounter s = word pc'' /\
                      (P:armstate->bool) s)
                 (\s. program_decodes s /\ read pcounter s = word pc' /\ Q s)
                 C /\
     ensures arm (\s. program_decodes s /\ read pcounter s = word pc' /\ Q s)
                 (R:armstate->bool) C
     ==> ensures arm (\s. program_decodes s /\ read pcounter s = word pc'' /\
                          P s)
                     R C`,
  REWRITE_TAC[ENSURES_TRANS_SIMPLE]);;

let S2N_CALL_SEQ_TAC n q =
  W(fun (asl,w) ->
    let c = el 3 (snd(strip_comb w)) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE c in
    MATCH_MP_TAC S2N_CALL_SEQ THEN MAP_EVERY EXISTS_TAC [n;q] THEN
    BETA_TAC THEN CONJ_TAC THENL [ACCEPT_TAC idem; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The cursors of `in`: the stuffer has nothing left to read (the read       *)
(* cursor, conn + 1736, is the write cursor, conn + 1740) iff the content d  *)
(* of the record, which is read from the read cursor, is empty.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_INREC = prove
 (`!(conn:int64) ri (d:byte list) (s:armstate).
     s2n_drv_in_rec conn ri d s
     ==> (d = [] <=> read (memory :> bytes32 (word_add conn (word 1736))) s =
                     read (memory :> bytes32 (word_add conn (word 1740))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_in_rec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `LENGTH(d:byte list) =
    val(read (memory :> bytes32 (word_add conn (word 1740))) s) -
    val(read (memory :> bytes32 (word_add conn (word 1736))) s)`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if (match concl th with
            Comb(Comb(Const("=",_),l),_) -> has_const_named "bytelist" l
          | _ -> false)
      then MP_TAC(AP_TERM `LENGTH:byte list->num` th) else NO_TAC) THEN
    REWRITE_TAC[S2N_HSL_LENGTH_BYTELIST];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LENGTH_EQ_NIL; GSYM VAL_EQ] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop and the heap at a state that agrees with a      *)
(* state of the invariant outside the stack window of the call and the       *)
(* thread-local block (the state after the prologue, which writes only its   *)
(* frame): S2N_MP_MIDBLIND for the invariant and s2n_srv_pos_ok, the         *)
(* preservation of the allocator state by writes outside the regions of the  *)
(* allocator (S2N_HSL_HEAP_KEEP) for the heap.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_JINV_STMT =
 `!pc imp hs12 sm12 sk w cbw stackpointer tlsb ea el ev ka kl conn blocked io
   iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
   (heap_repr:H->armstate->bool) live alloc free (h:H) mdr (mo:num->K) mds H
   HL aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads SEAL OPEN kv
   (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz (sko:num->N) SIGN dps
   xv (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q) tl tt P cfg g hb d
   s s'.
    s2n_srv_env_hyp pc imp sk w cbw stackpointer tlsb ea el ev ka kl conn
      blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
      regions align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv
      ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
      dps xv xo dhv dho rko ro tl tt /\
    heap_repr h s /\
    s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
      cfg conn recvf sendf rctx sctx io iol inpf outpf live h g hb d s /\
    s2n_srv_pos_ok conn s /\
    (!a. ALL (nonoverlapping (a,1))
           [word_sub stackpointer (word(sk + w)),sk + w;
            tlsb,libs2n_tls_size]
         ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)
    ==> heap_repr h s' /\
        s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
          P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g hb d
          s' /\
        s2n_srv_pos_ok conn s'`;;

let S2N_CALL_JINV = prove(S2N_CALL_JINV_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_MP_MIDBLIND_PROVED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_hsl_blind] THEN
  DISCH_THEN(MP_TAC o SPEC `s':armstate`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_srv_env_hyp" (concl th) then
      MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_srv_env_stack;
        s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS; ALL_APPEND; ALL]
        th)
    else NO_TAC) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
    `s':armstate`;
    `[word_sub stackpointer (word(sk + w)),sk + w;
      tlsb:int64,libs2n_tls_size]`]
    S2N_HSL_HEAP_KEEP) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL] THEN CONJ_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The room of the first message of the unprocessed bytes hb ++ d: if the    *)
(* bytes read and sent are not in an exit class, a message that begins in    *)
(* hb ++ d fits the capacity of handshake.io, 17413 bytes (the class X10     *)
(* otherwise). The same lemma, with the same proof, is the first lemma of    *)
(* the derivation of the statement of the loop from its parts.               *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_ROOM_OF_NOEXIT = prove
 (`!P cfg g (hb:byte list) (d:byte list) (ri':tls_rec list) (p:bool).
     ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g) /\ tls_srv_reads P cfg g /\
     tls_g_S g = tls_g_wire P g /\ tls_g_fl g = [] /\
     tls_g_ri g = APPEND ri' [TlsRec (word 22) d p] /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F)
     ==> s2n_mp_room hb d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC o
    check (fun th -> is_exists(concl th))) THEN
  SUBGOAL_THEN `tls_srv_waits (st:tls_server_state)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "tls_srv_reads"
      with Failure _ -> false)) THEN
    REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `st1:tls_server_state` STRIP_ASSUME_TAC)
      (K ALL_TAC))) THEN
    SUBGOAL_THEN `st:tls_server_state = st1` SUBST1_TAC THENL
     [MATCH_MP_TAC TLS_SRV_TRACE_DET THEN
      MAP_EVERY EXISTS_TAC [`P:tls_prims`; `cfg:tls_cfg`;
                            `tls_g_ss g`; `tls_g_tr g`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g)
        (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
        (APPEND hb d) st F` THEN
      REWRITE_TAC[tls_view_mid] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_g_S g = tls_srv_wire P (tls_g_tr g) (tls_g_ss g)
                  (tls_g_ro g)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tls_g_wire; APPEND_NIL]; ALL_TAC] THEN
  REWRITE_TAC[s2n_mp_room] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `ri':tls_rec list`; `d:byte list`; `p:bool`; `tls_g_ro g`;
                `tls_g_R g`; `tls_g_rest g`; `tls_g_S g`; `hb:byte list`;
                `st:tls_server_state`] TLS_HS_FITS_OF_MID) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `tls_g_ri g = APPEND ri' [TlsRec (word 22) d p]`
      then UNDISCH_TAC `tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g)
        (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
        (APPEND hb d) st F` THEN REWRITE_TAC[th] THEN DISCH_TAC
      else NO_TAC) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_hio_cap]);;

(* ------------------------------------------------------------------------- *)
(* The frame of the statements is reflexive: the postcondition holds at the  *)
(* entry state itself if it holds there by the escape.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_REGIONS_REFL = prove
 (`!regions:(int64#num)list.
     (=) subsumed MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE] THENL
   [MATCH_ACCEPT_TAC(ISPEC `(=):armstate->armstate->bool` SUBSUMED_REFL);
    MATCH_MP_TAC SUBSUMED_ID_SEQ THEN CONJ_TAC THENL
     [SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`] THEN
      MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
      CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV;
      FIRST_ASSUM ACCEPT_TAC]]);;

let S2N_CALL_FRAME_REFL = prove
 (`(=) subsumed
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                X29; X30; SP] ,,
     MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
       130720)),sk + 130720);
                memory :> bytes(tlsb,libs2n_tls_size);
                memory :> bytes(ka,kl);
                memory :> bytes(eloc,4)] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_ID_SEQ THEN CONJ_TAC) THEN
  FIRST [MATCH_ACCEPT_TAC S2N_CALL_REGIONS_REFL; SUBSUMED_ID_MAYCHANGE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The postcondition of the statement for d = [] at the return of the tail:  *)
(* g' = g, the heap h of the entry, the head invariant of the tail.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_EQ_POST_STMT =
 `!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
   kv P cfg fair_r fair_w conn recvf sendf rctx sctx tlsb io iol inpf outpf
   (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (h:H) g
   (hb:byte list) (s:armstate).
    MEM (conn,4280) (live h) /\ tls_cont P cfg g g /\ tls_mp_shape g hb g /\
    heap_repr h s /\ read X0 s = word 0 /\
    s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
      conn recvf sendf rctx sctx io iol inpf outpf live h g s
    ==> ?g'. s2n_drv_mp_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
               cipv kv P cfg fair_r fair_w conn recvf sendf rctx sctx tlsb io
               iol inpf outpf heap_repr live g hb g' s`;;

let S2N_CALL_EQ_POST = prove(S2N_CALL_EQ_POST_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_drv_head"
        with Failure _ -> false)
    then MP_TAC(MATCH_MP S2N_MP_HEAD_TIES th) else NO_TAC) THEN
  STRIP_TAC THEN
  EXISTS_TAC `g:tls_ghost` THEN REWRITE_TAC[s2n_drv_mp_post] THEN
  EXISTS_TAC `h:H` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    DISJ1_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The intermediate assertions at the labels: the precondition of the loop   *)
(* (offset 80) without its first two conjuncts (the code and the program     *)
(* counter), with n = LENGTH d, and the one of the tail (offset 708) without *)
(* them. The term of the antecedent of a statement is the list of facts that *)
(* its instance needs.                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_call_parts (stmt:term) =
  let (vs,bod) = strip_forall stmt in
  let (ant,ens) = dest_imp bod in
  let (_,args) = strip_comb ens in
  let (sv,pb) = dest_abs (el 1 args) in
  (ant,sv,conjuncts pb);;

let S2N_CALL_Q80 =
  let (_,sv,cs) =
    s2n_call_parts S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT in
  let q = vsubst [`LENGTH (d:byte list)`,`n:num`]
            (mk_abs(sv,list_mk_conj(tl(tl cs)))) in
  fun () -> q;;

let S2N_CALL_Q708 =
  let (_,sv,cs) = s2n_call_parts (concl S2N_MP_TAIL708) in
  let q = mk_abs(sv,list_mk_conj(tl(tl cs))) in
  fun () -> q;;

(* ------------------------------------------------------------------------- *)
(* The facts that the simulation of the prologue needs: the connection is    *)
(* not NULL, the code and the stack are aligned, the stack window is apart   *)
(* from the image, from the regions (ea,el) and from the connection (a live  *)
(* block of the allocator, hence inside its regions).                        *)
(* ------------------------------------------------------------------------- *)

let s2n_call_envu asl =
  let envth =
    snd(find (fun (_,th) -> has_const_named "s2n_srv_env_hyp" (concl th))
             asl) in
  CONJUNCTS(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_srv_env_stack;
    s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS; ALL_APPEND; ALL]
    envth);;

let S2N_CALL_FACTS_TAC =
  W(fun (asl,w) ->
    let cs = s2n_call_envu asl in
    let get tm =
      try find (fun th -> concl th = tm) cs
      with Failure _ ->
        failwith ("S2N_CALL_FACTS_TAC: no " ^ string_of_term tm) in
    let nc = get `~(conn:int64 = word 0)`
    and w_img = get `nonoverlapping
      (word_sub stackpointer (word (sk + 130720)),sk + 130720)
      (word pc:int64,846976)`
    and w_ea = get `nonoverlapping
      (word_sub stackpointer (word (sk + 130720)),sk + 130720) (ea:int64,el)`
    and w_reg = get `ALL (nonoverlapping
      (word_sub stackpointer (word (sk + 130720)),sk + 130720))
      (regions:(int64#num)list)`
    and am = get `allocator_model regions align
                    (heap_repr:H->armstate->bool) live alloc free`
    and sp_le = get `sk + 130720 <= val(stackpointer:int64)`
    and al = get `aligned 16 (stackpointer:int64)`
    and al4096 = get `aligned 4096 (word pc:int64)`
    and pcb = get `pc + 846976 <= 2 EXP 64` in
    let hr0 = snd(find (fun (_,th) ->
      concl th = `(heap_repr:H->armstate->bool) h s0`) asl) in
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv_mid" (concl th)) asl) in
    let mem = find (fun th ->
      concl th = `MEM (conn:int64,4280) ((live:H->(int64#num)list) h)`)
      (CONJUNCTS(REWRITE_RULE[s2n_drv_inv_mid; s2n_srv_heap; LET_DEF;
                              LET_END_DEF] inv)) in
    let exc = MP (ISPECL [`regions:(int64#num)list`; `align:num`;
                          `heap_repr:H->armstate->bool`;
                          `live:H->(int64#num)list`;
                          `alloc:H->num->int64#H`; `free:H->int64->H`;
                          `h:H`; `s0:armstate`; `conn:int64`; `4280`]
                         S2N_MP_LIVE_REGION)
                 (CONJ am (CONJ hr0 mem)) in
    let cw = MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ exc w_reg) in
    MAP_EVERY ASSUME_TAC
      [nc; w_img; w_ea; mem; cw; sp_le; al; al4096; pcb]);;

(* ------------------------------------------------------------------------- *)
(* The comparison of the cursors, by the ghosts rc and wc of their values:   *)
(* the fact that they are equal (d = []) or different (d <> []), from the    *)
(* record in `in` of the invariant.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_CURSORS_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv_mid" (concl th)) asl) in
    let inrec = find (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_drv_in_rec"
      with Failure _ -> false)
      (CONJUNCTS(REWRITE_RULE[S2N_MP_MID_SPLIT] inv)) in
    let iff = MATCH_MP S2N_CALL_INREC inrec in
    let wc_eq = snd(find (fun (_,th) -> concl th =
      `read (memory :> bytes32 (word_add conn (word 1740))) s0 = wc`) asl)
    and rc_eq = snd(find (fun (_,th) -> concl th =
      `read (memory :> bytes32 (word_add conn (word 1736))) s0 = rc`) asl) in
    let dfacts = map snd (filter (fun (_,th) ->
      concl th = `~(d:byte list = [])` || concl th = `d:byte list = []`)
      asl) in
    ASSUME_TAC (REWRITE_RULE (wc_eq::rc_eq::dfacts) iff));;

(* ------------------------------------------------------------------------- *)
(* The invariant and the heap at the state after the prologue, by S2N_CALL_  *)
(* JINV: the frame fact for the stack window and the thread-local block      *)
(* gives the agreement of the memory of the two states outside them.         *)
(* ------------------------------------------------------------------------- *)

let s2n_call_prims =
 `s2n_prims_of (H:tls_hashf) (SEAL:tls_sealf) (OPEN:tls_openf) (pub:tls_pubf)
    (pt:tls_ptf) (dh:tls_dhf) (ptv:num->byte list->bool)
    (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32)`;;

let s2n_call_w =
 `[word_sub stackpointer (word (sk + 130720)),sk + 130720; tlsb:int64,36]`;;

let S2N_CALL_JINV_TAC (dt:term) =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    let (_,se) = s2n_mp_cur_state asl in
    let (fr1,_,_) = s2n_mp_frames s2n_call_w in
    S2N_MP_FRAME_FACT_TO_TAC s2n_call_w se THEN
    SUBGOAL_THEN
     (vsubst [se,`s':armstate`]
      `!a:int64. ALL (nonoverlapping (a,1))
         [word_sub stackpointer (word (sk + 130720)),sk + 130720;
          tlsb:int64,36]
         ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s0`)
     ASSUME_TAC THENL
     [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [s2n_call_w;`a:int64`;s0;se]
               (CONJUNCT2(CONJUNCT2 S2N_MP_FRAME_KEEP))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM(fun th ->
            if concl th = mk_comb(mk_comb(fr1,s0),se) then ACCEPT_TAC th
            else NO_TAC)];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    let th = INST [`130720`,`w:num`; s0,`s:armstate`; se,`s':armstate`;
                   s2n_call_prims,`P:tls_prims`; dt,`d:byte list`]
               (SPEC_ALL S2N_CALL_JINV) in
    MP_TAC th THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]);;

(* a W register of the loop is the low half of the X register that the       *)
(* simulation has as a zero extension of the cursor                          *)

let S2N_CALL_W_TAC (wname:string) (x:term) =
  W(fun (asl,w) ->
    let sc = rand(lhand w) in
    SUBGOAL_THEN
     (mk_eq(mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
                            mk_const(wname,[])),sc),x)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The prologue: the first 12 instructions (up to the comparison of the      *)
(* cursors and the branch at offset 44), and the 8 more of the path d <> []  *)
(* (the addresses of the tables, the saves of x21, x22, x25 and x26). The    *)
(* end state: the stack addresses of the frame in the canonical form, the    *)
(* conjuncts of the intermediate assertion proved from the facts of the      *)
(* simulation (the stack slots in the form word_sub stackpointer (word k),   *)
(* the addresses in the image as sums, the W registers from the X ones) and  *)
(* the invariant, the heap and the position from S2N_CALL_JINV.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_PRO_HEAD_TAC =
  S2N_CALL_CURSORS_TAC THEN
  ARM_STEPS_TAC S2N_CALL_EXEC (1--3) THEN
  S2N_PC_TAC [REWRITE_RULE[GSYM VAL_EQ_0]
                (ASSUME `~(conn:int64 = word 0)`)] THEN
  ARM_STEPS_TAC S2N_CALL_EXEC (4--8) THEN
  ARM_STEPS_TAC S2N_CALL_EXEC [9] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CALL_EXEC (10--12) THEN
  S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];;

let S2N_CALL_PRO_NE_STEPS =
  S2N_CALL_PRO_HEAD_TAC THEN
  ARM_STEPS_TAC S2N_CALL_EXEC [13] THEN
  ARM_STEPS_TAC S2N_CALL_EXEC [14] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CALL_EXEC (15--17) THEN
  ARM_STEPS_TAC S2N_CALL_EXEC [18] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CALL_EXEC (19--20) THEN
  S2N_MP_STACK_CANON_FROM "s0" THEN S2N_MP_FINAL_TAC;;

let S2N_CALL_PRO_EQ_STEPS =
  S2N_CALL_PRO_HEAD_TAC THEN
  S2N_MP_STACK_CANON_FROM "s0" THEN S2N_MP_FINAL_TAC;;

let S2N_CALL_FIN_TAC (dt:term) (ws:tactic list) =
  S2N_CALL_JINV_TAC dt THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC S2N_MP_STACK_EQS THEN
  REPEAT CONJ_TAC THEN
  TRY (FIRST [FIRST_ASSUM ACCEPT_TAC;
              REWRITE_TAC[WORD_ADD] THEN FIRST_ASSUM ACCEPT_TAC]) THENL ws;;

(* the case d <> []: the prologue, then the theorem of the loop *)

let S2N_CALL_PRO_NE_TAC =
  S2N_CALL_PRO_NE_STEPS THEN
  S2N_CALL_FIN_TAC `d:byte list`
   [S2N_CALL_W_TAC "W2" `wc:int32`;
    S2N_CALL_W_TAC "W3" `rc:int32`;
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[]];;

let S2N_CALL_LOOP_TAC =
  let th = INST [`LENGTH (d:byte list)`,`n:num`]
             (SPEC_ALL S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2) in
  MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* the case d = []: the prologue to the offset 708 *)

let S2N_CALL_PRO_EQ_TAC =
  S2N_CALL_PRO_EQ_STEPS THEN
  S2N_CALL_FIN_TAC `[]:byte list`
   [S2N_CALL_W_TAC "W2" `wc:int32`;
    S2N_CALL_W_TAC "W3" `rc:int32`];;

(* the state s0 of the prologue: the primitives of the environment           *)
(* substituted, the cursors of `in` as ghosts, the facts of the environment  *)

let S2N_CALL_PRO_INIT_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `P:tls_prims`
    then SUBST_ALL_TAC th else NO_TAC) THEN
  GHOST_INTRO_TAC `rc:int32`
    `read (memory :> bytes32 (word_add conn (word 1736)))` THEN
  GHOST_INTRO_TAC `wc:int32`
    `read (memory :> bytes32 (word_add conn (word 1740)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_CALL_FACTS_TAC;;

(* ------------------------------------------------------------------------- *)
(* The case d = []. If the bytes read and sent are in an exit class, the     *)
(* escape of the postcondition holds at the entry state (the tie of the      *)
(* region of the callbacks is in the invariant). Otherwise the facts that    *)
(* the tail needs (S2N_MP_OK_ABS, the room, the handshake is not complete)   *)
(* are derived from the invariant at any state of the precondition.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_EQ_EXIT_TAC =
  MATCH_MP_TAC ENSURES_ALREADY THEN CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC cs THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_drv_inv_mid]
        (find (fun c -> try fst(dest_const(fst(strip_comb(concl c)))) =
                            "s2n_drv_inv_mid" with Failure _ -> false)
              cs)))) THEN
    DISJ2_TAC THEN DISJ1_TAC THEN
    MATCH_MP_TAC S2N_MP_ESCAPE_AT_HEAD THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ACCEPT_TAC S2N_CALL_FRAME_REFL];;

let s2n_call_eq_facts =
 `tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ tls_g_S g = tls_g_wire P g /\
  tls_hs_incomplete hb /\ s2n_mp_room hb [] /\
  (~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) \/ hb = []) /\
  tls_cont P cfg g g /\ tls_mp_shape g hb g /\
  MEM (conn:int64,4280) ((live:H->(int64#num)list) (h:H))`;;

let S2N_CALL_EQ_FACTS_TAC =
  GEN_TAC THEN BETA_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cs THEN
    (let inv = find (fun c ->
       try fst(dest_const(fst(strip_comb(concl c)))) = "s2n_drv_inv_mid"
       with Failure _ -> false) cs in
     MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[APPEND_NIL]
       (REWRITE_RULE[s2n_drv_inv_mid; s2n_srv_heap; LET_DEF; LET_END_DEF]
          inv))))) THEN
  MP_TAC(REWRITE_RULE[APPEND_NIL]
    (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `hb:byte list`;
            `[]:byte list`; `ri':tls_rec list`; `p:bool`] S2N_MP_OK_ABS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(REWRITE_RULE[APPEND_NIL]
    (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `hb:byte list`;
            `[]:byte list`; `ri':tls_rec list`; `p:bool`]
           S2N_CALL_ROOM_OF_NOEXIT)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         DISJ1_TAC THEN FIRST_ASSUM(fun th ->
           if try fst(dest_const(fst(strip_comb(concl th)))) = "tls_srv_reads"
              with Failure _ -> false
           then ACCEPT_TAC(MATCH_MP TLS_SRV_READS_NFIN th) else NO_TAC)];;

(* the precondition without the case fact ~tls_srv_exit *)

let S2N_CALL_DROP_EXIT_TAC =
  W(fun (asl,w) ->
    let pre = el 1 (snd(strip_comb w)) in
    let (sv,body) = dest_abs pre in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(sv,lhand body)) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC]);;

(* the tail from the offset 708 (S2N_MP_TAIL708), with the postcondition of  *)
(* the statement (S2N_CALL_EQ_POST) and the larger frame of the statement    *)

let S2N_CALL_EQ_TAIL_TAC =
  W(fun (asl,w) ->
    let (ant,_,_) = s2n_call_parts (concl S2N_MP_TAIL708) in
    let tail = MATCH_MP (SPEC_ALL S2N_MP_TAIL708)
      (end_itlist CONJ (map (fun c ->
         try snd(find (fun (_,th) -> concl th = c) asl)
         with Failure _ ->
           failwith ("S2N_CALL_EQ_TAIL_TAC: no " ^ string_of_term c))
         (conjuncts ant))) in
    let targs = snd(strip_comb (concl tail)) and wargs = snd(strip_comb w) in
    let pt = el 1 targs and qt = el 2 targs and ct = el 3 targs in
    let qe = el 2 wargs and ce = el 3 wargs in
    let th0 = ISPECL [pt;ct;ce;qt;qe] ENSURES_POSTCONDITION_THM_GEN in
    MATCH_MP_TAC th0 THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
      DISJ1_TAC THEN REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             MATCH_MP_TAC S2N_CALL_EQ_POST THEN EXISTS_TAC `h:H` THEN
             REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      GEN_REWRITE_TAC I [GSYM (ISPECL [ct;ce] subsumed)] THEN
      ALLOC_SUBSUMED_TAC (S2N_HSL_FRAME_IDEMPOT_RULE ce);
      ACCEPT_TAC tail]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_ENTRY_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_CASES_TAC `d:byte list = []` THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `d:byte list = []` then SUBST_ALL_TAC th else NO_TAC) THEN
    MATCH_MP_TAC S2N_CALL_ENSURES_SPLIT THEN
    EXISTS_TAC `\s:armstate. tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)` THEN
    BETA_TAC THEN CONJ_TAC THENL
     [S2N_CALL_EQ_EXIT_TAC;
      MATCH_MP_TAC S2N_CALL_PURE THEN EXISTS_TAC s2n_call_eq_facts THEN
      CONJ_TAC THENL
       [S2N_CALL_EQ_FACTS_TAC;
        DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
        REWRITE_TAC[APPEND_NIL] THEN S2N_CALL_DROP_EXIT_TAC THEN
        S2N_CALL_SEQ_TAC `pc + 429744 + 708` (S2N_CALL_Q708()) THEN
        CONJ_TAC THENL
         [S2N_CALL_PRO_INIT_TAC THEN S2N_CALL_PRO_EQ_TAC;
          S2N_CALL_EQ_TAIL_TAC]]];
    S2N_CALL_SEQ_TAC `pc + 429744 + 80` (S2N_CALL_Q80()) THEN
    CONJ_TAC THENL
     [S2N_CALL_PRO_INIT_TAC THEN S2N_CALL_PRO_NE_TAC;
      S2N_CALL_LOOP_TAC]];;

let S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
        S2N_CALL_ENTRY_TAC);;
