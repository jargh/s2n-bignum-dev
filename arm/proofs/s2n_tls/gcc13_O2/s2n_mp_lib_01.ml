(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The tactics and the lemmas for the proofs of the paths of the loop of     *)
(* s2n_handshake_message_process (the statement of the label at offset 80 of *)
(* s2n_handshake_message_process_spec.ml): the symbolic simulation of the    *)
(* function and of its calls, the facts of the invariant that the paths      *)
(* need, the exits, the checks of the table entry and the handlers, the      *)
(* trees of the proofs of the paths (the statements of                       *)
(* s2n_mp_parts_spec.ml).                                                    *)
(*                                                                           *)
(* This file is part 1 of 10; each file needs the one before.                *)
(* ========================================================================= *)

needs "common/tls13_server_nfin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_parse_header_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_request_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_checkpoint_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_entry_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_keep.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_sendblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_append_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_proof.ml";;

(* the proved form of the lemma on the invariant of a handler that has *)
(* returned replaces the assumed one under its name                    *)

let S2N_MP_SENDBLIND = S2N_MP_SENDBLIND_PROVED;;

let S2N_MP_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_message_process";
                         "s2n_connection_apply_error_blinding";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_apply_error_blinding(guard) for a guard that holds NULL    *)
(* (the guard of this function after a handler that succeeded): it returns   *)
(* 0 (a copy of S2N_RFR_BLIND0 of s2n_read_full_record_proof.ml). It uses 80 *)
(* bytes of stack.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_BLIND0 = prove
 (`!guard pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; guard,8] /\
     ~(guard = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_apply_error_blinding) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = guard /\
               read (memory :> bytes64 guard) s = word 0)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)])`,
  let ex = S2N_MP_EXEC in
  MAP_EVERY X_GEN_TAC [`guard:int64`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN X_GEN_TAC `stackpointer:int64` THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(guard:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* the GOT slot of memset, from the relocated slots of the environment *)

let S2N_MP_ENV_GOT_MEMSET = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_memset))) s = imp "memset"`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xffdd0]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statements that are proved: those of the spec file with the room that *)
(* the copies into handshake.io need (the first message of hb ++ d fits the *)
(* capacity that s2n_int_hio guarantees, 17413: under ~tls_srv_exit it is a *)
(* consequence of the statement, as the exit class X10 says) as one more *)
(* conjunct of the precondition. *)
(* ------------------------------------------------------------------------- *)


let S2N_MP_CALL_X_STMT =
  S2N_MP_ADD_PRE S2N_MP_EXTRA_PRE
   S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () = if frees S2N_MP_LOOP_X_STMT <> [] || frees S2N_MP_CALL_X_STMT <> []
         then failwith "S2N_MP_X_STMT";;

(* the facts about the unprocessed bytes that the paths need and that come   *)
(* from ~tls_srv_exit (the classes X9 and X10: TLS_X9_OF_MID, TLS_X10_OF_MID *)
(* ), proved from the abstract layer (the statement is that of the facts     *)
(* that the proof of TLS_MP_HEAD_OK uses)                                    *)

let S2N_MP_NO_X9_STMT =
 `!P cfg g (hb:byte list) (d:byte list) ri' p.
     ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g) /\ tls_srv_reads P cfg g /\
     tls_g_S g = tls_g_wire P g /\ tls_g_fl g = [] /\
     tls_g_ri g = APPEND ri' [TlsRec (word 22) d p] /\ tls_hs_incomplete hb /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F) /\
     4 <= LENGTH (APPEND hb d)
     ==> LENGTH (APPEND hb d) <=
         4 + tls_num [EL 1 (APPEND hb d); EL 2 (APPEND hb d);
                      EL 3 (APPEND hb d)]`;;

let S2N_MP_NO_X9 = prove(S2N_MP_NO_X9_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC o
    check (fun th -> is_exists(concl th))) THEN
  (* the state of the view waits: it is the state of the trace *)
  SUBGOAL_THEN `tls_srv_waits (st:tls_server_state)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "tls_srv_reads"
      with Failure _ -> false)) THEN
    REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `st1:tls_server_state` STRIP_ASSUME_TAC) (K ALL_TAC)))
        THEN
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
   [FIRST_X_ASSUM(fun th ->
      if concl th = `tls_g_S g = tls_g_wire P g` then
        GEN_REWRITE_TAC LAND_CONV [th] else NO_TAC) THEN
    REWRITE_TAC[tls_g_wire] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `tls_g_fl g = ([]:tls_ev list)` then
        REWRITE_TAC[th; APPEND_NIL] else NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun ri ->
    if concl ri = `tls_g_ri g = APPEND ri' [TlsRec (word 22) d p]` then
      FIRST_ASSUM(fun v ->
        if try fst(dest_const(fst(strip_comb(concl v)))) = "tls_view_mid"
           with Failure _ -> false
        then ASSUME_TAC(REWRITE_RULE[ri] v) else NO_TAC)
    else NO_TAC) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `ri':tls_rec list`; `d:byte list`; `p:bool`; `tls_g_ro g`;
                `tls_g_R g`; `tls_g_rest g`; `tls_g_S g`; `hb:byte list`;
                `st:tls_server_state`] TLS_X9_OF_PEND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[tls_hs_incomplete; tls_hs_complete] THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The exit case at a state of the head: if the bytes read and sent are in   *)
(* an exit class the escape holds at any state with the ties of the region.  *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_ESCAPE_AT_HEAD = prove
 (`!P cfg fr fw io iol inpf outpf g s.
     tls_srv_exit P cfg (tls_g_R g) (tls_g_S g) /\
     inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
     outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g
     ==> s2n_drv_escape P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_drv_escape] THEN
  EXISTS_TAC `g:tls_ghost` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TLS_STEP_ADV; tls_oc_post] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_ADV_REFL) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The failed outcome from the view of the unprocessed bytes u: the step of *)
(* the abstract machine from g to g itself, whatever the code did next (the *)
(* rejected message and the bytes after it are the pending bytes). *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_FAILED_STEP = prove
 (`!P cfg fr fw g u.
     tls_g_fl g = [] /\ tls_g_rest g = [] /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) u st F)
     ==> tls_step P cfg fr fw g g OcFailed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TLS_STEP_ADV; tls_oc_post] THEN
  CONJ_TAC THENL [REWRITE_TAC[TLS_ADV_REFL]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:byte list`; `st:tls_server_state`] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `tls_g_fl g = []` then REWRITE_TAC[th; APPEND_NIL]
      else NO_TAC) THEN
    MATCH_MP_TAC TLS_VIEW_OF_MID_ANY THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tls_rec_atmost_one; LENGTH] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The start of every proof of a path: the environment unfolded into atoms, *)
(* the contracts of __tls_get_addr for the error reports, the ghost state in *)
(* pieces and the ghost values of the fields of the connection that the code *)
(* reads (the stuffers `in` and handshake.io, the position of the
   handshake). *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_ENV_TAC =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_srv_env_hyp" (concl th) then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC) THEN
  (* the primitives: the simulation rewrites the goal with P = s2n_prims_of  *)
  (* ..., so substitute it everywhere at the start                           *)
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `P:tls_prims`
    then SUBST_ALL_TAC th else NO_TAC);;

let S2N_MP_GHOST_LIST =
 [`idata:int64`, `read (memory :> bytes64 (word_add conn (word 1712)))`;
  `isize:int32`, `read (memory :> bytes32 (word_add conn (word 1720)))`;
  `irc:int32`, `read (memory :> bytes32 (word_add conn (word 1736)))`;
  `iwc:int32`, `read (memory :> bytes32 (word_add conn (word 1740)))`;
  `ihwm:int32`, `read (memory :> bytes32 (word_add conn (word 1744)))`;
  `ifl:byte`, `read (memory :> bytes8 (word_add conn (word 1748)))`;
  `iodata:int64`, `read (memory :> bytes64 (word_add conn (word 1872)))`;
  `iosz:int32`, `read (memory :> bytes32 (word_add conn (word 1880)))`;
  `iorc:int32`, `read (memory :> bytes32 (word_add conn (word 1896)))`;
  `iowc:int32`, `read (memory :> bytes32 (word_add conn (word 1900)))`;
  `iohwm:int32`, `read (memory :> bytes32 (word_add conn (word 1904)))`;
  `iofl:byte`, `read (memory :> bytes8 (word_add conn (word 1908)))`;
  `sm32:int32`, `read (memory :> bytes32 (word_add conn (word 2060)))`;
  `ht32:int32`, `read (memory :> bytes32 (word_add conn (word 2028)))`;
  `mn32:int32`, `read (memory :> bytes32 (word_add conn (word 2032)))`;
  `ioall:int32`, `read (memory :> bytes32 (word_add conn (word 1884)))`;
  `iogrow:byte`, `read (memory :> bytes8 (word_add conn (word 1888)))`;
  `hdata:int64`, `read (memory :> bytes64 (word_add conn (word 1632)))`;
  `hhwm:int32`, `read (memory :> bytes32 (word_add conn (word 1664)))`;
  `hsz:int32`, `read (memory :> bytes32 (word_add conn (word 1640)))`;
  `hfl:byte`, `read (memory :> bytes8 (word_add conn (word 1668)))`;
  `brc:int32`, `read (memory :> bytes32 (word_add conn (word 1696)))`;
  `bwc:int32`, `read (memory :> bytes32 (word_add conn (word 1700)))`;
  `bfl:byte`, `read (memory :> bytes8 (word_add conn (word 1708)))`;
  `bdata:int64`, `read (memory :> bytes64 (word_add conn (word 1672)))`;
  `bsz:int32`, `read (memory :> bytes32 (word_add conn (word 1680)))`;
  `xd:num`, `read (memory :> bytes(word_add (idata:int64)
                                       (word(val(irc:int32))),
                                    val(iwc:int32) - val(irc:int32)))`];;

(* the 32-bit registers W2 and W3 of the loop (the write and the read       *)
(* cursor of `in`): the 32-bit instructions read the 64-bit registers, so    *)
(* the ghosts x2, x3 of X2, X3 and the facts word_zx x2 = iwc (S2N_MP_W_TAC) *)
(* are needed for the flags of the comparisons                               *)

let S2N_MP_GHOSTS_TAC =
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  GHOST_INTRO_TAC `x3:int64` `read X3` THEN
  MAP_EVERY (fun (v,t) -> GHOST_INTRO_TAC v t) S2N_MP_GHOST_LIST;;

let S2N_MP_W_TAC =
  SUBGOAL_THEN `word_zx(x2:int64):int32 = iwc` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read W2 s0 = iwc` then MP_TAC th
                          else NO_TAC) THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `word_zx(x3:int64):int32 = irc` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read W3 s0 = irc` then MP_TAC th
                          else NO_TAC) THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the constants of the registers and of the PC as single numerals *)

let S2N_MP_NORM_TAC =
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

(* the unfolded invariant of the stuffers: from the invariant of the state *)

let S2N_MP_INT_CORE_HIO = prove
 (`!pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live (h:H) g s.
     s2n_drv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h
                      g s
     ==> s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s /\
         s2n_int_bufs conn live h s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_int_core] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* the two equations of the invariant that rewrite val of ghosts: stated in *)
(* the direction that keeps the ghosts of the registers (the simulation     *)
(* rewrites with equational assumptions)                                     *)

let S2N_MP_FLIP_TAC =
  FIRST_X_ASSUM(fun th ->
    if concl th = `val (iowc:int32) = val (iohwm:int32)`
    then ASSUME_TAC(SYM th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if (try lhand(concl th) = `val (iwc:int32)` with Failure _ -> false) &&
       not (is_numeral(rand(concl th)))
    then ASSUME_TAC(SYM th) else NO_TAC);;

let S2N_MP_ADDR_RULE =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV THENC
            DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV);;

let S2N_MP_INT_CORE_HEAP = prove
 (`!pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live (h:H) g s.
     s2n_drv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h
                      g s
     ==> s2n_int_heap pc cfg conn live h
           (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_int_core] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the invariant that the code needs, from its unfolding at the *)
(* state s0 (the ghost values of the fields of the connection rewrite the *)
(* reads), and the GOT slots, the tables and the contracts of
   __tls_get_addr. *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_ghost_eqs asl =
  map snd (filter (fun (_,th) ->
    let c = concl th in
    is_eq c &&
    (match lhand c with
       Comb(Comb(Const("read",_),
                 Comb(Comb(Const(":>",_),Const("memory",_)),_)),
            Var("s0",_)) -> is_var (rand c)
     | _ -> false)) asl);;

(* the facts of the entry about the saved registers and the return address   *)
(* are at stackpointer - k; the loads of the epilogue (ldp at [sp,#k]) have  *)
(* the addresses (stackpointer - 96) + (96 - k): state them in that form. *)

let S2N_MP_STACK_EQS =
  map (fun k ->
    let a =
      mk_comb(mk_comb(`word_sub:int64->int64->int64`,`stackpointer:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
    let b = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `word_sub stackpointer (word 96):int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral(96 - k))) in
    prove(mk_eq(a,b),CONV_TAC WORD_RULE)) [88;80;72;64;56;48;40;32;24];;

let S2N_MP_STACK_NORM_TAC =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       (match lhand c with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                    Comb(Const("bytes64",_),Comb(Comb(Const("word_sub",_),
                      Var("stackpointer",_)),_)))),_) -> true
        | _ -> false)
    then REWRITE_RULE S2N_MP_STACK_EQS th else th);;

(* the facts of the heap part of the invariant about the blocks of the       *)
(* connection (the shape of the stuffers, their blobs, the blocks that the   *)
(* connection owns and that they are pairwise apart), as facts about the     *)
(* ghosts: those that do not mention the state s0                            *)

let s2n_mp_sublist idxs l = map (fun i -> el i l) idxs;;

let S2N_MP_OWNED_TAC =
  W(fun (asl,w) ->
    let ic = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_int_core" (concl th)) asl) in
    let th = REWRITE_RULE[s2n_int_heap] (MATCH_MP S2N_MP_INT_CORE_HEAP ic) in
    let unf = REWRITE_RULE (s2n_mp_ghost_eqs asl)
      o S2N_MP_ADDR_RULE
      o REWRITE_RULE[s2n_int_shape; s2n_int_blobs; s2n_owned; s2n_fp_blk;
                     ALL; PAIRWISE; LET_DEF; LET_END_DEF] in
    let cs = CONJUNCTS th in
    let cs' = flat(map (CONJUNCTS o unf) (s2n_mp_sublist [0;1;2;3] cs)) in
    let is_bit th =
      match concl th with
        Comb(Comb(Const("bit",_),_),_) -> true
      | Comb(Const("~",_),Comb(Comb(Const("bit",_),_),_)) -> true
      | _ -> false in
    let bitfacts = filter is_bit (cs' @ map snd asl) in
    let cs'' = map (fun th -> if is_bit th then th else REWRITE_RULE bitfacts
      th) cs' in
    let ok th = not (free_in `s0:armstate` (concl th)) in
    MAP_EVERY ASSUME_TAC (filter ok cs''));;

let S2N_MP_FACTS_TAC =
  S2N_MP_W_TAC THEN
  S2N_MP_STACK_NORM_TAC THEN
  W(fun (asl,w) ->
    let invth = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv_mid" (concl th)) asl) in
    let th = REWRITE_RULE (s2n_mp_ghost_eqs asl)
      (REWRITE_RULE[s2n_drv_inv_mid; s2n_drv_mem_mid; s2n_drv_in_rec;
                    s2n_drv_buf_in; s2n_srv_hs_in; s2n_srv_fields_in;
                    s2n_srv_heap; LET_DEF; LET_END_DEF] invth) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_MP_FLIP_TAC THEN
  W(fun (asl,w) ->
    let ic = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_int_core" (concl th)) asl) in
    let th = REWRITE_RULE (s2n_mp_ghost_eqs asl)
      (S2N_MP_ADDR_RULE
        (REWRITE_RULE[s2n_int_hio; s2n_int_bufs; s2n_int_stuffer; ALL;
                      LET_DEF; LET_END_DEF]
          (MATCH_MP S2N_MP_INT_CORE_HIO ic))) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_MP_OWNED_TAC THEN
  W(fun (asl,w) ->
    let envth = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Comb(Comb(Comb(Const("s2n_srv_env",_),_),_),_),_),_) -> true
      | _ -> false) asl) in
    STRIP_ASSUME_TAC(MATCH_MP S2N_HSL_ENV_GOT envth) THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_MP_ENV_GOT_MEMSET envth) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env] envth)) THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "tls_get_addr_contract" (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  S2N_PCREL_MEMORY_TAC;;

(* ------------------------------------------------------------------------- *)
(* The simulation: the calls by the theorems of the callees, S2N_RUN_TAC up *)
(* to the next branch that it cannot resolve. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_MP_EXEC, th);;

let S2N_MP_CS = S2N_MP_SIM
  S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;


let s2n_mp_debug = ref false;;
let s2n_mp_dbg_fn = ref (fun (g:goal) -> ());;

(* S2N_MP_RUN_TAC: S2N_RUN_TAC of common.ml, stopping also when the PC of
   the *)
(* current state is not known (a load from memory with no known contents)    *)
(* and at the offsets in stops. *)

let S2N_MP_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_MP_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_MP_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_MP_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match (try pc_offset (value asl pcread s) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         if !s2n_mp_debug then (Printf.printf "RUN s%d pc+%d\n%!" (k-1) n;
           !s2n_mp_dbg_fn gl);
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_MP_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_MP_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_MP_SUBS =
 [layout "s2n_calculate_stacktrace",
  (fun k -> S2N_MP_CS [`pc:num`; `read X30 s`] k)];;

let S2N_MP_RUN0 = S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [];;

(* The end of a path: the final state, and the frame of the goal (which has *)
(* the regions of the allocator as a component) from the frame that the      *)
(* simulation accumulated, by ALLOC_MONOTONE_MAYCHANGE_TAC with the *)
(* idempotence of the frame of the goal. *)

let S2N_MP_FRAME_TAC =
  W(fun (asl,w) ->
    ALLOC_MONOTONE_MAYCHANGE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator
      w))));;

let S2N_MP_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MP_FRAME_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MP_FRAME_TAC]);;

(* The postcondition of a path that fails with a code that the callee names: *)
(* the registers restored, the failed outcome from the entry ghost state (g' *)
(* = g: S2N_MP_FAILED_STEP), the heap and the ties kept by the frame W of
   the *)
(* path (the regions that it writes, as a list), and the code not of the
   type *)
(* blocked. hb_facts are the theorems (about the entry state s0) that give *)
(* the facts of the abstract part. *)

let S2N_MP_BLOCKED_NOT = prove
 (`!e. ~(val(word e:int32) DIV 2 EXP 26 = 3) <=> ~(e MOD 2 EXP 32 DIV 2 EXP 26
   = 3)`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32]);;

(* ------------------------------------------------------------------------- *)
(* The table lookups at the head: the entry of the table of handshakes (TLS *)
(* 1.3, or TLS 1.2 where only the first row entry is known) at the address *)
(* that the code computes from the sign extension of the message number and *)
(* the handshake type shifted by 7 (as in
   s2n_conn_get_current_message_type). *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_SX = prove
 (`!x:int32. val x < 2 EXP 31 ==> word_sx x:int64 = word(val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  MP_TAC(ISPEC `x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let S2N_MP_ADDR = prove
 (`!b:int64 mn:int32 t:int32.
     val mn < 32
     ==> word_add (word_add b (word_shl (word_sx mn) 2))
                  (word_shl (word_zx t) 7) =
         word_add b (word(128 * val t + 4 * val mn))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(mn:int32) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_MP_SX]] THEN
  REWRITE_TAC[word_zx; WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_MP_T13_ENTRY = prove
 (`!pc mn ht (s:armstate).
     read (memory :> bytes(word(pc + 1074704),32768)) s =
     num_of_wordlist tls13_handshakes_gcc13_O2 /\
     val ht < 256 /\ val mn < 32
     ==> read (memory :> bytes32
           (word_add (word_add (word_add (word(pc + 1073152)) (word 1552))
                       (word_shl (word_sx (mn:int32)) 2))
                     (word_shl (word_zx (ht:int32)) 7))) s =
         word(EL (val mn) (tls13_handshake_row_gcc13_O2 (val ht)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word(pc + 1073152)) (word 1552):int64 =
                word(pc + 1074704)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_MP_ADDR] THEN
  MATCH_MP_TAC TLS13_HANDSHAKES_READ_GCC13_O2 THEN ASM_REWRITE_TAC[]);;

(* the entry of the table of handshakes (TLS 1.3 case: the state machine is *)
(* 2) as a fact about the current state *)

let S2N_MP_T13_FACT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`pc:num`; `mn32:int32`; `ht32:int32`; s] S2N_MP_T13_ENTRY)
      THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th ->
          if concl th = `val (mn32:int32) < 30` then MP_TAC th else NO_TAC)
            THEN
        ARITH_TAC];
      DISCH_THEN ASSUME_TAC]);;

(* the record type of the entry of the state machine at the state that the   *)
(* load of the table of handshakes gave (24 bytes per entry) *)

let S2N_MP_ZX = prove
 (`!n. n < 2 EXP 32 ==> word_zx (word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_MP_SMADDR = prove
 (`!st. st < 2 EXP 32
        ==> word_shl (word_add (word_zx (word st:int32):int64)
                               (word_shl (word_zx (word st:int32)) 1)) 3 =
            word(24 * st)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_MP_ZX] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_MP_ROW_BOUND = prove
 (`!t k. k < 32
         ==> EL k (tls13_handshake_row_gcc13_O2 t) < 21`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
  REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let S2N_MP_T13_RT = prove
 (`!pc st (s:armstate).
     read (memory :> bytes(word(pc + 1140240),504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\ st < 21
     ==> read (memory :> bytes8
           (word_add (word(pc + 1140240))
              (word_shl (word_add (word_zx (word st:int32):int64)
                                  (word_shl (word_zx (word st:int32)) 1)) 3)))
          s = word(tls13_sm_record_type_gcc13_O2 st)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `st < 2 EXP 32` (fun th -> REWRITE_TAC[MATCH_MP S2N_MP_SMADDR
    th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `s:armstate`;
                 `word(pc + 1140240):int64`; `pc:num`; `st:num`]
         TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* TLS 1.2 (the state machine is not 2: the position is the first one, the   *)
(* message number 0 and the empty trace): the entry of the table of          *)
(* handshakes is 0 (s2n_drv_t12), and that of the table of message types is  *)
(* the first, with the record type 22.                                       *)

let S2N_MP_T12_READ = prove
 (`!(m:(S,int64->byte)component) s b hs t k.
     read (m :> bytes(b,32768)) s = hs /\ t < 256 /\ k < 32
     ==> read (m :> bytes32(word_add b (word(128 * t + 4 * k)))) s =
         word((hs DIV 2 EXP (8 * (128 * t + 4 * k))) MOD 2 EXP 32)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BYTES32_WBYTES] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `32768`; `hs:num`;
                 `128 * t + 4 * k`; `s:S`]
          (INST_TYPE [`:32`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;

let S2N_MP_T12_ENTRY = prove
 (`!pc mn ht hs12 (s:armstate).
     read (memory :> bytes(word(pc + 1107472),32768)) s = hs12 /\
     val ht < 256 /\ val mn = 0 /\
     (hs12 DIV 2 EXP (8 * (128 * val ht))) MOD 2 EXP 32 = 0
     ==> read (memory :> bytes32
           (word_add (word_add (word(pc + 1107472))
                       (word_shl (word_sx (mn:int32)) 2))
                     (word_shl (word_zx (ht:int32)) 7))) s = word 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(mn:int32) < 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
    THEN
  ASM_SIMP_TAC[S2N_MP_ADDR] THEN
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `s:armstate`;
                 `word(pc + 1107472):int64`; `hs12:num`; `val(ht:int32)`;
                 `val(mn:int32)`] S2N_MP_T12_READ) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_VAL] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* the facts of the head for the two cases of the state machine *)

let S2N_MP_T13_RT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`pc:num`;
                  `EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
                      (val(ht32:int32)))`; s] S2N_MP_T13_RT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_MP_ROW_BOUND THEN
        FIRST_ASSUM(fun th ->
          if concl th = `val (mn32:int32) < 30` then MP_TAC th else NO_TAC)
            THEN
        ARITH_TAC];
      DISCH_THEN ASSUME_TAC]);;

let S2N_MP_PROGRESS12 = prove
 (`!sm:int32 t mn tr.
     ~(sm = word 2) /\ s2n_rel_progress (val sm) t mn tr
     ==> mn = 0 /\ tr = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rel_progress] THEN
  ASM_CASES_TAC `val(sm:int32) = 2` THENL
   [SUBGOAL_THEN `sm:int32 = word 2` ASSUME_TAC THENL
     [MP_TAC(ISPEC `sm:int32` WORD_VAL) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let S2N_MP_T12_FACT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let prog = snd(find (fun (_,th) -> try fst(dest_const(fst(strip_comb(concl
      th)))) = "s2n_rel_progress" with _ -> false) asl) in
    let pth = MATCH_MP S2N_MP_PROGRESS12
      (CONJ (ASSUME `~(sm32:int32 = word 2)`) prog) in
    let t12 = snd(find (fun (_,th) -> try fst(dest_const(fst(strip_comb(concl
      th)))) = "s2n_drv_t12" with _ -> false) asl) in
    let t12th = REWRITE_RULE[s2n_drv_t12] t12 in
    let h0 = SPEC `val(ht32:int32)` (CONJUNCT1 t12th) in
    MP_TAC(SPECL [`pc:num`; `mn32:int32`; `ht32:int32`; `hs12:num`; s]
                 S2N_MP_T12_ENTRY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        ACCEPT_TAC(CONJUNCT1 pth);
        MP_TAC h0 THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
          ACCEPT_TAC]];
      DISCH_THEN ASSUME_TAC]);;

(* zero extension chains of bytes and 32-bit values *)

let S2N_MP_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_MP_ZX_CONV =
  SIMP_CONV[S2N_MP_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_32;
            DIMINDEX_64; ARITH];;

(* the comparison of a record type (a byte, as the code loads it) with a     *)
(* constant: val(word_sub (zx (zx (zx (word r)))) (word k)) = 0 iff r = k    *)

let S2N_MP_CMP_BYTE = prove
 (`!r k. r < 256 /\ k < 256
         ==> (val(word_sub (word_zx (word_zx (word_zx (word
           r:byte):int32):int64)
                                    :int32) (word k:int32)) = 0 <=> r = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `r MOD 4294967296 = r /\ k MOD 4294967296 = k /\
                r MOD 256 = r` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_zx(word_zx(word_zx (word r:byte):int32):int64):int32 =
                word r` SUBST1_TAC THENL
   [CONV_TAC S2N_MP_ZX_CONV THEN
    REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;

(* TLS 1.2: the record type of the first entry of the state machine (the     *)
(* byte at pc + 1140744, from the table of 504 bytes sm12: 22 by
   s2n_drv_t12) *)

let S2N_MP_T12_RT = prove
 (`!pc (s:armstate) sm12.
     read (memory :> bytes(word(pc + 1140744),504)) s = sm12 /\
     sm12 MOD 2 EXP 24 = 22 + 256 * 1 + 65536 * 67
     ==> read (memory :> bytes8 (word(pc + 1140744))) s = word 22`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN
  SUBGOAL_THEN `sm12 MOD 256 = 22` ASSUME_TAC THENL
   [MP_TAC(SPECL [`sm12:num`; `2`; `24`; `8`] MOD_MOD_EXP_MIN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`word(pc + 1140744):int64`; `504`; `1`;
                 `read memory (s:armstate)`] READ_BYTES_MOD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let S2N_MP_T12_RT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let t12 = snd(find (fun (_,th) ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_drv_t12"
      with _ -> false) asl) in
    let t12th = REWRITE_RULE[s2n_drv_t12] t12 in
    MP_TAC(SPECL [`pc:num`; s; `sm12:num`] S2N_MP_T12_RT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC(CONJUNCT2 t12th)];
      DISCH_THEN ASSUME_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The frame of the paths in the form that keeps bytes: the registers (those *)
(* that the ABI permits, X18, and the saved ones that the epilogue restores) *)
(* and the list W of the regions written. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_REGS_KEEP_BYTES = prove
 (`!(a:int64) k (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
        SP])
      s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,num)component) R1 R2.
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
     read (c:(armstate,num)component) s' = read c s)
    ==> (R s s' ==> read c s' = read c s)`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let S2N_MP_FRAME_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
        SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                  MAYCHANGE [X18] ,,
                  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27;
                             X28; X29; X30; SP]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_HSL_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_MP_REGS_KEEP_BYTES];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The frame of the paths with the memory regions W (a list of regions as a *)
(* term), derived from the frame that the simulation accumulated, and the *)
(* bytes outside W that it keeps: for the preservation of the heap. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_FRAME_TM =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; SP] ,,
  MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`;;

let s2n_mp_frame_of w = vsubst [w,`W:(int64#num)list`] S2N_MP_FRAME_TM;;

let S2N_MP_FRAME_KEEP = prove
 (`(!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,8)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
         SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s) /\
   (!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,4)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
         SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s) /\
   (!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,1)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
         SP] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_MP_FRAME_BYTES) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES64; S2N_HSL_READ_BYTES32;
              S2N_HSL_READ_BYTES8] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the frame fact for the list of regions w (a term): the frame with the     *)
(* regions as a list of components and an empty MAP part is the form that
   the *)
(* subsumption tactics know; it is equal to the frame S2N_MP_FRAME_TM *)

let s2n_mp_frames w =
  let f = `\r:int64#num. memory :> bytes r` in
  let comps = rhs(concl(REWRITE_CONV[MAP] (mk_comb(mk_comb(
    `MAP:(int64#num->(armstate,num)component)->(int64#num)list->
         ((armstate,num)component)list`,f),w)))) in
  let fr1 = s2n_mp_frame_of w in
  let leaves tm =
    let rec go tm = match tm with
        Comb(Comb(Const(",,",_),a),b) -> a::go b
      | _ -> [tm] in go tm in
  let ls = leaves fr1 in
  let regs = butlast ls in
  let mc = `MAYCHANGE:((armstate,num)component)list->armstate->armstate->bool`
    in
  let memp = mk_comb(mc,comps) in
  let emp = mk_comb(mc,mk_comb(mk_comb(
    `MAP:(int64#num->(armstate,num)component)->(int64#num)list->
         ((armstate,num)component)list`,f),`[]:(int64#num)list`)) in
  let seq = `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
                  armstate->armstate->bool` in
  let fr2 = itlist (fun a b -> mk_comb(mk_comb(seq,a),b)) regs
              (mk_comb(mk_comb(seq,memp),emp)) in
  let eqth = prove(mk_eq(fr2,fr1),
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]) in
  fr1,fr2,eqth;;

let s2n_mp_cur_state asl =
  let tr = snd(find (fun (_,th) -> maychange_term (concl th)) asl) in
  rand(rator(concl tr)),rand(concl tr);;

let S2N_MP_FRAME_FACT_TAC w =
  let fr1,fr2,eqth = s2n_mp_frames w in
  W(fun (asl,g) ->
    let s' = rand(lhand(fst(dest_conj(fst(dest_disj g))))) in
    let tr = snd(find (fun (_,th) ->
      (maychange_term (concl th) && rand (concl th) = s')) asl) in
    let s = rand(rator(concl tr)) in
    SUBGOAL_THEN (mk_comb(mk_comb(fr1,s),s')) ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [GSYM eqth] THEN
      ALLOC_MONOTONE_MAYCHANGE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE fr2);
      ALL_TAC]);;

(* The preservation of the heap by the frame of W (the heap_repr of the      *)
(* entry state at the current state). *)

let S2N_MP_WIN_TAC =
  FIRST
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN
    W(fun (asl,g) ->
      let w = rand(rand(rator g)) in
      REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC w THEN
      CONJ_TAC THENL [REWRITE_TAC[CONTAINED_REFL]; FIRST_ASSUM ACCEPT_TAC])];;

let S2N_MP_HEAP_KEEP_TAC =
  W(fun (asl,g) ->
    let hrv,args = strip_comb g in
    let h = hd args and s' = hd(tl args) in
    let find_asm p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let am = find_asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let rec last_leaf tm =
      match tm with
        Comb(Comb(Const(",,",_),_),b) -> last_leaf b
      | _ -> tm in
    let map_w c =
      try (match last_leaf (rator(rator c)) with
             Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),w)) -> Some
               w
           | _ -> None)
      with Failure _ -> None in
    (* a heap fact about an earlier state s, with a frame from s to s' *)
    let cands = mapfilter (fun (_,th) ->
      match strip_comb (concl th) with
        v,[h';st] when v = hrv && h' = h && not (st = s') ->
          let frame = find_asm (fun c ->
            maychange_term c && rand c = s' && rand(rator c) = st &&
            map_w c <> None) in
          (th,st,frame)
      | _ -> fail()) asl in
    let hr0,s,frame = match cands with
        c::_ -> c | [] -> failwith "S2N_MP_HEAP_KEEP_TAC: no frame" in
    let w = match map_w (concl frame) with Some w -> w | None -> failwith "w"
      in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let th0 = ISPECL [regions;align;hr;live;alloc;free;h;s;s';w]
                     S2N_HSL_HEAP_KEEP in
    MATCH_MP_TAC th0 THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC am;
      ACCEPT_TAC hr0;
      REWRITE_TAC[ALL] THEN BETA_TAC THEN REPEAT CONJ_TAC THEN
      S2N_MP_WIN_TAC;
      X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [w;`a:int64`;s;s'] (CONJUNCT2(CONJUNCT2
        S2N_MP_FRAME_KEEP)))
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ACCEPT_TAC frame;
                           DISCH_THEN ACCEPT_TAC]]);;

let S2N_MP_NOT_BLOCKED = prove
 (`!e:num. e < 2 EXP 32 /\ ~(e DIV 2 EXP 26 = 3)
           ==> ~s2n_drv_blocked_type (word e)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `e MOD 2 EXP 32 = e` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* the postcondition of a path that fails with a code that is not of the     *)
(* type blocked: g' = g (the entry state), W the regions written             *)

let S2N_MP_FAIL_FINAL_TAC w =
  S2N_MP_FRAME_FACT_TAC w THEN
  DISJ1_TAC THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC) THEN
  EXISTS_TAC `g:tls_ghost` THEN REWRITE_TAC[s2n_drv_mp_post] THEN
  EXISTS_TAC `h:H` THEN
  REPEAT CONJ_TAC THENL
   [S2N_MP_HEAP_KEEP_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      W(fun (asl,g) ->
        let e = rand(rand g) in
        let th = snd(find (fun (_,th) ->
          is_eq(concl th) && lhand(concl th) = e) asl) in
        SUBST1_TAC th THEN MATCH_MP_TAC S2N_MP_NOT_BLOCKED THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);
      MATCH_MP_TAC S2N_MP_FAILED_STEP THEN EXISTS_TAC `APPEND (hb:byte list)
        (d:byte list)` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];;

(* ------------------------------------------------------------------------- *)
(* The live blocks of the allocator are apart from the regions that the code *)
(* writes (the stack window, the TLS block ...) and from each other: facts *)
(* that the simulation needs to keep the memory facts of the connection and *)
(* of the blocks that it points to across stores and calls. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_LIVE_REGION = prove
 (`!regions align heap_repr live alloc free (h:H) (s:armstate)
    (p:int64) (n:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> EX (contained (p,n)) regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`] o check (fun th ->
     can (find_term (fun t -> is_const t && fst(dest_const t) = "PAIRWISE"))
         (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(p:int64,n:num)`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The four bytes of the header of a message at the start of the bytes l in *)
(* memory, in the form of the statement of s2n_handshake_parse_header. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_LENGTH_BYTELIST = prove
 (`!(a:int64) n (s:armstate). LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read;
              LENGTH_BYTELIST_OF_NUM]);;

let S2N_MP_TLS_UINT3 = prove
 (`!x1 x2 x3. tls_uint 3 (tls_num [x1;x2;x3]) = [x1;x2;x3]`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `[x1:byte;x2;x3]` TLS_UINT_TLS_NUM) THEN
  REWRITE_TAC[LENGTH; ARITH]);;

let S2N_MP_LIST4 = prove
 (`!l:A list. 4 <= LENGTH l
              ==> ?a b c d r. l = CONS a (CONS b (CONS c (CONS d r)))`,
  GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `l1:A list` SUBST1_TAC))
    (ISPEC `l:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `l2:A list` SUBST1_TAC))
    (ISPEC `l1:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `l3:A list` SUBST1_TAC))
    (ISPEC `l2:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `l4:A list` SUBST1_TAC))
    (ISPEC `l3:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `l4:A list`]
  THEN REFL_TAC);;

let S2N_MP_EL123 = prove
 (`(!(x0:A) x1 t. EL 1 (CONS x0 (CONS x1 t)) = x1) /\
   (!(x0:A) x1 x2 t. EL 2 (CONS x0 (CONS x1 (CONS x2 t))) = x2) /\
   (!(x0:A) x1 x2 x3 t. EL 3 (CONS x0 (CONS x1 (CONS x2 (CONS x3 t)))) = x3)`,
  REWRITE_TAC[ARITH_RULE `3 = SUC 2 /\ 2 = SUC 1 /\ 1 = SUC 0`] THEN
  REWRITE_TAC[EL; HD; TL]);;

let S2N_MP_HDR4 = prove
 (`!(l:byte list) (a:int64) (s:armstate).
     4 <= LENGTH l /\ read (memory :> bytelist(a,LENGTH l)) s = l
     ==> read (memory :> bytelist(a,4)) s =
         CONS (HD l) (tls_uint 3 (tls_num [EL 1 l; EL 2 l; EL 3 l])) /\
         tls_num [EL 1 l; EL 2 l; EL 3 l] < 2 EXP 24`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x0:byte` (X_CHOOSE_THEN `x1:byte`
    (X_CHOOSE_THEN `x2:byte` (X_CHOOSE_THEN `x3:byte`
      (X_CHOOSE_THEN `r:byte list` SUBST_ALL_TAC)))) o MATCH_MP S2N_MP_LIST4)
        THEN
  MP_TAC(INST [`[x0:byte;x1;x2;x3]`,`l1:byte list`; `r:byte list`,`l2:byte
    list`;
               `a:int64`,`pc:int64`; `read memory
                 (s:armstate)`,`s:int64->byte`]
           (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  REWRITE_TAC[APPEND; READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LENGTH; ARITH] THEN STRIP_TAC THEN
  REWRITE_TAC[HD; S2N_MP_EL123; S2N_MP_TLS_UINT3] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `[x1:byte;x2;x3]` TLS_NUM_BOUND) THEN
  REWRITE_TAC[LENGTH; ARITH]);;

(* val of a small number as a word, and the elements of a prefix *)

let S2N_MP_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_MP_EL_APPEND4 = prove
 (`!(hb:byte list) (d:byte list).
     4 <= LENGTH hb
     ==> HD(APPEND hb d) = HD hb /\
         EL 1 (APPEND hb d) = EL 1 hb /\
         EL 2 (APPEND hb d) = EL 2 hb /\
         EL 3 (APPEND hb d) = EL 3 hb`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM EL; EL_APPEND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_MP_VAL_SUB32 = prove
 (`!a b:int32. val b <= val a ==> val(word_sub a b) = val a - val b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  ASM_SIMP_TAC[GSYM NOT_LE]);;

let S2N_MP_VAL_ADD4 = prove
 (`!n. n + 4 < 2 EXP 32 ==> val(word_add (word n:int32) (word 4)) = n + 4`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  MATCH_MP_TAC S2N_MP_VAL_WORD32 THEN ASM_REWRITE_TAC[]);;

let S2N_MP_ZX_BYTE_EQ0 = prove
 (`!b:byte. val(word_zx b:int32) = 0 <=> b = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; word_zx; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `val(b:byte) MOD 2 EXP 32 = val b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    REFL_TAC]);;
