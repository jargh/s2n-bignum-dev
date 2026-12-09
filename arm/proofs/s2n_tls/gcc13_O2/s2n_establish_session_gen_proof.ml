(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_establish_session_gen_spec.ml, the            *)
(* generalized statement of s2n_establish_session(conn): the call of         *)
(* s2n_client_hello_recv is the contract S2N_CHV2_ES_CHR_CONTRACT (a         *)
(* hypothesis of the statement, with a frame that has the regions of the     *)
(* allocator), and what the three calls after it read is given by the        *)
(* decoder QC of its postcondition (the bytes cc of the connection and the   *)
(* contents km of AWS-LC's region) and the atoms S2N_CHV2_ES_ATOMS. The      *)
(* function is that of the proof of s2n_establish_session_proof.ml (the      *)
(* prologue, the test of the flag at conn + 2056, the call of the            *)
(* contract, the exit with -1 for a negative result, the update of the       *)
(* flag, and from the label 0x6521c the calls of                             *)
(* s2n_early_data_accept_or_reject, s2n_conn_set_handshake_type and          *)
(* s2n_conn_update_required_handshake_hashes with their tests); the proof    *)
(* is that proof with these changes and additions:                           *)
(*                                                                           *)
(*  - the tail from the label 0x6521c (S2N_ESGEN_TL) has the same            *)
(*    precondition (the facts about the connection in memory form) and a     *)
(*    frame with the fields of the connection that the callees write         *)
(*    instead of the whole connection, so that the facts about the other     *)
(*    bytes survive it. It is proved by cases on the state of early data:    *)
(*    requested (the callee may write the pointer of the asynchronous state; *)
(*    the state 1 is substituted) or not (the callee writes only its stack,  *)
(*    and the pointer and the state are kept, the new clause of the          *)
(*    statement); the frame has the union of the cases of each callee.       *)
(*  - the facts of the contract about the connection (cc and the atoms) are  *)
(*    turned into the facts about the memory of the committed proof          *)
(*    (S2N_ESGEN_ATOMS_MEM, S2N_ESGEN_PIECES0), and the windows of the       *)
(*    stack that the statement gives as one region of NES bytes into the     *)
(*    windows of the function and of its callees (S2N_ESGEN_WINDOWS).        *)
(*  - the call of the contract, whose frame has the regions of the           *)
(*    allocator (MAYCHANGE (MAP .. regions)): the tactics of                 *)
(*    utils/alloc_call.ml, copied without the snapshot of an allocator       *)
(*    (S2N_ESGEN_SUB_TAC, the rebase of the frame of the goal and the        *)
(*    final state), carry the facts about the state that the callees need    *)
(*    (the code, the GOT slots, the saved registers) across the call from    *)
(*    the apartness of the regions in the statement.                         *)
(*  - QK of the postcondition from the frame of the function and its         *)
(*    callees (S2N_CHV2_ES_KEPT), by the frame between the state after the   *)
(*    contract and the final state.                                          *)
(*  - the contents km of AWS-LC's region (ka,kl) that QC names: the read at  *)
(*    the state after the contract (the entry state if the flag is set) is   *)
(*    named km, the simulation of the three calls carries the fact           *)
(*    read (ka,kl) s = km to the final state (the region is apart from what  *)
(*    the callees write), and km is the witness of the postcondition.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ESGEN_EX = S2N_TLS_GCC13_O2_EXEC ["s2n_establish_session"];;
let S2N_ESGEN_STMT =
  S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let S2N_ESGEN_CSTMT =
  S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* The four windows of the stack that the tail uses: the frame of the       *)
(* function and the windows of its three callees below it.                  *)

let S2N_ESGEN_APART4 = new_definition
 `S2N_ESGEN_APART4 (sp:int64) (x:int64#num) <=>
    nonoverlapping x (word_sub sp (word 32),32) /\
    nonoverlapping x (word_sub sp (word 320),288) /\
    nonoverlapping x (word_sub sp (word 192),160) /\
    nonoverlapping x (word_sub sp (word 112),80)`;;

(* ------------------------------------------------------------------------- *)
(* The statement of the tail from the label 0x6521c: the antecedent, the     *)
(* precondition at the label (the frame of the function, the callee-saved    *)
(* registers, the facts about the library, the flag byte flg with bit 0 set, *)
(* and the facts s2n_es_atoms_gcc13_O2 about the connection) and the second  *)
(* case of the postcondition of the statement of the committed function      *)
(* (s2n_establish_session_spec.ml) with the early data async pointer kept    *)
(* unless the state of early data is requested. The frame has the fields of  *)
(* the connection that the three callees write, not the whole connection.    *)
(* ------------------------------------------------------------------------- *)

let (s2n_esgen_cvars, s2n_esgen_cbody) = strip_forall S2N_ESGEN_CSTMT;;
let (s2n_esgen_cpure, s2n_esgen_cens) = dest_imp s2n_esgen_cbody;;
let (s2n_esgen_cpre, s2n_esgen_cpost, s2n_esgen_cframe) =
  (match strip_comb s2n_esgen_cens with
     (_,[_;p;q;c]) -> (p,q,c) | _ -> failwith "s2n_esgen_cens");;
let s2n_esgen_s = `s:armstate`;;
let s2n_esgen_post_conjs = conjuncts(snd(dest_abs s2n_esgen_cpost));;
let s2n_esgen_B = snd(dest_disj (last s2n_esgen_post_conjs));;
let s2n_esgen_D1 =
 `~(eds:int32 = word 1)
  ==> read (memory :> bytes64(word_add conn
        (word s2n_connection__handshake__early_data_async_state__conn))) s =
      (async:int64)`;;
let s2n_esgen_post_L =
  mk_abs(s2n_esgen_s,
         list_mk_conj (butlast s2n_esgen_post_conjs @
                       [s2n_esgen_B; s2n_esgen_D1]));;
let s2n_esgen_atoms_s =
 `s2n_es_atoms_gcc13_O2 pc conn eds async secure psk widx mode cv sv ap scs
    maxed pv cs pdata psz pal fl cfg cb sm htype cov ctype fov ftype fflags
    prf hs12 fle s`;;
let s2n_esgen_pre_L_conjs =
 conjuncts `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x6521c) /\
  read SP s = word_sub stackpointer (word 32) /\
  read X19 s = conn /\ read X20 s = x20_init /\
  read X29 s = word_sub stackpointer (word 32) /\
  read (memory :> bytes64(word_sub stackpointer (word 32))) s = x29_init /\
  read (memory :> bytes64(word_add (word_sub stackpointer (word 32))
                                   (word 8))) s = returnaddress /\
  read (memory :> bytes64(word_add (word_sub stackpointer (word 32))
                                   (word 16))) s = x19_init /\
  read (memory :> bytes64(word_add (word_sub stackpointer (word 32))
                                   (word 24))) s = x20_init /\
  read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
  read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
  read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
  word 0 /\
  read (memory :> bytes(ea,el)) s = ev /\
  read (memory :> bytes8(word_add conn (word 2056))) s = flg`;;
let s2n_esgen_pre_L =
  mk_abs(s2n_esgen_s,
         list_mk_conj (s2n_esgen_pre_L_conjs @ [s2n_esgen_atoms_s]));;

(* The statement is bound inside a closure, so that it is not printed. *)

(* The statement is bound inside a closure, so that it is not printed. *)

let S2N_ESGEN_TL_STMT_FN =
  let t0 =
   `!(conn:int64) (fle:byte) (eds:int32) (async:int64) (secure:int64)
     (psk:int64) (widx:int16) (mode:int32) (cv:byte) (sv:byte) (ap:num)
     (scs:int64) (maxed:int32) (pv:byte) (cs:int64) (pdata:int64)
     (psz:int32) (pal:(byte)list) (fl:int32) (cfg:int64) (cb:int64)
     (sm:int32) (htype:int32) (cov:byte) (ctype:int32) (fov:byte)
     (ftype:int32) (fflags:byte) (prf:int32) (hs12:num) (pc:num)
     (returnaddress:int64) (stackpointer:int64) (tga:int64) (slf:int64)
     (tlsb:int64) (ea:int64) (el:num) (ev:num) (x19_init:int64)
     (x20_init:int64) (x29_init:int64) (flg:byte).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(conn = word 0) /\ ~(secure = word 0) /\
     ~(cfg = word 0) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     (~(cfg = word 0) /\ ~(cb = word 0)
      ==> s2n_early_data_cb_contract_gcc13_O2 cb 256 pc tga tlsb ea el ev
           conn) /\
     ALL (S2N_ESGEN_APART4 stackpointer)
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (ap DIV 2 EXP (8 * i)) MOD 256 = 0) /\
     ALL (S2N_ESGEN_APART4 stackpointer)
         [secure,8; word_add scs (word s2n_cipher_suite__prf_alg),4;
          cfg,s2n_config_size] /\
     ALL (\x. ALL (nonoverlapping x)
                 [word pc,libs2n_size; tlsb,libs2n_tls_size;
                  conn,s2n_connection_size])
         [secure,8; word_add scs (word s2n_cipher_suite__prf_alg),4;
          cfg,s2n_config_size] /\
     ALL (nonoverlapping (secure,8))
         [word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(psk = word 0)
      ==> ALL (S2N_ESGEN_APART4 stackpointer)
           [psk,s2n_psk_size; pdata,s2n_early_data_alpn_length_gcc13_O2 ap] /\
          ALL (\x. ALL (nonoverlapping x)
                      [word pc,libs2n_size; tlsb,libs2n_tls_size;
                       conn,s2n_connection_size])
           [psk,s2n_psk_size; pdata,s2n_early_data_alpn_length_gcc13_O2 ap]) /\
     bit 0 flg
     ==> ensures arm (TLPRE:armstate->bool) (TLPOST:armstate->bool)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 320),288);
                      memory :> bytes(word_add conn
                        (word s2n_connection__early_data_state),4);
                      memory :> bytes(word_add conn
              (word s2n_connection__handshake__early_data_async_state__conn),
                        8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__handshake_type),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__state_machine),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__required_hash_algs),
                        9);
                      memory :> bytes(tlsb,libs2n_tls_size)])` in
  let (vars,body) = strip_forall t0 in
  let body' = vsubst [s2n_esgen_pre_L,`TLPRE:armstate->bool`;
                      s2n_esgen_post_L,`TLPOST:armstate->bool`] body in
  let t = list_mk_forall(vars,body') in
  fun () -> t;;

let () = assert (frees(S2N_ESGEN_TL_STMT_FN()) = []);;

(* ------------------------------------------------------------------------- *)
(* Corollaries of the theorems of the callees with a union frame. The frame  *)
(* of a callee depends on its results (it is conditional), and the union of  *)
(* the regions of its cases is what the caller needs. A corollary has the    *)
(* antecedent of the theorem of the callee, conn != 0 and the extra facts    *)
(* of the argument extra (a list of terms).                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_esgen_mk_coro_stmt extra thm union_text =
  let (vs, body) = strip_forall(concl thm) in
  let (pure, ens) = dest_imp body in
  let (_,[arm;pre;post;frame]) = strip_comb ens in
  let union = parse_term union_text in
  let ens' = list_mk_comb(rator(rator(rator ens)), [pre; post; union]) in
  (vs, frame,
   list_mk_forall(vs, mk_imp(list_mk_conj(`~(conn:int64 = word 0)`::extra @
                                          [pure]), ens')));;

let s2n_esgen_mk_coro extra thm union_text =
  let (vs, frame, stmt) = s2n_esgen_mk_coro_stmt extra thm union_text in
  prove(stmt,
   REPEAT GEN_TAC THEN
   DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
   MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN
   CONJ_TAC THENL
    [ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
     REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN SUBSUMED_MAYCHANGE_TAC;
     MP_TAC(SPECL vs thm) THEN ASM_REWRITE_TAC[]]);;
let s2n_esgen_ed_union =
 "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, \
  MAYCHANGE [memory :> bytes(word_add conn \
               (word s2n_connection__early_data_state),4); \
             memory :> bytes(word_add conn \
               (word s2n_connection__handshake__early_data_async_state__conn),\
               8); \
             memory :> bytes(tlsb,libs2n_tls_size); \
             memory :> bytes(word_sub stackpointer (word 288),288)]";;

let s2n_esgen_sh_union =
 "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, \
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160); \
             memory :> bytes(word_add conn \
               (word s2n_connection__handshake__handshake_type),4); \
             memory :> bytes(word_add conn \
               (word s2n_connection__handshake__state_machine),4); \
             memory :> bytes(tlsb,libs2n_tls_size)]";;

let s2n_esgen_uh_union =
 "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, \
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80); \
             memory :> bytes(word_add conn \
               (word s2n_connection__handshake__required_hash_algs),9); \
             memory :> bytes(tlsb,libs2n_tls_size)]";;

let s2n_esgen_edn_union =
 "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, \
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 288),288)]";;

let S2N_ESGEN_ED_CORO = s2n_esgen_mk_coro []
  S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  s2n_esgen_ed_union;;

(* the early data state is not requested: the callee writes its stack only *)

let S2N_ESGEN_EDN_CORO = s2n_esgen_mk_coro [`~(eds:int32 = word 1)`]
  S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  s2n_esgen_edn_union;;

let S2N_ESGEN_SH_CORO = s2n_esgen_mk_coro []
  S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  s2n_esgen_sh_union;;

let S2N_ESGEN_UH_CORO = s2n_esgen_mk_coro []
  S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  s2n_esgen_uh_union;;
(* ------------------------------------------------------------------------- *)
(* Lemmas. The result and the error of s2n_early_data_accept_or_reject in    *)
(* the form of s2n_es_ed_error_gcc13_O2; the low byte of a 32-bit load; the  *)
(* frame of the function (32 bytes below the stack pointer) is apart from    *)
(* the windows of the callees below it, and its four slots of 8 bytes are    *)
(* apart from what the frame is apart from; zero extensions of 8, 32 and 64  *)
(* bits.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_ED_COND = prove
 (`!(x0:int64) (errno:int32) (eds:int32) (async:int64) (ok:bool) (mode:int32)
    (fl:int32) (cb:int64) (r:int32) (e:int32).
    (if ~(eds = word 1) then x0 = word 0
     else if ~(async = word 0) then
       x0 = word 0xffffffff /\ errno = word S2N_ERR_ASYNC_BLOCKED
     else if ~ok \/ mode = word S2N_CLIENT \/ ~bit 9 fl then x0 = word 0
     else if cb = word 0 then x0 = word 0
     else if bit 31 r then
       x0 = word 0xffffffff /\ errno = word S2N_ERR_CANCELLED
     else if e = word 1 then
       x0 = word 0xffffffff /\ errno = word S2N_ERR_ASYNC_BLOCKED
     else x0 = word 0)
    <=> (if ~(s2n_es_ed_error_gcc13_O2 eds async ok mode fl cb r e = NONE)
         then x0 = word 0xffffffff /\
              errno = word(s2n_es_code_gcc13_O2
                            (s2n_es_ed_error_gcc13_O2 eds async ok mode fl
                              cb r e))
         else x0 = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_es_ed_error_gcc13_O2] THEN
  MAP_EVERY (fun c -> ASM_CASES_TAC c THEN
     ASM_REWRITE_TAC[distinctness "option"; injectivity "option";
                     s2n_es_code_gcc13_O2])
   [`eds:int32 = word 1`; `async:int64 = word 0`;
    `~(ok:bool) \/ (mode:int32) = word S2N_CLIENT \/ ~bit 9 (fl:int32)`;
    `cb:int64 = word 0`; `bit 31 (r:int32)`;
    `e:int32 = word 1`]);;

(* the same with the early data state eds = 1 substituted *)

let S2N_ESGEN_ED_COND1 =
  let x0 = `x0:int64` and errno = `errno:int32` and async = `async:int64`
  and ok = `ok:bool` and mode = `mode:int32` and fl = `fl:int32`
  and cb = `cb:int64` and r = `r:int32` and e = `e:int32` in
  GENL [x0; errno; async; ok; mode; fl; cb; r; e]
   (REWRITE_RULE[]
     (SPECL [x0; errno; `word 1:int32`; async; ok; mode; fl; cb; r; e]
            S2N_ESGEN_ED_COND));;

(* the state of early data is kept when it is not requested *)

let S2N_ESGEN_AOR_NC = prove
 (`!(eds:int32) (async:int64) (ok:bool) (mode:int32) (fl:int32) (cfg:int64)
    (cb:int64) (e:int32).
     ~(eds = word 1)
     ==> s2n_early_data_aor_state_gcc13_O2 eds async ok mode fl cfg cb e =
         eds`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[s2n_early_data_aor_state_gcc13_O2]);;

let S2N_ESGEN_BYTE0_OF_32 = prove
 (`!(a:int64) (s:armstate).
     word_zx (read (memory :> bytes32 a) s):byte =
     read (memory :> bytes8 a) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT] THEN
  CONV_TAC WORD_BLAST);;

let S2N_ESGEN_FRAME_DISJOINT_GEN = prove
 (`!(sp:int64) n. n + 32 <= 2 EXP 64
     ==> nonoverlapping (word_sub sp (word 32),32)
                        (word_sub sp (word (n + 32)),n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_sub sp (word 32):int64`; `n:num`; `32`]
                ALLOC_STACK_DISJOINT) THEN
  ASM_REWRITE_TAC[ADD_SYM] THEN
  SUBGOAL_THEN `word_sub (word_sub (sp:int64) (word 32)) (word n) =
                word_sub sp (word (n + 32))` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[]);;

let S2N_ESGEN_FRAME_DISJOINT = prove
 (`!sp:int64.
     nonoverlapping (word_sub sp (word 32),32) (word_sub sp (word 320),288) /\
     nonoverlapping (word_sub sp (word 32),32) (word_sub sp (word 192),160) /\
     nonoverlapping (word_sub sp (word 32),32) (word_sub sp (word 112),80)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`sp:int64`; `288`] S2N_ESGEN_FRAME_DISJOINT_GEN) THEN
  MP_TAC(SPECL [`sp:int64`; `160`] S2N_ESGEN_FRAME_DISJOINT_GEN) THEN
  MP_TAC(SPECL [`sp:int64`; `80`] S2N_ESGEN_FRAME_DISJOINT_GEN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th -> ASSUME_TAC th)) THEN ASM_REWRITE_TAC[]);;

let S2N_ESGEN_SLOTS = prove
 (`!sp:int64 y. nonoverlapping y (word_sub sp (word 32),32)
     ==> nonoverlapping (word_sub sp (word 32),8) y /\
         nonoverlapping (word_add (word_sub sp (word 32)) (word 8),8) y /\
         nonoverlapping (word_add (word_sub sp (word 32)) (word 16),8) y /\
         nonoverlapping (word_add (word_sub sp (word 32)) (word 24),8) y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word 32):int64,32)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) (word k)) a = word k`;
              WORD_RULE `word_sub (a:int64) a = word 0`; VAL_WORD;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the facts for the four slots of the frame, for every assumption about the *)
(* frame of the function *)

let S2N_ESGEN_SLOT_FACTS =
  W(fun (asl,w) ->
    let frame = `word_sub (stackpointer:int64) (word 32),32` in
    let sym th = PURE_ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th in
    let ths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) ->
          if b = frame then th
          else if a = frame then sym th
          else failwith "no"
      | _ -> failwith "no") asl in
    MAP_EVERY (fun th ->
      STRIP_ASSUME_TAC(MP (SPECL [`stackpointer:int64`;
                                  rand(rator(concl th))] S2N_ESGEN_SLOTS) th))
     ths);;

let S2N_ESGEN_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_ESGEN_BITS = [S2N_ESGEN_ZX_ZX; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
                   DIMINDEX_64; ARITH];;


(* ------------------------------------------------------------------------- *)
(* Tactics. The contracts of the library functions from the assumption about *)
(* tls_get_addr; the facts of the form p ==> q among the assumptions whose   *)
(* antecedent the assumptions give (the guards of the facts about the        *)
(* chosen PSK) are applied; the cases of the chosen PSK (substitute psk = 0, *)
(* or rewrite the guards with psk != 0 and split the conjunctions about the  *)
(* regions); the setup of the statement of the tail, the start of its        *)
(* simulation (the facts s2n_es_atoms_gcc13_O2 expanded, the facts about the *)
(* frame and the four slots); the instances of terms for the two cases of    *)
(* psk, the early data predicates, and a case split on a condition.          *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_CONTRACTS =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun u -> u = `tls_get_addr_contract`)) (concl th) &&
       not(is_forall(concl th)) && not(is_imp(concl th))
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

let S2N_ESGEN_UNGUARD_ONCE =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let ok c =
      is_imp c &&
      (let p,q = dest_imp c in forall (fun x -> mem x facts) (conjuncts p)) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if not(ok c) then failwith "S2N_ESGEN_UNGUARD_ONCE" else
      let p,q = dest_imp c in
      let ps = conjuncts p in
      STRIP_ASSUME_TAC(MP th (end_itlist CONJ
        (map (fun x -> snd(find (fun (_,t) -> concl t = x) asl)) ps)))));;

let S2N_ESGEN_UNGUARD = REPEAT S2N_ESGEN_UNGUARD_ONCE;;

let s2n_esgen_psk0 = `psk:int64 = word 0`;;

let S2N_ESGEN_PSK_CASE zero =
  if zero then
    FIRST_X_ASSUM(fun th ->
      if concl th = s2n_esgen_psk0 then SUBST_ALL_TAC th else NO_TAC)
  else
    FIRST_X_ASSUM(fun th ->
      if concl th = mk_neg s2n_esgen_psk0 then
        RULE_ASSUM_TAC(REWRITE_RULE[EQF_INTRO th]) THEN
        REWRITE_TAC[EQF_INTRO th] THEN ASSUME_TAC th THEN
        REPEAT(FIRST_X_ASSUM(fun t ->
          if is_conj(concl t) &&
             not(can (find_term (fun u ->
               u = `read:(armstate,int64)component->armstate->int64`))
               (concl t))
          then STRIP_ASSUME_TAC t else NO_TAC))
      else NO_TAC);;


let S2N_ESGEN_SETUP =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              S2N_ESGEN_APART4] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_ESGEN_TL_INIT =
  S2N_ESGEN_CONTRACTS THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun u -> u = `s2n_es_atoms_gcc13_O2`)) (concl th) &&
       not(is_imp(concl th))
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_es_atoms_gcc13_O2] th)
    else NO_TAC) THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ESGEN_UNGUARD THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_ESGEN_FRAME_DISJOINT) THEN
  STRIP_TAC THEN S2N_ESGEN_SLOT_FACTS;;

let s2n_esgen_inst (pskt,edst) t =
  vsubst [pskt,`psk:int64`; edst,`eds:int32`] t;;

let s2n_esgen_ok_tm0 =
 `s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
    (s2n_connection_protocol_version_gcc13_O2 (word S2N_TLS13) mode cv sv)
    cs scs ap psz pdata pal`;;

let s2n_esgen_edserr_tm0 =
  subst [s2n_esgen_ok_tm0,`OK:bool`]
  `s2n_es_ed_error_gcc13_O2 eds async OK mode fl cb (r:int32) (e:int32)`;;

let s2n_esgen_ed_eq pskt =
  s2n_esgen_inst pskt (mk_eq(s2n_esgen_edserr_tm0, `NONE:num option`));;

let s2n_esgen_case c =
  ASM_CASES_TAC c THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = c || concl th = mk_neg c then
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The resolution of the PC fact by the assumptions and lemmas, without      *)
(* rewriting the rest of the goal; the simulation of a call of a callee      *)
(* (SUBROUTINE_SIM_TAC with a goal tactic that can deal with the guards of   *)
(* the preconditions) and the proof of what it leaves.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct then
        let others = map snd (filter (fun (_,t) -> concl t <> concl th) asl) in
        ASSUME_TAC(REWRITE_RULE (ths @ others) th)
      else NO_TAC));;

let rec S2N_ESGEN_GOAL_TAC : tactic = fun g ->
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         NONOVERLAPPING_TAC;
         DISJ1_TAC THEN NONOVERLAPPING_TAC;
         DISJ2_TAC THEN NONOVERLAPPING_TAC;
         CONJ_TAC THENL [S2N_ESGEN_GOAL_TAC; S2N_ESGEN_GOAL_TAC];
         STRIP_TAC THEN S2N_ESGEN_UNGUARD THEN S2N_ESGEN_GOAL_TAC] g;;

let S2N_ESGEN_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_ESGEN_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      S2N_ESGEN_GOAL_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_ESGEN_SIM_TAC: could not discharge the precondition"));;

let S2N_ESGEN_LEFTOVER =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),_) -> ALL_TAC
    | _ -> TRY(CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
           TRY(REWRITE_TAC[ARITH]) THEN REPEAT CONJ_TAC THEN
           REPEAT STRIP_TAC THEN S2N_ESGEN_UNGUARD THEN
           ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The tail from the label 0x6521c. The arguments of the theorems of the     *)
(* callees (for the two cases of psk), the removal of the NULL tests from    *)
(* the facts the callees leave, the splitting of the conjunctions of the     *)
(* postconditions about the states, the three calls with the steps between   *)
(* them, the final goals, and the proof by cases of psk.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_esgen_ilist_ed pskt = map (s2n_esgen_inst pskt)
 [`conn:int64`; `eds:int32`; `async:int64`; `secure:int64`; `psk:int64`;
  `widx:int16`; `word S2N_TLS13:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
  `ap:num`; `scs:int64`; `maxed:int32`; `pv:byte`; `cs:int64`; `pdata:int64`;
  `psz:int32`; `pal:(byte)list`; `fl:int32`; `cfg:int64`; `cb:int64`;
  `pc:num`; `read X30 s:int64`; `read SP s:int64`; `tga:int64`; `slf:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_esgen_eds1_tm0 =
  subst [s2n_esgen_ok_tm0,`OK:bool`]
  `s2n_early_data_aor_state_gcc13_O2 eds async OK mode fl cfg cb (e:int32)`;;

let s2n_esgen_ilist_sh pskt = map (s2n_esgen_inst pskt)
 [`conn:int64`; `secure:int64`; `sm:int32`; `htype:int32`; `psk:int64`;
  s2n_esgen_eds1_tm0; `mode:int32`; `cfg:int64`; `cov:byte`; `ctype:int32`;
  `fov:byte`; `ftype:int32`; `word_zx (fl:int32):byte`; `fflags:byte`;
  `pc:num`; `read X30 s:int64`; `read SP s:int64`; `tga:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_esgen_ilist_uh pskt = map (s2n_esgen_inst pskt)
 [`conn:int64`; `secure:int64`; `word 34:byte`; `scs:int64`; `prf:int32`;
  `word 2:int32`; `word 0:int32`; `word 0:int32`; `hs12:num`; `cfg:int64`;
  `cov:byte`; `ctype:int32`; `mode:int32`; `fov:byte`; `ftype:int32`;
  `pc:num`; `read X30 s:int64`; `read SP s:int64`; `tga:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

(* the facts that a callee leaves, without the NULL tests that the facts of *)
(* the statement make true *)

let S2N_ESGEN_NOT_NULLS =
  let nn = [`~(conn:int64 = word 0)`; `~(secure:int64 = word 0)`;
            `~(cfg:int64 = word 0)`] in
  W(fun (asl,w) ->
    let rws = map (fun t -> EQF_INTRO(ASSUME t)) nn in
    MAP_EVERY (fun (_,th) ->
      if mem (concl th) nn then ALL_TAC
      else FIRST_X_ASSUM(fun t ->
        if concl t = concl th then ASSUME_TAC(REWRITE_RULE rws t)
        else NO_TAC)) asl);;

(* split the conjunctions among the assumptions about states (the memory   *)
(* facts of a callee's postcondition must not be lost with the facts of X0) *)

let S2N_ESGEN_SPLIT =
  W(fun (asl,w) ->
    let is_read t =
      match t with
        Comb(Comb(Const("read",_),_),Var(_,_)) -> true
      | _ -> false in
    let cs = filter (fun (_,th) -> is_conj(concl th) &&
                     can (find_term is_read) (concl th)) asl in
    MAP_EVERY (fun (_,th) ->
      FIRST_X_ASSUM(fun t ->
        if concl t = concl th then STRIP_ASSUME_TAC t else NO_TAC)) cs);;


(* the call of s2n_early_data_accept_or_reject: with the early data state    *)
(* requested (nc false: any outcome) or not (nc true: no error, the result   *)
(* 0 and the connection untouched)                                           *)

let S2N_ESGEN_TL_ED nc pskt =
  ARM_STEPS_TAC S2N_ESGEN_EX (1--2) THEN
  SUBGOAL_THEN `aligned 16 (word_sub stackpointer (word 32):int64)`
    ASSUME_TAC THENL
   [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_ESGEN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ESGEN_EX,
    (if nc then S2N_ESGEN_EDN_CORO else S2N_ESGEN_ED_CORO))
    (s2n_esgen_ilist_ed pskt) 3 THEN
  S2N_ESGEN_LEFTOVER THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_ESGEN_ED_COND; S2N_ESGEN_ED_COND1]) THEN
  (if nc then
     SUBGOAL_THEN (s2n_esgen_ed_eq pskt) ASSUME_TAC THENL
      [REWRITE_TAC[s2n_es_ed_error_gcc13_O2] THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     FIRST_X_ASSUM(fun th ->
       if concl th = s2n_esgen_ed_eq pskt
       then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
       else NO_TAC)
   else s2n_esgen_case (s2n_esgen_ed_eq pskt)) THEN S2N_ESGEN_SPLIT;;
let S2N_ESGEN_TL_SH pskt =
  ARM_STEPS_TAC S2N_ESGEN_EX (4--7) THEN
  SUBGOAL_THEN `read (memory :> bytes8 conn) s7 = word_zx (fl:int32):byte`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM S2N_ESGEN_BYTE0_OF_32] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_ESGEN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ESGEN_EX,
                  S2N_ESGEN_SH_CORO) (s2n_esgen_ilist_sh pskt) 8 THEN
  S2N_ESGEN_LEFTOVER THEN S2N_ESGEN_NOT_NULLS;;

let S2N_ESGEN_TL_UH pskt =
  ARM_STEPS_TAC S2N_ESGEN_EX (12--13) THEN
  S2N_ESGEN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ESGEN_EX,
                  S2N_ESGEN_UH_CORO) (s2n_esgen_ilist_uh pskt) 14 THEN
  S2N_ESGEN_LEFTOVER THEN S2N_ESGEN_NOT_NULLS;;

(* the facts that val (word 34) is rewritten in, for the hash algorithms *)

let S2N_ESGEN_UH_POST =
  W(fun (asl,w) ->
    let is_read t =
      match t with
        Comb(Comb(Const("read",_),_),Var(_,_)) -> true
      | _ -> false in
    let cs = filter (fun (_,th) ->
      can (find_term (fun t -> t = `val (word 34:byte)`)) (concl th) &&
      can (find_term is_read) (concl th)) asl in
    MAP_EVERY (fun (_,th) ->
      FIRST_X_ASSUM(fun t ->
        if concl t = concl th then
          ASSUME_TAC(REWRITE_RULE[ARITH]
            (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) t))
        else NO_TAC)) cs);;

let s2n_esgen_8prf = `8 < val (prf:int32)`;;

(* the end of a path: the final state, the registers and the frame, and the *)
(* witnesses r and e of the postcondition *)


(* the end of a path: the final state, the registers and the frame, the     *)
(* witnesses r and e of the postcondition, and the pointer of the early data *)
(* async state, which is kept when the state is not requested                *)

let S2N_ESGEN_FIN2 =
  S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE;
         EXISTS_TAC `r:int32` THEN EXISTS_TAC `e:int32` THEN
         REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
         ASM_REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_8; ARITH] THEN
         TRY(ASM_SIMP_TAC[S2N_ESGEN_AOR_NC]) THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ALL_TAC];;

let S2N_ESGEN_TL_OK pskt =
  S2N_ESGEN_TL_SH pskt THEN
  s2n_esgen_case `sm:int32 = word 1` THEN S2N_ESGEN_SPLIT THENL
   [ARM_STEPS_TAC S2N_ESGEN_EX (9--15) THEN S2N_ESGEN_FIN2;
    ARM_STEPS_TAC S2N_ESGEN_EX (9--11) THEN
    ASM_CASES_TAC `bit 5 (fle:byte)` THEN S2N_ESGEN_PC_TAC S2N_ESGEN_BITS THEN
    S2N_ESGEN_SPLIT THENL
     [ARM_STEPS_TAC S2N_ESGEN_EX (12--15) THEN S2N_ESGEN_FIN2;
      S2N_ESGEN_TL_UH pskt THEN S2N_ESGEN_UH_POST THEN S2N_ESGEN_SPLIT THEN
      s2n_esgen_case s2n_esgen_8prf THEN S2N_ESGEN_SPLIT THENL
       [ARM_STEPS_TAC S2N_ESGEN_EX (15--19) THEN S2N_ESGEN_FIN2;
        ARM_STEPS_TAC S2N_ESGEN_EX (15--19) THEN S2N_ESGEN_FIN2]]];;

let S2N_ESGEN_TL_BODY nc pskt =
  S2N_ESGEN_TL_INIT THEN
  (if nc then S2N_ESGEN_TL_ED true pskt THEN S2N_ESGEN_TL_OK pskt
   else S2N_ESGEN_TL_ED false pskt THENL
         [S2N_ESGEN_TL_OK pskt;
          ARM_STEPS_TAC S2N_ESGEN_EX (4--11) THEN S2N_ESGEN_FIN2]);;


let s2n_esgen_eds1 = `eds:int32 = word 1`;;

let S2N_ESGEN_TL = prove(S2N_ESGEN_TL_STMT_FN(),
  S2N_ESGEN_SETUP THEN ASM_CASES_TAC s2n_esgen_eds1 THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = s2n_esgen_eds1 then SUBST_ALL_TAC th else NO_TAC) THEN
    ASM_CASES_TAC s2n_esgen_psk0 THENL
     [S2N_ESGEN_PSK_CASE true THEN
      S2N_ESGEN_TL_BODY false (`word 0:int64`,`word 1:int32`);
      S2N_ESGEN_PSK_CASE false THEN
      S2N_ESGEN_TL_BODY false (`psk:int64`,`word 1:int32`)];
    ASM_CASES_TAC s2n_esgen_psk0 THENL
     [S2N_ESGEN_PSK_CASE true THEN
      S2N_ESGEN_TL_BODY true (`word 0:int64`,`eds:int32`);
      S2N_ESGEN_PSK_CASE false THEN
      S2N_ESGEN_TL_BODY true (`psk:int64`,`eds:int32`)]]);;

(* ------------------------------------------------------------------------- *)
(* The tactics of utils/alloc_call.ml for the calls whose frame has the      *)
(* owned regions of the allocator (MAYCHANGE (MAP (\r. memory :> bytes r)    *)
(* regions)), copied (with the prefix S2N_ESGEN_ and without the snapshot of *)
(* an allocator, which this function does not have) from the adaptations of  *)
(* s2n_extension_recv_gen_helpers.ml: the containment of windows of the      *)
(* stack, the subsumption of the frames, the rebase of the frame of the goal *)
(* at the state after a call, the final state, and the call of a contract.   *)
(* ------------------------------------------------------------------------- *)

(* the slots of the frame of the function as windows below the stack pointer *)

let S2N_ESGEN_SLOT_NORM = prove
 (`!(x:int64) a b. word_add (word_sub x (word(a + b))) (word b) =
                   word_sub x (word a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_ESGEN_SLOT_CONV tm =
  match tm with
    Comb(Comb(Const("word_add",_),
              Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),a))),
         Comb(Const("word",_),b))
      when is_numeral a && is_numeral b && dest_numeral a >=/ dest_numeral b &&
           type_of x = `:int64` ->
        let an = dest_numeral a and bn = dest_numeral b in
        let th = ISPECL [x; mk_numeral(an -/ bn); mk_numeral bn]
                        S2N_ESGEN_SLOT_NORM in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
  | _ -> failwith "S2N_ESGEN_SLOT_CONV";;

let S2N_ESGEN_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_ESGEN_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_ESGEN_CONTAINED_SUB THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c)))) THEN
             ARITH_TAC
         | _ ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC)
    | _ -> failwith "S2N_ESGEN_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)


let S2N_ESGEN_CONTAINED_ADD = prove
 (`!(a:int64) x y n m.
     y <= x /\ (x - y) + n <= m
     ==> contained (word_add a (word x),n) (word_add a (word y),m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add a (word x)) (word_add a (word y)):int64 =
                word(x - y)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`x - y:num`; `x - y:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE)) THEN
  REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC);;

let S2N_ESGEN_CONTAINED_ADD_TAC =
  MATCH_MP_TAC S2N_ESGEN_CONTAINED_ADD THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      let c' = if is_neg c then dest_neg c else c in
      (is_binary "<=" c' || is_binary "<" c') &&
      type_of(lhand c') = `:num` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_ESGEN_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ESGEN_CONTAINED_TAC ORELSE
     S2N_ESGEN_CONTAINED_ADD_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_ESGEN_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_ESGEN_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV S2N_ESGEN_SLOT_CONV)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ESGEN_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_ESGEN_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

let S2N_ESGEN_ALLOC_FINAL_STATE_TAC sv =
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_ESGEN_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_ESGEN_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_ESGEN_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_ESGEN_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_ESGEN_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_ESGEN_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_ESGEN_FINAL_TAC sv =
  S2N_ESGEN_IDEMPOT_TAC THEN S2N_ESGEN_ALLOC_FINAL_STATE_TAC sv;;


let S2N_ESGEN_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

let S2N_ESGEN_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_ESGEN_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_ESGEN_IDEMPOT_TAC THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ESGEN_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ESGEN_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_ESGEN_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory: reads of parts of a region whose bytes    *)
(* are known (copies of the lemmas of s2n_extension_list_process_proof.ml).  *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_ESGEN_READ_WORDS = prove
 (`(!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s. read (memory :> bytes32 a) s =
                  word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s. read (memory :> bytes16 a) s =
                  word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s. read (memory :> bytes8 a) s =
                  word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* The facts about the connection that the callees read, from the bytes of   *)
(* the connection as a number cc: the memory form of the facts of            *)
(* S2N_CHV2_ES_ATOMS; and the pieces of the connection that the function     *)
(* leaves as they were, from the same number.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_ATOMS_MEM = prove
 (`!(pc:num) (conn:int64) (cc:num) (eds:int32) (async:int64) (secure:int64)
    (psk:int64) (widx:int16) (mode:int32) (cv:byte) (sv:byte) (ap:num)
    (scs:int64) (maxed:int32) (pv:byte) (cs:int64) (pdata:int64) (psz:int32)
    (pal:(byte)list) (fl:int32) (cfg:int64) (cb:int64) (sm:int32)
    (htype:int32) (cov:byte) (ctype:int32) (fov:byte) (ftype:int32)
    (fflags:byte) (prf:int32) (hs12:num) (fle:byte) (s:armstate).
     read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
     S2N_CHV2_ES_ATOMS pc cc eds async secure psk widx mode cv sv ap scs
      maxed pv cs pdata psz pal fl cfg cb sm htype cov ctype fov ftype fflags
      prf hs12 fle s
     ==> s2n_es_atoms_gcc13_O2 pc conn eds async secure psk widx mode cv sv
          ap scs maxed pv cs pdata psz pal fl cfg cb sm htype cov ctype fov
          ftype fflags prf hs12 fle s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CHV2_ES_ATOMS; s2n_es_atoms_gcc13_O2] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k m. k + m <= s2n_connection_size
          ==> read (memory :> bytes(word_add conn (word k),m)) s =
              s2n_elp_bytes_gcc13_O2 cc k m`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ESGEN_READ_BYTES THEN
    EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m <= s2n_connection_size
        ==> read (memory :> bytes(conn,m)) s = s2n_elp_bytes_gcc13_O2 cc 0 m`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `m:num`]) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[S2N_ESGEN_READ_WORDS] THEN
         ASM_SIMP_TAC[ARITH] THEN NO_TAC;
         ASM_SIMP_TAC[ARITH] THEN NO_TAC]);;

let S2N_ESGEN_PIECES0 = prove
 (`!(conn:int64) (cc:num) (s:armstate).
     read (memory :> bytes(conn,s2n_connection_size)) s = cc
     ==> S2N_CHV2_ES_PIECES conn cc s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k m. k + m <= s2n_connection_size
          ==> read (memory :> bytes(word_add conn (word k),m)) s =
              s2n_elp_bytes_gcc13_O2 cc k m`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ESGEN_READ_BYTES THEN
    EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_CHV2_ES_PIECES; S2N_CHV2_ES_KEEP; ALL] THEN
  REPEAT CONJ_TAC THEN ASM_SIMP_TAC[ARITH]);;

let S2N_ESGEN_B31_0 = prove
 (`~bit 31 (word 0:int32)`,
  REWRITE_TAC[BIT_WORD_0]);;

(* ------------------------------------------------------------------------- *)
(* Windows of the stack: a region apart from the window of NES bytes below   *)
(* the stack pointer is apart from the windows inside it: the four windows   *)
(* of the function and its callees, the window of the call of the contract.  *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_NONOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_ESGEN_FLIP_TAC =
  MATCH_MP_TAC(GEN_ALL(fst(EQ_IMP_RULE(SPEC_ALL S2N_ESGEN_NONOV_SYM))));;

let S2N_ESGEN_SUBWIN = prove
 (`!(sp:int64) NES k m (x:int64#num).
     k <= NES /\ (NES - k) + m <= NES /\ NES <= val sp /\
     nonoverlapping x (word_sub sp (word NES),NES)
     ==> nonoverlapping x (word_sub sp (word k),m)`,
  REPEAT STRIP_TAC THEN S2N_ESGEN_FLIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word NES):int64,NES)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ESGEN_CONTAINED_SUB THEN
    MP_TAC(ISPEC `sp:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_ESGEN_WIN1 = prove
 (`!(sp:int64) NES (x:int64#num).
     320 <= NES /\ NES <= val sp /\ S2N_CHV2_ES_APART sp NES x
     ==> S2N_ESGEN_APART4 sp x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_ES_APART; S2N_ESGEN_APART4] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(SPECL [`sp:int64`; `NES:num`] S2N_ESGEN_SUBWIN) THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC]);;

let S2N_ESGEN_WINC1 = prove
 (`!(sp:int64) NES N (x:int64#num).
     N + 32 <= NES /\ NES <= val sp /\ S2N_CHV2_ES_APART sp NES x
     ==> nonoverlapping x (word_sub sp (word (32 + N)),N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_ES_APART] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`sp:int64`; `NES:num`] S2N_ESGEN_SUBWIN) THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC]);;

(* the same from a fact nonoverlapping x (the window) among the assumptions *)

let S2N_ESGEN_WIN2 = prove
 (`!(sp:int64) NES (x:int64#num).
     320 <= NES /\ NES <= val sp /\
     nonoverlapping x (word_sub sp (word NES),NES)
     ==> S2N_ESGEN_APART4 sp x`,
  REWRITE_TAC[GSYM S2N_CHV2_ES_APART; S2N_ESGEN_WIN1]);;

let S2N_ESGEN_WINC2 = prove
 (`!(sp:int64) NES N (x:int64#num).
     N + 32 <= NES /\ NES <= val sp /\
     nonoverlapping x (word_sub sp (word NES),NES)
     ==> nonoverlapping x (word_sub sp (word (32 + N)),N)`,
  REWRITE_TAC[GSYM S2N_CHV2_ES_APART; S2N_ESGEN_WINC1]);;

(* the same for the regions of a list (the owned regions of the allocator)  *)

let S2N_ESGEN_ALL_SUBWIN = prove
 (`!(sp:int64) NES k m (l:(int64#num)list).
     k <= NES /\ (NES - k) + m <= NES /\ NES <= val sp /\
     ALL (nonoverlapping (word_sub sp (word NES),NES)) l
     ==> ALL (nonoverlapping (word_sub sp (word k),m)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM; FORALL_PAIR_THM]) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `b:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `b:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun x -> ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] x)) THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word NES):int64,NES)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ESGEN_CONTAINED_SUB THEN
    MP_TAC(ISPEC `sp:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_ESGEN_ALL_SLOTS = prove
 (`!(sp:int64) (l:(int64#num)list).
     ALL (nonoverlapping (word_sub sp (word 32),32)) l
     ==> ALL (nonoverlapping (word_sub sp (word 32),8)) l /\
         ALL (nonoverlapping
               (word_add (word_sub sp (word 32)) (word 8),8)) l /\
         ALL (nonoverlapping
               (word_add (word_sub sp (word 32)) (word 16),8)) l /\
         ALL (nonoverlapping
               (word_add (word_sub sp (word 32)) (word 24),8)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `b:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `b:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun x ->
    STRIP_ASSUME_TAC(MP (SPECL [`sp:int64`; `(a:int64,b:num)`]
                               S2N_ESGEN_SLOTS)
      (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] x))) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The segments of the function around the call of s2n_client_hello_recv.   *)
(* SEG1: the prologue (the frame of 32 bytes, the saves of x29, x30, x19 and *)
(* x20), the load of the flag, and the test: the exit to the label 0x6521c   *)
(* if it is set, the call (the bl, to the entry of the callee) otherwise.    *)
(* SEG2: the exit with the result -1 when the result of the callee is        *)
(* negative (the test, w20 = -1, the epilogue); SEG2J is SEG2 with a         *)
(* predicate J on the states that the frame keeps, in its precondition and   *)
(* its postcondition (the postcondition Q of the contract).                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_SEG1_STMT =
 `!pc returnaddress stackpointer conn fl56:byte x19_init x20_init x29_init.
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word 32),32)
                    (word pc,libs2n_size) /\
     nonoverlapping (word_add conn (word 2056),1)
                    (word_sub stackpointer (word 32),32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_establish_session) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes8(word_add conn (word 2056))) s = fl56)
          (\s. (if bit 0 fl56 then read PC s = word(pc + 0x6521c)
                 else read PC s = word(pc + s2n_client_hello_recv) /\
                      read X30 s = word(pc + 0x6520c)) /\
               read SP s = word_sub stackpointer (word 32) /\
               read X19 s = conn /\ read X20 s = x20_init /\
               read X29 s = word_sub stackpointer (word 32) /\
               read X0 s = conn /\
               read (memory :> bytes64(word_sub stackpointer (word 32))) s =
               x29_init /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 8))) s =
               returnaddress /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 16))) s =
               x19_init /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 24))) s =
               x20_init)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [SP; X19; X20; X29; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_ESGEN_SEG1 = prove(S2N_ESGEN_SEG1_STMT,
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_ESGEN_EX (1--6) THEN
  ASM_CASES_TAC `bit 0 (fl56:byte)` THEN S2N_ESGEN_PC_TAC S2N_ESGEN_BITS THENL
   [S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);
    ARM_STEPS_TAC S2N_ESGEN_EX [7] THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE)]);;

let S2N_ESGEN_SEG2_STMT =
 `!pc returnaddress stackpointer conn (x0:int64) x19_init x20_init x29_init.
     aligned 16 stackpointer /\ bit 31 (word_zx x0:int32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x6520c) /\
               read SP s = word_sub stackpointer (word 32) /\
               read X19 s = conn /\ read X20 s = x20_init /\
               read X29 s = word_sub stackpointer (word 32) /\
               read X0 s = x0 /\
               read (memory :> bytes64(word_sub stackpointer (word 32))) s =
               x29_init /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 8))) s =
               returnaddress /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 16))) s =
               x19_init /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 24))) s =
               x20_init)
          (\s. read PC s = returnaddress /\
               read SP s = stackpointer /\ read X30 s = returnaddress /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\ read X0 s = word 0xffffffff)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [SP; X19; X20; X29; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_ESGEN_SEG2 = prove(S2N_ESGEN_SEG2_STMT,
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_ESGEN_EX (1--7) THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE));;

(* SEG2 with the predicate J that the frame keeps *)

let s2n_esgen_addj_stmt stmt =
  let vars,body = strip_forall stmt in
  let ante,ens = dest_imp body in
  let p,q,c = (match snd(strip_comb ens) with
                 [_;p;q;c] -> p,q,c | _ -> failwith "s2n_esgen_addj_stmt") in
  let j = `J:armstate->bool` in
  let addj t = let v,b = dest_abs t in mk_abs(v,mk_conj(b,mk_comb(j,v))) in
  let ens' = list_mk_comb(rator(rator(rator ens)),[addj p; addj q; c]) in
  let ante' =
    mk_conj(ante,`s2n_es_kept_gcc13_O2 stackpointer (J:armstate->bool)`) in
  list_mk_forall(vars @ [j],mk_imp(ante',ens'));;

let S2N_ESGEN_SEG2J = prove(s2n_esgen_addj_stmt S2N_ESGEN_SEG2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
   [UNDISCH_TAC `s2n_es_kept_gcc13_O2 stackpointer (J:armstate->bool)` THEN
    REWRITE_TAC[s2n_es_kept_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI];
    MATCH_MP_TAC S2N_ESGEN_SEG2 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Calls. The simulation of a call of a theorem with extra rewrites (the     *)
(* definitions of the predicates that the preconditions use); the hypothesis *)
(* that the predicate J is kept by the frame since the state sb gives J at   *)
(* sv from J at sb and the frame between them; the contract of               *)
(* s2n_client_hello_recv with its stack window written in terms of the stack *)
(* pointer of the function.                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_esgen_ilist_tl = fst(strip_forall(concl S2N_ESGEN_TL));;

let S2N_ESGEN_SIM_TAC2 (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n extra ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_ESGEN_SIM_TAC2: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC([C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] @ extra) THEN
    REWRITE_TAC([ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] @ extra) THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      S2N_ESGEN_GOAL_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC extra THEN
    ARM_BIGSTEP_TAC execth sname';;


let S2N_ESGEN_KEPT_PTH = prove
 (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_ESGEN_KEEP_TAC defth kth sb sv =
  let kth2 = SPECL [sb; sv] (REWRITE_RULE[defth] kth) in
  MP_TAC kth2 THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP S2N_ESGEN_KEPT_PTH o
                  check (is_frame_between sb sv)) THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ETA_AX] THEN
      CONV_TAC S2N_STACK_ADDR_CONV THEN SUBSUMED_MAYCHANGE_TAC];
    DISCH_TAC];;

let S2N_ESGEN_SUBSUB = prove
 (`!x:int64 a b.
     word_sub (word_sub x (word a)) (word b) = word_sub x (word(a + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* the contract of s2n_client_hello_recv for the function, with the stack    *)
(* pointer of the call and the window below it                               *)

let S2N_ESGEN_CHR_COR cth =
  let th1 = REWRITE_RULE[S2N_CHV2_ES_CHR_CONTRACT] cth in
  let th2 = SPECL [`returnaddress:int64`;
                   `word_sub stackpointer (word 32):int64`] th1 in
  let th3 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[S2N_ESGEN_SUBSUB] th2) in
  GENL [`returnaddress:int64`; `stackpointer:int64`] th3;;

let S2N_ESGEN_CHR_SIM_TAC =
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("S2N_CHV2_ES_CHR_CONTRACT",_),_) -> true
      | _ -> false) asl) in
    S2N_ESGEN_SUB_TAC (S2N_ESGEN_EX, S2N_ESGEN_CHR_COR cth)
      [`read X30 s`; `stackpointer:int64`] 2);;

(* ------------------------------------------------------------------------- *)
(* The theorem. The facts of the antecedent about the connection after       *)
(* s2n_client_hello_recv (or at the entry, if the flag is set), for the      *)
(* result rt in the state st: the decoders QC and QK, and the witnesses of   *)
(* the facts that the three later calls read (the existential of the         *)
(* antecedent, except the index of the NUL byte of the application protocol, *)
(* which the tail lemma wants as an existential). The bytes of the           *)
(* connection are named cc; the facts are then in the form of the committed  *)
(* proof (s2n_es_atoms_gcc13_O2 expanded), the pieces of the connection that *)
(* the function leaves, and the byte of the flag.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_FLAG_BYTE_LEMMA = prove
 (`!(conn:int64) (cc:num) (s:armstate).
     read (memory :> bytes(conn,s2n_connection_size)) s = cc
     ==> read (memory :> bytes8(word_add conn (word 2056))) s =
         (word(s2n_elp_bytes_gcc13_O2 cc 2056 1):byte)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_ESGEN_READ_WORDS] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_ESGEN_READ_BYTES THEN
  EXISTS_TAC `s2n_connection_size:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_ESGEN_OR1 = prove
 (`!x:byte. bit 0 x ==> word_or x (word 1) = x`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; BIT_WORD_1; DIMINDEX_8] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[]);;

let rec S2N_ESGEN_STRIP_THEN : thm_tactic = fun th ->
  match concl th with
    Comb(Comb(Const("/\\",_),_),_) -> CONJUNCTS_THEN S2N_ESGEN_STRIP_THEN th
  | Comb(Const("?",_),Abs(v,_)) when fst(dest_var v) <> "i" ->
      X_CHOOSE_THEN v S2N_ESGEN_STRIP_THEN th
  | _ -> ASSUME_TAC th;;

let S2N_ESGEN_Q_TAC rt st =
  W(fun (asl,w) ->
    let qcl = snd(find (fun (_,th) -> is_forall(concl th) &&
      can (find_term (fun t -> match t with Var("QC",_) -> true | _ -> false))
          (concl th)) asl) in
    MP_TAC(SPECL [rt; st] qcl) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST [ACCEPT_TAC S2N_ESGEN_B31_0; FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    DISCH_THEN S2N_ESGEN_STRIP_THEN);;

let S2N_ESGEN_CC_TAC st =
  let rd = mk_comb(`read (memory :> bytes(conn:int64,s2n_connection_size))
                      :armstate->num`,st) in
  SUBGOAL_THEN (mk_exists(`cc:num`,mk_eq(rd,`cc:num`)))
   (X_CHOOSE_THEN `cc:num` (fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)) THENL
   [EXISTS_TAC rd THEN REFL_TAC; ALL_TAC];;

(* the contents of AWS-LC's region at the state st, named km *)
let S2N_ESGEN_KM_TAC st =
  let rd = mk_comb(`read (memory :> bytes(ka:int64,kl:num)):armstate->num`,st)
    in
  SUBGOAL_THEN (mk_exists(`km:num`,mk_eq(rd,`km:num`)))
   (X_CHOOSE_THEN `km:num` (fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)) THENL
   [EXISTS_TAC rd THEN REFL_TAC; ALL_TAC];;

let s2n_esgen_has_read t =
  can (find_term (fun u -> match u with
        Const("read",_) -> true | _ -> false)) t;;

let S2N_ESGEN_ATOMS_TAC =
  W(fun (asl,w) ->
    let rdth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),
                  Comb(Comb(Const("read",_),c),_)),Var("cc",_)) ->
          c = `memory :> bytes(conn:int64,s2n_connection_size)`
      | _ -> false) asl) in
    let ath = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("S2N_CHV2_ES_ATOMS",_),_) -> true | _ -> false) asl) in
    let mth = MATCH_MP S2N_ESGEN_ATOMS_MEM (CONJ rdth ath) in
    let pth = MATCH_MP S2N_ESGEN_PIECES0 rdth in
    let fth = MATCH_MP S2N_ESGEN_FLAG_BYTE_LEMMA rdth in
    let pure = filter (fun t -> not(s2n_esgen_has_read(concl t)))
                (CONJUNCTS(REWRITE_RULE[S2N_CHV2_ES_ATOMS] ath)) in
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_es_atoms_gcc13_O2] mth) THEN
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(REWRITE_RULE[S2N_CHV2_ES_PIECES; S2N_CHV2_ES_KEEP; ALL;
                              WORD_ADD_0] pth)) THEN
    MAP_EVERY ASSUME_TAC (fth :: pure) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = concl ath then ALL_TAC else NO_TAC));;

(* the cases of the chosen PSK, after the witnesses are chosen: psk = 0 is   *)
(* substituted, and the guards of the facts about the PSK (a conjunction of  *)
(* facts about its regions) are removed; psk != 0: the guards are applied    *)

let S2N_ESGEN_PSK_SPLIT body =
  ASM_CASES_TAC s2n_esgen_psk0 THENL
   [S2N_ESGEN_PSK_CASE true THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("==>",_),a),_) when a = `~(word 0:int64 = word 0)` ->
          ALL_TAC
      | _ -> NO_TAC)) THEN
    body (`word 0:int64`,`eds:int32`);
    S2N_ESGEN_UNGUARD THEN body (`psk:int64`,`eds:int32`)];;

(* ------------------------------------------------------------------------- *)
(* The windows of the stack. The facts S2N_CHV2_ES_APART sp NES x of the     *)
(* antecedent give the four windows of the tail for x (S2N_ESGEN_APART4,     *)
(* unfolded) and the window of the call of the contract; the regions of the  *)
(* allocator, apart from the window of NES bytes, are apart from the frame   *)
(* of the function and its slots.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_WINDOWS =
  let a320 = `320 <= NES` and anes = `NES <= val (stackpointer:int64)`
  and aN = `N + 32 <= NES` in
  let win = `word_sub (stackpointer:int64) (word NES),NES` in
  W(fun (asl,w) ->
    let find_fact t = snd(find (fun (_,th) -> concl th = t) asl) in
    let t320 = find_fact a320 and tnes = find_fact anes
    and tN = find_fact aN in
    let aps = filter (fun (_,th) -> match concl th with
        Comb(Comb(Comb(Const("S2N_CHV2_ES_APART",_),_),_),_) -> true
      | _ -> false) asl in
    let nvs = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("nonoverlapping",_),x),y) -> y = win && x <> win
      | _ -> false) asl in
    MAP_EVERY (fun (_,th) ->
      let x = rand(concl th) in
      let w4 = MP (SPECL [`stackpointer:int64`; `NES:num`; x] S2N_ESGEN_WIN1)
                  (CONJ t320 (CONJ tnes th)) in
      let wc = MP (SPECL [`stackpointer:int64`; `NES:num`; `N:num`; x]
                         S2N_ESGEN_WINC1) (CONJ tN (CONJ tnes th)) in
      STRIP_ASSUME_TAC(REWRITE_RULE[S2N_ESGEN_APART4] w4) THEN
      ASSUME_TAC wc) aps THEN
    MAP_EVERY (fun (_,th) ->
      let x = lhand(concl th) in
      let w4 = MP (SPECL [`stackpointer:int64`; `NES:num`; x] S2N_ESGEN_WIN2)
                  (CONJ t320 (CONJ tnes th)) in
      let wc = MP (SPECL [`stackpointer:int64`; `NES:num`; `N:num`; x]
                         S2N_ESGEN_WINC2) (CONJ tN (CONJ tnes th)) in
      STRIP_ASSUME_TAC(REWRITE_RULE[S2N_ESGEN_APART4] w4) THEN
      ASSUME_TAC wc) nvs THEN
    MAP_EVERY (fun (_,th) ->
      FIRST_X_ASSUM(fun t -> if concl t = concl th then ALL_TAC else NO_TAC))
      (aps @ nvs));;

let S2N_ESGEN_FRAME_FACTS =
  MP_TAC(SPEC `stackpointer:int64` S2N_ESGEN_FRAME_DISJOINT) THEN
  STRIP_TAC THEN S2N_ESGEN_SLOT_FACTS;;

let S2N_ESGEN_REGION_FACTS =
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_sub stackpointer (word 32),32))
        (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`stackpointer:int64`; `NES:num`; `32`; `32`;
                  `regions:(int64#num)list`] S2N_ESGEN_ALL_SUBWIN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_VAL_ARITH_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ESGEN_ALL_SLOTS);;

(* ------------------------------------------------------------------------- *)
(* Cases of the flag and the tail.                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_esgen_b0 = `bit 0 (fl56:byte)`;;
let s2n_esgen_b31 = `bit 31 (word_zx (x0:int64):int32)`;;

let s2n_esgen_not_read_conj t =
  is_conj(concl t) &&
  not(can (find_term (fun u ->
        u = `read:(armstate,int64)component->armstate->int64`)) (concl t));;

let S2N_ESGEN_CASE_A =
  FIRST_X_ASSUM(fun th ->
    if concl th = s2n_esgen_b0 then
      RULE_ASSUM_TAC(REWRITE_RULE[EQT_INTRO th]) THEN
      REWRITE_TAC[EQT_INTRO th] THEN ASSUME_TAC th
    else NO_TAC);;

let S2N_ESGEN_CASE_B =
  FIRST_X_ASSUM(fun th ->
    if concl th = mk_neg s2n_esgen_b0 then
      RULE_ASSUM_TAC(REWRITE_RULE[EQF_INTRO th]) THEN
      REWRITE_TAC[EQF_INTRO th] THEN ASSUME_TAC th THEN
      REPEAT(FIRST_X_ASSUM(fun t ->
        if s2n_esgen_not_read_conj t then STRIP_ASSUME_TAC t else NO_TAC))
    else NO_TAC);;

let S2N_ESGEN_MAIN_SETUP =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL; ALLPAIRS] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `NES < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND_64) THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      concl th = `NES <= val (stackpointer:int64)`)) THEN ARITH_TAC;
    ALL_TAC];;

let S2N_ESGEN_TAIL pskt flgt n =
  S2N_ESGEN_SIM_TAC2 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ESGEN_EX,
                      S2N_ESGEN_TL)
    (map (s2n_esgen_inst pskt) (butlast s2n_esgen_ilist_tl) @ [flgt]) n
    [s2n_es_atoms_gcc13_O2; S2N_ESGEN_APART4] THEN
  S2N_ESGEN_LEFTOVER;;

(* the flag byte of the entry: fl56 is the byte of cc *)

let S2N_ESGEN_FL56_TAC =
  W(fun (asl,w) ->
    let is_flag_read th = match concl th with
        Comb(Comb(Const("=",_),
              Comb(Comb(Const("read",_),c),s)),_) ->
          c = `memory :> bytes8(word_add conn (word 2056))` &&
          s = `s0:armstate`
      | _ -> false in
    let ths = filter (fun (_,th) -> is_flag_read th) asl in
    let th1 = snd(find (fun (_,th) -> rand(concl th) = `fl56:byte`) ths)
    and th2 = snd(find (fun (_,th) -> rand(concl th) <> `fl56:byte`) ths) in
    ASSUME_TAC(TRANS (SYM th2) th1));;

(* the exit with -1 after the call, and the continuation *)

let s2n_esgen_ilist_seg1 =
 [`pc:num`; `returnaddress:int64`; `stackpointer:int64`; `conn:int64`;
  `fl56:byte`; `x19_init:int64`; `x20_init:int64`; `x29_init:int64`];;

let s2n_esgen_ilist_seg2j =
 [`pc:num`; `returnaddress:int64`; `stackpointer:int64`; `conn:int64`;
  `x0:int64`; `x19_init:int64`; `x20_init:int64`; `x29_init:int64`;
  `(Q:int32->armstate->bool) (word_zx (x0:int64):int32)`];;

let S2N_ESGEN_W0_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Var("Q",_),_),s) when s = `s2:armstate` ->
        ASSUME_TAC(REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                                READ_ZEROTOP_32] th)
    | _ -> NO_TAC) THEN
  ABBREV_TAC `x0:int64 = read X0 s2`;;

let S2N_ESGEN_FLAG_TERM =
  let l = `read (memory :> bytes8(word_add conn (word 2056))) s6` in
  fun asl ->
    rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = l) asl)));;

let S2N_ESGEN_FLAG_BIT_TAC =
  W(fun (asl,w) ->
    let t = S2N_ESGEN_FLAG_TERM asl in
    SUBGOAL_THEN (mk_icomb(`bit 0`,t)) ASSUME_TAC THENL
     [REWRITE_TAC[BIT_WORD_OR; BIT_WORD_ZX; BIT_WORD_1; DIMINDEX_8;
                  DIMINDEX_32; DIMINDEX_64; ARITH];
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: QK from the frame since the state sb, the final state, *)
(* and the second case of the postcondition for the result rt, the bytes cc  *)
(* of the connection and the witnesses of the facts about the connection.    *)
(* ------------------------------------------------------------------------- *)

let s2n_esgen_witnesses pskt =
  map (s2n_esgen_inst pskt)
   [`eds:int32`; `async:int64`; `psk:int64`; `widx:int16`; `mode:int32`;
    `cv:byte`; `sv:byte`; `ap:num`; `scs:int64`; `maxed:int32`; `pv:byte`;
    `cs:int64`; `pdata:int64`; `psz:int32`; `pal:(byte)list`; `fl:int32`;
    `sm:int32`; `htype:int32`; `cov:byte`; `ctype:int32`; `fov:byte`;
    `ftype:int32`; `fflags:byte`; `prf:int32`; `fle:byte`];;

let S2N_ESGEN_KEPT_TAC rt sb sv =
  W(fun (asl,w) ->
    let kth = snd(find (fun (_,th) -> match concl th with
        Comb(Const("!",_),Abs(_,b)) ->
          (match strip_comb b with
             (Const("S2N_CHV2_ES_KEPT",_),_) -> true | _ -> false)
      | _ -> false) asl) in
    S2N_ESGEN_KEEP_TAC S2N_CHV2_ES_KEPT (SPEC rt kth) sb sv);;

let S2N_ESGEN_ORB = prove
 (`!b:byte. word_zx (word_or (word_zx b:int32) (word 1)):byte =
            word_or b (word 1)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* the postcondition at the final state sv for the result rt and the bytes   *)
(* cc of the connection; the facts about the connection and the byte of the  *)
(* flag come from the assumptions. The conjuncts are told apart by their     *)
(* heads: a rewrite of the whole postcondition with the assumptions is slow. *)

let s2n_esgen_flag_read =
  `memory :> bytes8(word_add conn (word 2056))`;;

let S2N_ESGEN_FLAG_CLAUSE_TAC =
  W(fun (asl,w) ->
    let sv = rand(lhand w) in
    let x = `word(s2n_elp_bytes_gcc13_O2 cc 2056 1):byte` in
    let rd = mk_comb(mk_comb(`read:(armstate,byte)component->armstate->byte`,
                             s2n_esgen_flag_read),sv) in
    FIRST
     [(* the byte is that of cc and has bit 0 *)
      SUBGOAL_THEN (mk_eq(rd,x)) ASSUME_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN (mk_icomb(`bit 0`,x)) ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> if concl th = mk_eq(rd,x) then
        ONCE_REWRITE_TAC[th] else NO_TAC) THEN
      FIRST_ASSUM(fun th -> if concl th = mk_icomb(`bit 0`,x) then
        ACCEPT_TAC(SYM(MATCH_MP S2N_ESGEN_OR1 th)) else NO_TAC);
      (* the byte is the one that the code stored: its form is a chain of    *)
      (* zero extensions around the OR of the byte of cc with 1              *)
      (fun g -> let th = snd(find (fun (_,th) -> match concl th with
           Comb(Comb(Const("=",_),l),_) -> l = rd | _ -> false) asl) in
       let t = rand(concl th) in
       let bv = `b:byte` in
       let t' = subst [bv,x] t in
       let lemma = prove
         (mk_forall(bv,mk_eq(t',list_mk_comb(`word_or:byte->byte->byte`,
                                             [bv; `word 1:byte`]))),
          GEN_TAC THEN CONV_TAC WORD_BLAST) in
       (ONCE_REWRITE_TAC[th] THEN ACCEPT_TAC(SPEC x lemma)) g)]);;

let S2N_ESGEN_ATOMS_POST_TAC pskt =
  let wit = s2n_esgen_witnesses pskt in
  MAP_EVERY EXISTS_TAC wit THEN REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
    if is_exists w then
      EXISTS_TAC `r:int32` THEN EXISTS_TAC `e:int32` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC
    else if is_imp w then
      FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]
    else
      REWRITE_TAC[S2N_CHV2_ES_ATOMS] THEN REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]);;

let S2N_ESGEN_POST_TAC rt pskt =
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
    if not(is_exists w || is_disj w) then ASM_REWRITE_TAC[] THEN NO_TAC
    else
      (if is_disj w then DISJ2_TAC else ALL_TAC) THEN
      EXISTS_TAC rt THEN EXISTS_TAC `cc:num` THEN EXISTS_TAC `km:num` THEN
      REPEAT CONJ_TAC THEN
      W(fun (asl,w) ->
        if is_exists w then S2N_ESGEN_ATOMS_POST_TAC pskt
        else
        match w with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),_)),_)
            when c = s2n_esgen_flag_read -> S2N_ESGEN_FLAG_CLAUSE_TAC
        | Comb(Comb(Comb(Const("S2N_CHV2_ES_PIECES",_),_),_),_) ->
            REWRITE_TAC[S2N_CHV2_ES_PIECES; S2N_CHV2_ES_KEEP; ALL;
                        WORD_ADD_0] THEN ASM_REWRITE_TAC[] THEN NO_TAC
        | _ -> FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC;
                      ACCEPT_TAC S2N_ESGEN_B31_0]));;

(* the exit with -1 after the call of the contract *)

let S2N_ESGEN_EXIT_POST_TAC =
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) ->
    if is_disj w then
      DISJ1_TAC THEN EXISTS_TAC `word_zx (x0:int64):int32` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
    else ASM_REWRITE_TAC[] THEN NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The paths. A: the flag is set, the contract is not used, the facts about  *)
(* the connection are those of the entry state s0 (the contract gives them   *)
(* for the result 0). B: the call of the contract, the exit with -1 for a    *)
(* negative result, and the tail for the others.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGEN_PATH_A =
  S2N_ESGEN_CASE_A THEN S2N_ESGEN_CONTRACTS THEN ENSURES_INIT_TAC "s0" THEN
  S2N_ESGEN_Q_TAC `word 0:int32` `s0:armstate` THEN
  S2N_ESGEN_CC_TAC `s0:armstate` THEN S2N_ESGEN_KM_TAC `s0:armstate` THEN
  S2N_ESGEN_ATOMS_TAC THEN
  S2N_ESGEN_FL56_TAC THEN
  S2N_ESGEN_PSK_SPLIT (fun pskt ->
    S2N_PCREL_MEMORY_TAC THEN S2N_ESGEN_WINDOWS THEN
    S2N_ESGEN_FRAME_FACTS THEN
    ARM_STEPS_TAC S2N_ESGEN_EX (1--6) THEN S2N_ESGEN_PC_TAC S2N_ESGEN_BITS THEN
    S2N_ESGEN_TAIL pskt `fl56:byte` 7 THEN
    S2N_ESGEN_KEPT_TAC `word 0:int32` `s0:armstate` `s7:armstate` THEN
    S2N_ESGEN_FINAL_TAC `s7:armstate` THEN
    S2N_ESGEN_POST_TAC `word 0:int32` pskt);;

let S2N_ESGEN_PATH_B =
  S2N_ESGEN_CASE_B THEN S2N_ESGEN_CONTRACTS THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ESGEN_WINDOWS THEN S2N_ESGEN_FRAME_FACTS THEN
  S2N_ESGEN_REGION_FACTS THEN
  S2N_ESGEN_SIM_TAC2 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ESGEN_EX,
                      S2N_ESGEN_SEG1) s2n_esgen_ilist_seg1 1 [] THEN
  S2N_ESGEN_LEFTOVER THEN
  SUBGOAL_THEN `aligned 16 (word_sub stackpointer (word 32):int64)`
    ASSUME_TAC THENL [ALIGNED_WORD_TAC; ALL_TAC] THEN
  S2N_ESGEN_KEEP_TAC s2n_es_kept_gcc13_O2
    (ASSUME `s2n_es_kept_gcc13_O2 stackpointer P`) `s0:armstate`
    `s1:armstate` THEN
  S2N_ESGEN_CHR_SIM_TAC THEN S2N_ESGEN_LEFTOVER THEN
  S2N_ESGEN_W0_TAC THEN
  ASM_CASES_TAC s2n_esgen_b31 THENL
   [S2N_ESGEN_SIM_TAC2 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ESGEN_EX,
                        S2N_ESGEN_SEG2J) s2n_esgen_ilist_seg2j 3 [] THEN
    S2N_ESGEN_LEFTOVER THEN
    S2N_ESGEN_FINAL_TAC `s3:armstate` THEN S2N_ESGEN_EXIT_POST_TAC;
    S2N_ESGEN_Q_TAC `word_zx (x0:int64):int32` `s2:armstate` THEN
    S2N_ESGEN_CC_TAC `s2:armstate` THEN S2N_ESGEN_KM_TAC `s2:armstate` THEN
    S2N_ESGEN_ATOMS_TAC THEN
    S2N_ESGEN_PSK_SPLIT (fun pskt ->
      S2N_ESGEN_WINDOWS THEN
      ARM_STEPS_TAC S2N_ESGEN_EX (3--6) THEN S2N_ESGEN_FLAG_BIT_TAC THEN
      W(fun (asl,w) -> S2N_ESGEN_TAIL pskt (S2N_ESGEN_FLAG_TERM asl) 7) THEN
      S2N_ESGEN_KEPT_TAC `word_zx (x0:int64):int32` `s2:armstate`
        `s7:armstate` THEN
      S2N_ESGEN_FINAL_TAC `s7:armstate` THEN
      S2N_ESGEN_POST_TAC `word_zx (x0:int64):int32` pskt)];;

let S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(S2N_ESGEN_STMT,
   S2N_ESGEN_MAIN_SETUP THEN ASM_CASES_TAC s2n_esgen_b0 THENL
    [S2N_ESGEN_PATH_A; S2N_ESGEN_PATH_B]);;
