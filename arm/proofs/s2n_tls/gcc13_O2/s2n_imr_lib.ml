(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TACTICS shared by the proofs of the read pass, the tail, the loop and *)
(* the entry of s2n_negotiate_impl (the S2N_IMR_ prefix). They extend the    *)
(* library of the write pass (s2n_imw_lib.ml: the environment, the facts of  *)
(* the invariant, the blindness of the invariant to the frame of a call, the *)
(* call of a lift) to the heads of the loop and the tail.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;

(* the invariant of a head: nothing in flight and the invariant of the     *)
(* drivers: split in the assumptions                                         *)
let S2N_IMR_HEAD_TAC =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_drv_head" (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_drv_head] th) else NO_TAC);;

(* the ghosts of the fields that the code of the loop reads and tests: the   *)
(* low half of X7 (the state machine) is a word of its own for the flags of  *)
(* the comparison                                                            *)
let S2N_IMR_GHOSTS =
  GHOST_INTRO_TAC `x7:int64` `read X7` THEN
  GHOST_INTRO_TAC `mn32:int32`
    `read (memory :> bytes32 (word_add conn (word 2032)))` THEN
  GHOST_INTRO_TAC `ht32:int32`
    `read (memory :> bytes32 (word_add conn (word 2028)))` THEN
  GHOST_INTRO_TAC `sm32:int32`
    `read (memory :> bytes32 (word_add conn (word 2060)))` THEN
  GHOST_INTRO_TAC `eom32:int32`
    `read (memory :> bytes32 (word_add conn (word 2036)))`;;

(* the start of a proof from the head with the registers of the loop: the   *)
(* environment, the ghosts, the facts of the invariant, the word of the     *)
(* state machine as a ghost                                                  *)
let S2N_IMR_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN S2N_IMR_GHOSTS THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN
  S2N_IMR_HEAD_TAC THEN
  S2N_IMW_FACTS_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `word_zx(x7:int64):int32 = sm32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read W7 s0 = sm32` then MP_TAC th
                          else NO_TAC) THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_IMW_RW_GHOSTS_TAC;;

(* the invariant of the drivers at the state sn from the head and the       *)
(* blindness fact "blind_inv" (the nothing-in-flight conjunct kept)          *)
let S2N_IMR_HEAD_AT_TAC (sn:string) =
  W(fun (asl,w) ->
    let sv = mk_var(sn,`:armstate`) in
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) && rand(concl th) = sv) asl) in
    let fl = snd(find (fun (_,th) -> concl th = `tls_g_fl g = []`) asl) in
    ASSUME_TAC(PURE_REWRITE_RULE[GSYM s2n_drv_head] (CONJ fl inv)));;

(* the frame of the lifts that the iterations call (the stack window below   *)
(* the frame of the function, the thread-local block, *blocked, the         *)
(* callbacks' region, errno) and the instantiation of a lift at a call       *)
(* from the function: the window n of the callee is 130832 (130960 less the *)
(* frame of 128 bytes)                                                       *)
let s2n_imr_lits = `[(word_sub stackpointer (word(sk + 130960)):int64),
                      sk + 130832;
    (tlsb:int64),libs2n_tls_size; (blocked:int64),4; (io:int64),iol;
    (eloc:int64),4]`;;

let s2n_imr_il lift =
  s2n_imw_ilist lift
    ["n",`130832`; "stackpointer",`read SP s`; "returnaddress",`read X30 s`;
     "P",imwP];;

(* the environment of a callee called d bytes below the frame, with the      *)
(* window n1: from the environment of the function (window 130960), which    *)
(* is the one among the assumptions with that window                         *)
let S2N_IMR_ENV_AT n1 d =
  FIRST_ASSUM(fun envth ->
    let (h,args) = strip_comb (concl envth) in
    if is_const h && fst(dest_const h) = "s2n_srv_env_hyp" &&
       el 3 args = `130960` then
        let th0 = SPEC_ALL S2N_IMW_ENV_SHIFT in
        let ante,_ = dest_imp(concl th0) in
        let pat = hd(conjuncts ante) in
        let inst = term_match [] pat (concl envth) in
        let th1 = INSTANTIATE_ALL inst th0 in
        let th2 = INST [mk_small_numeral n1,`n1:num`;
                        mk_small_numeral d,`d:num`] th1 in
        MP_TAC th2 THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          FIRST [FIRST_ASSUM ACCEPT_TAC;
                 (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC);
                 ASM_ARITH_TAC];
          DISCH_THEN ASSUME_TAC]
    else NO_TAC);;

(* the entry of the table of handshakes at the position of the connection:   *)
(* the word, and the same with the address in the form of the simulation     *)
let S2N_IMR_ENTRY_TAC =
  MP_TAC(SPECL [`pc:num`; `mn32:int32`; `ht32:int32`; `s0:armstate`]
               S2N_IMW_ENTRY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      S2N_IMW_ARITH_FROM [`val(mn32:int32) < 30`]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
                       ASSUME_TAC(REWRITE_RULE[WORD_ADD] th));;

(* the writer of the entry i of the state machine of TLS 1.3, as a byte at   *)
(* the address that the simulation uses                                      *)
let S2N_IMR_SMBYTE_TAC (i:int) =
  MP_TAC(SPECL [`pc:num`; mk_small_numeral i; `s0:armstate`] S2N_IMW_SMBYTE_PC)
  THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let th1 = CONV_RULE (DEPTH_CONV NUM_RED_CONV)
      (if i = 20 then REWRITE_RULE[S2N_IMW_WRITER_20] th else th) in
    ASSUME_TAC th1 THEN ASSUME_TAC(REWRITE_RULE[WORD_ADD] th1));;

(* ------------------------------------------------------------------------- *)
(* The error exit: the code of s2n_errno is read through __tls_get_addr and  *)
(* its type asked of s2n_error_get_type (the code of the ghost e32), then    *)
(* s2n_set_blocked_error_from_errno; the facts about the codes and the       *)
(* region of the byte of the connection that the last may set.               *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_ZX1 = prove
 (`word_zx (word 201326592:int64):int32 = word 201326592`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_IMR_ZX2 = prove
 (`word_zx (word 201326592:int32):int64 = word 201326592`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_IMR_NE1 = prove
 (`~(word 201326592:int32 = word 201326593)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_IMR_NE2 = prove
 (`~(word 201326592:int32 = word 201326594)`, CONV_TAC WORD_REDUCE_CONV);;

(* a code that is not of the type blocked is none of the codes that          *)
(* s2n_set_blocked_error_from_errno acts on                                  *)
let S2N_IMR_NOT_BLOCKED_NE = prove
 (`!e:int32. ~s2n_drv_blocked_type e
             ==> ~(e = word 201326593) /\ ~(e = word 201326594)`,
  GEN_TAC THEN REWRITE_TAC[s2n_drv_blocked_type] THEN DISCH_TAC THEN
  CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* a code that is not of the type blocked is not S2N_ERR_IO_BLOCKED *)
let S2N_IMR_NOT_BLOCKED_NEIO = prove
 (`!e:int32. ~s2n_drv_blocked_type e ==> ~(e = word S2N_ERR_IO_BLOCKED)`,
  GEN_TAC THEN REWRITE_TAC[s2n_drv_blocked_type] THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the code is read: the first steps and the call of the type of the error  *)
let S2N_IMR_ERRNO_TAC =
  ARM_STEPS_TAC ex [1] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (2--3) THEN
  S2N_PLT_TAC ex 3 THEN S2N_CALL_TAC "tls_errno" ex [`read X30 s`] 8 THEN
  ARM_STEPS_TAC ex (9--11);;

let S2N_IMR_W0_TAC (sn:string) (c:term) =
  SUBGOAL_THEN (mk_eq(mk_comb(`read W0`,mk_var(sn,`:armstate`)),c))
    ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH];
    ALL_TAC];;

(* the facts that s2n_set_blocked_error_from_errno asks of the byte of the   *)
(* connection that it may set (the flag paused of the handshake) and the     *)
(* other regions                                                             *)
let S2N_IMR_PAUSED_TAC =
  SUBGOAL_THEN
   `nonoverlapping (blocked:int64,4) (word_add conn (word 2056),1)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN
    MATCH_MP_TAC S2N_IMW_CONN_BYTE_NONOV THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word 2056),1) (word pc:int64,libs2n_size)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_CONN_BYTE_NONOV THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word 2056),1)
                   (tlsb:int64,libs2n_tls_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_CONN_BYTE_NONOV THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word 2056),1)
      (word_sub (word_sub stackpointer (word 128)) (word 32):int64,32)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC
     `(word_sub stackpointer (word(sk + 130960)):int64,sk + 130960)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[WORD_RULE
        `word_sub (word_sub sp (word 128)) (word 32):int64 =
         word_sub sp (word 160)`] THEN
      MATCH_MP_TAC S2N_IMW_G_CONTAINED_SUB THEN
      REPEAT CONJ_TAC THEN
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      S2N_IMW_ARITH_FROM [`sk + 130960 <= val(stackpointer:int64)`];
      MATCH_MP_TAC S2N_IMW_CONN_BYTE_NONOV THEN
      CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC];;
