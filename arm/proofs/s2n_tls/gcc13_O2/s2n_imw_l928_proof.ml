(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE SEND OF THE MESSAGE IN HANDSHAKE.IO IN THE WRITE ITERATION OF         *)
(* s2n_negotiate_impl (offsets 928 to 944: the label lemma S2N_IMW_L928 of   *)
(* s2n_negotiate_impl_write_spec.ml).                                        *)
(*                                                                           *)
(* The message (or the change_cipher_spec record) is complete in             *)
(* handshake.io and the out buffer is empty. The code passes the connection, *)
(* the record type of the entry in flight (22 for a handshake message, 20    *)
(* for the change_cipher_spec record) and the address of a local word (which *)
(* holds 0 and receives the blocking state) to s2n_handshake_message_send,   *)
(* which writes the record into out and flushes it. The call is made through *)
(* its lift (S2N_IMW_MESSAGE_SEND: the cases of the statements K4, ob and    *)
(* ccs in one), whose four outcomes are:                                     *)
(*  - the call returned 0: the ghost state is on the way from the entry      *)
(*    state of the iteration to the state with everything sent, and the      *)
(*    rest of the iteration is the label lemma S2N_IMW_L944, applied at the  *)
(*    return (the test of the result at offset 944 comes first);             *)
(*  - the call returned -1 and the post is that of the blocked write or of   *)
(*    the failed write with S2N_ERR_IO: the test is taken, the code goes to  *)
(*    the error exit (offset 1040, the label lemma S2N_IMW_L1040) with the   *)
(*    ghost step of the lift composed with the way from the entry state      *)
(*    (S2N_IMW_REL_STEP), and the environment (the code, tables and imports  *)
(*    of the image, which no statement of the lift gives) from the           *)
(*    blindness lemma at the state before the call and the frame of the      *)
(*    lift, taken inside the call tactic before the call update discards it; *)
(*  - the call returned -1 and no statement gives the error (the failures of *)
(*    the records before the flush): the claim is s2n_drv_ufail at the site  *)
(*    944, the test of the result.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* The local word at sp + 120 of the frame of the iteration (the argument    *)
(* of the call) lies in the window of the pass, so it is apart from the      *)
(* regions that the window is apart from, and from the saved registers.      *)
(* ------------------------------------------------------------------------- *)

let S2N_IMX_LOC_IN_PWIN = prove
 (`!(sp:int64) sk.
     sk + 130960 <= val sp
     ==> contained (word_add (word_sub sp (word 128)) (word 120):int64,4)
                   (word_sub sp (word(sk + 130960)),sk + 130960)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 128)) (word 120):int64 =
                         word_sub sp (word 8)`] THEN
  MATCH_MP_TAC S2N_IMW_G_CONTAINED_SUB THEN REPEAT CONJ_TAC THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  ASM_ARITH_TAC);;

let S2N_IMX_SLOT_LOCAL = prove
 (`!(sp:int64) k.
     16 <= k /\ k <= 128 /\ 128 <= val sp
     ==> nonoverlapping (word_sub sp (word k),8)
                        (word_add (word_sub sp (word 128)) (word 120),4)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 128)) (word 120):int64 =
                         word_sub sp (word 8)`] THEN
  MP_TAC(SPECL [`word_sub (sp:int64) (word 8)`; `k - 8`; `4`]
               ALLOC_STACK_DISJOINT) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word_sub (sp:int64) (word 8)) (word(k - 8)) =
                word_sub sp (word k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE `word_sub (word_sub sp a) b:int64 =
                           word_sub sp (word_add a b)`] THEN
    REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub (sp:int64) (word k),k - 8)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* the local is apart from the fixed regions of the environment (the list   *)
(* of the antecedent of the lift: the TLS block, *blocked, errno, the        *)
(* region of the callbacks, the image, the data of the image, the first      *)
(* byte and the first page, the region of the events: both forms of the      *)
(* first page, so that the proof does not depend on which the lift states)  *)
let S2N_IMW928_LOCAL_APART_TAC =
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word(sk + 130960)):int64,
                    sk + 130960) (word 0:int64,1)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING
    THEN EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun x ->
    SUBGOAL_THEN
      (mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
        `(word_add (word_sub stackpointer (word 128)) (word 120):int64),4`),x))
      ASSUME_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC S2N_IMW_PWIN THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_IMX_LOC_IN_PWIN THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC])
   [`(tlsb:int64),(libs2n_tls_size:num)`; `(blocked:int64),4`;
    `(eloc:int64),4`; `(ka:int64),(kl:num)`; `(io:int64),(iol:num)`;
    `(word pc:int64),(libs2n_size:num)`;
    `(word (pc + libs2n_data):int64),(libs2n_data_size:num)`;
    `(word 0:int64),1`; `(word 0:int64),4096`; `(ea:int64),(el:num)`];;

(* ... and from the regions of the allocator *)
let S2N_IMW928_LOCAL_REGIONS_TAC =
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_add (word_sub stackpointer (word 128))
                                  (word 120):int64,4)) regions`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_ALL_NONOV_SUB THEN EXISTS_TAC S2N_IMW_PWIN THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMX_LOC_IN_PWIN THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* the saved registers of the frame are apart from the local *)
let S2N_IMX_SLOT_LOCAL_TAC =
  MAP_EVERY (fun k ->
    let sl = s2n_imw_slot k in
    SUBGOAL_THEN
      (mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,sl),
        `(word_add (word_sub stackpointer (word 128)) (word 120):int64),4`))
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPEC (mk_small_numeral k)
        (ISPEC `stackpointer:int64` S2N_IMX_SLOT_LOCAL)) THEN
      REPEAT CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; CONV_TAC NUM_REDUCE_CONV;
        MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_64] THEN
        S2N_IMW_ARITH_FROM [`sk + 130960 <= val(stackpointer:int64)`]];
      ALL_TAC])
   S2N_IMW_SLOT_KS;;

(* ------------------------------------------------------------------------- *)
(* Pure facts: the event in flight is not changed by the send, and the       *)
(* measure of the loop (the entries left of the table and the input left) is *)
(* that of the entry.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_IMX_MID_FL = prove
 (`!g1 gS (e:tls_ev).
     s2n_imw_mid g1 gS /\ tls_g_fl g1 = [e] ==> tls_g_fl gS = [e]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imw_mid] THEN
  STRIP_TAC THEN ASM_MESON_TAC[NOT_CONS_NIL; CONS_11]);;

let S2N_IMX_MID_MEASURE = prove
 (`!conn g1 gS (s5:armstate) n m0.
     s2n_imw_mid g1 gS /\
     32 * LENGTH(tls_g_inp g1) + (32 - val(word m0:int32)) = n /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s5 = word m0
     ==> s2n_drv_measure conn gS s5 = n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tls_g_inp gS = tls_g_inp g1` ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_imw_mid g1 gS` THEN REWRITE_TAC[s2n_imw_mid] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_drv_measure]);;

let S2N_IMX_IO_NOT_BLOCKED = prove
 (`~s2n_drv_blocked_type (word (S2N_ERR_IO:num):int32)`,
  REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The call tactic of the lifts (S2N_IMW_G_SUB_TAC) with a tactic hook that  *)
(* runs when the frame of the callee between the call state and the state    *)
(* after it is an assumption (before the call update discards it): the      *)
(* environment of the image at the state after the call is derived there.    *)
(* ------------------------------------------------------------------------- *)

let S2N_IMX_G_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun hook ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_IMW_G_IDEMPOT_TAC THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(DEPTH_CONV S2N_IMW_G_WIN_CONV)
          (CONV_RULE(ONCE_DEPTH_CONV S2N_IMW_G_STACK_NORM_CONV) th1)))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_IMW_G_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    hook THEN
    S2N_IMW_G_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The start and the call.                                                   *)
(* ------------------------------------------------------------------------- *)

(* the frame of the lift and the instantiation of its arguments *)
let s2n_imx_l928_lits =
  `[(word_sub stackpointer (word(sk + 130960)):int64),sk + 130832;
    (tlsb:int64),libs2n_tls_size; (ka:int64),kl; (io:int64),iol;
    (eloc:int64),4]`;;

let s2n_imx_l928_il = s2n_imw_ilist S2N_IMW_MESSAGE_SEND
  ["n",`130832`; "stackpointer",`read SP s`; "returnaddress",`read X30 s`;
   "P",imwP; "h",`h1:H`; "g",`g1:tls_ghost`;
   "ht",`word t0:int32`; "mn",`word m0:int32`; "sm",`word 2:int32`];;

(* the record type is 22 or 20 *)
let S2N_IMX_CT_TAC =
  SUBGOAL_THEN `ct = 22 \/ ct = 20` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_disj(concl th) && has_const_named "EvCcs" (concl th)
      then MP_TAC th else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the measure in numeric form, before the steps *)
let S2N_IMW928_MEAS_TAC =
  SUBGOAL_THEN `32 * LENGTH(tls_g_inp g1) + (32 - val(word m0:int32)) = n`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_drv_measure conn g1 (s0:armstate) = n` then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s0 =
                    word m0` then REWRITE_TAC[e] else NO_TAC) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC];;

(* the blindness of the invariant at the entry *)
let S2N_IMX_BLIND_TAC =
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_INV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`g1:tls_ghost`;
           "h",`h1:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_inv")];;

(* the three moves that prepare the arguments, the call, and the facts     *)
(* that the lift asks for: the blindness of the environment at the state   *)
(* before the call gives the environment after it (inside the call tactic) *)
let S2N_IMX_L928_CALL_TAC =
  ARM_STEPS_TAC ex (1--3) THEN ARM_STEPS_TAC ex [4] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s4:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s4:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s4:armstate`) asl) in
    ASSUME_TAC(find (fun th ->
      concl th = `s2n_srv_env pc imp hs12 sm12 (s4:armstate)`)
      (CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv)))) THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_ENV
          ["n",`130960`; "P",imwP; "s",`s4:armstate`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_env4")] THEN
  S2N_IMW_ENV_AT 130832 128 THEN
  SUBGOAL_THEN `4368 + cbw <= 130832` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_IMW928_LOCAL_APART_TAC THEN S2N_IMW928_LOCAL_REGIONS_TAC THEN
  S2N_IMX_CT_TAC THEN
  SUBGOAL_THEN `read (W1 :> bottom_16 :> bottom_8) s4 = word ct:byte`
    ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                bottom_16; bottom_8; bottomhalf; READ_SUBWORD; DIMINDEX_16;
                DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
      concl th = `ct = 22 \/ ct = 20`)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imx_l928_lits THEN S2N_IMX_SLOT_LOCAL_TAC THEN
  S2N_IMX_G_SUB_TAC (ex,S2N_IMW_MESSAGE_SEND)
    (S2N_IMW_UNBLIND2_TAC "blind_env4" S2N_IMW_WFULL `s4:armstate`
       `s5:armstate`) s2n_imx_l928_il 5 THEN
  S2N_IMW_SLOT_FACTS_DROP;;

let S2N_IMX_L928_PRE_TAC =
  S2N_IMW_LAB_START_TAC THEN S2N_IMW_FACTS_TAC THEN S2N_IMW_APART_TAC THEN
  S2N_IMW_ENV_ASSUME_TAC THEN S2N_IMW928_MEAS_TAC THEN S2N_IMX_BLIND_TAC THEN
  S2N_IMX_L928_CALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The four outcomes.                                                        *)
(* ------------------------------------------------------------------------- *)

(* the send returned 0: the label lemma of the state after the test *)
let s2n_imx_l928_l944_il =
  s2n_imw_ilist S2N_IMW_L944 ["P",imwP; "h1",`h':H`];;

let S2N_IMX_L928_A_FACTS_TAC =
  SUBGOAL_THEN `s2n_imw_mid g gS` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`; `g1:tls_ghost`;
                          `gS:tls_ghost`] S2N_IMW_REL_MID) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMW_MID_REL THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_g_fl gS = [e:tls_ev]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMX_MID_FL THEN EXISTS_TAC `g1:tls_ghost` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_drv_measure conn gS (s5:armstate) = n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `g1:tls_ghost`; `gS:tls_ghost`;
      `s5:armstate`; `n:num`; `m0:num`] S2N_IMX_MID_MEASURE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_IMX_L928_A_TAC =
  S2N_IMX_L928_A_FACTS_TAC THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L944) s2n_imx_l928_l944_il 6;;

(* the send returned -1 with a post: the test is taken, the error exit *)
let s2n_imx_l928_l1040_il =
  s2n_imw_ilist S2N_IMW_L1040 ["P",imwP; "h2",`h':H`];;

let S2N_IMX_L928_POST_TAC =
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_drv_post" (concl th)
    then MP_TAC(REWRITE_RULE[s2n_drv_post; distinctness "tls_oc"] th)
    else NO_TAC) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

(* a region that the step from s to s' (registers only) keeps *)
let S2N_IMX_KEPT_TAC (a:term) (k:term) (s:term) (s':term) =
  S2N_IMW_FRAME_FACT_AT `[]:(int64#num)list` s' THEN
  MP_TAC(ISPECL [`[]:(int64#num)list`; a; k; s; s'] S2N_IMW_FRAME_BYTES) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  S2N_IMW_DROP_FRAME `[]:(int64#num)list` s';;

(* the test of the result (step 6), and the facts at its state: the post of *)
(* the blocked outcome and the environment by blindness, the heap           *)
let S2N_IMX_L928_STEP6_TAC (blocked:bool) =
  (if blocked then
     MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_BPOST
              ["n",`130960`; "P",imwP; "s",`s5:armstate`; "g",`gc:tls_ghost`;
               "h",`h':H`]) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[s2n_imw_bpost] THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC];
       DISCH_THEN(LABEL_TAC "blind_bp")]
   else ALL_TAC) THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_ENV
          ["n",`130960`; "P",imwP; "s",`s5:armstate`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_env5")] THEN
  ARM_STEPS_TAC ex [6] THEN
  S2N_IMX_KEPT_TAC `io:int64` `iol:num` `s5:armstate` `s6:armstate` THEN
  (if blocked then
     S2N_IMW_UNBLIND_TAC "blind_bp" S2N_IMW_WENV `s6:armstate`
   else ALL_TAC) THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h':H) (s6:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMW_UNBLIND2_TAC "blind_env5" S2N_IMW_WFULL `s5:armstate`
    `s6:armstate`;;

(* the step of the lift (from the state g1 of the call) as a step from the  *)
(* entry state g of the iteration                                           *)
let S2N_IMX_STEP_TAC (gl:term) (oct:term) =
  SUBGOAL_THEN
   (vsubst [gl,`gl:tls_ghost`; oct,`oc:tls_oc`]
     `tls_step (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg fair_r
        fair_w g gl oc`) ASSUME_TAC THENL
   [MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
                  `g:tls_ghost`; `g1:tls_ghost`; gl; oct]
                 S2N_IMW_REL_STEP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC S2N_IMW_MID_REL THEN FIRST_ASSUM ACCEPT_TAC;
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the blocked write *)
let S2N_IMX_L928_B_TAC =
  S2N_IMX_L928_POST_TAC THEN
  S2N_IMX_L928_STEP6_TAC true THEN
  S2N_IMX_STEP_TAC `gc:tls_ghost` `OcBlockedWrite` THEN
  SUBGOAL_THEN
   `?gc':tls_ghost.
      tls_step (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg fair_r
        fair_w g gc' OcBlockedWrite /\
      read X0 s6 = word 0xffffffff /\
      read (memory :> bytes32 (word_add tlsb (word (tls_s2n_errno:num)))) s6 =
      word (S2N_ERR_IO_BLOCKED:num) /\
      read (memory :> bytes32 eloc) s6 = word 11 /\
      read (memory :> bytes32 blocked) s6 = word 2 /\
      inpf (read (memory :> bytes(io,iol)) s6) = tls_g_inp gc' /\
      outpf (read (memory :> bytes(io,iol)) s6) = tls_g_S gc' /\
      tls_head_ok (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg gc' /\
      (tls_g_fl gc' = [] ==>
       tls_g_S gc' = tls_g_wire (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN
                                  dps) gc') /\
      s2n_imw_bpost pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
        (cipv:num->int64->C option) kv
        (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg conn recvf sendf
        rctx sctx (live:H->(int64#num)list) (h':H) gc' s6` ASSUME_TAC THENL
   [EXISTS_TAC `gc:tls_ghost` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L1040) s2n_imx_l928_l1040_il 7;;

(* the failed write with S2N_ERR_IO: not of the type blocked *)
let S2N_IMX_L928_C_TAC =
  S2N_IMX_L928_POST_TAC THEN
  S2N_IMX_L928_STEP6_TAC false THEN
  S2N_IMX_STEP_TAC `gc:tls_ghost` `OcFailed` THEN
  SUBGOAL_THEN
   `~s2n_drv_blocked_type
      (read (memory :> bytes32 (word_add tlsb
         (word (tls_s2n_errno:num)))) (s6:armstate))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_IMX_IO_NOT_BLOCKED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?g':tls_ghost.
      tls_step (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg fair_r
        fair_w g g' OcFailed /\
      inpf (read (memory :> bytes(io,iol)) s6) = tls_g_inp g' /\
      outpf (read (memory :> bytes(io,iol)) s6) = tls_g_S g'` ASSUME_TAC THENL
   [EXISTS_TAC `gc:tls_ghost` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L1040) s2n_imx_l928_l1040_il 7;;

(* the failure that no statement classifies: the claim is the unclaimed     *)
(* continuation s2n_drv_ufail at the site 944 (the test of the result,      *)
(* which has bit 31 set)                                                    *)
let S2N_IMX_L928_D_TAC =
  S2N_IMX_STEP_TAC `g':tls_ghost` `OcFailed` THEN
  S2N_IMW_G_FINAL_TAC `s5:armstate` THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN REWRITE_TAC[s2n_drv_ufail] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `s2n_negotiate_impl + 944` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_drv_ufail_sites; MEM] THEN CONV_TAC NUM_REDUCE_CONV;
      S2N_IMW_NORM_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[BIT_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[]];;

let S2N_IMW_L928_TAC =
  S2N_IMX_L928_PRE_TAC THENL
   [S2N_IMX_L928_A_TAC; S2N_IMX_L928_B_TAC; S2N_IMX_L928_C_TAC;
    S2N_IMX_L928_D_TAC];;

let S2N_IMW_L928 = prove(S2N_IMW_L928_STMT, S2N_IMW_L928_TAC);;
