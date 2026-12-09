(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE STATE AFTER THE HANDLER OF A HANDSHAKE MESSAGE IN THE WRITE ITERATION *)
(* OF s2n_negotiate_impl (offsets 848 to 928, through 1344: the label lemma  *)
(* S2N_IMW_L848 of s2n_negotiate_impl_write_spec.ml).                        *)
(*                                                                           *)
(* The handler returned 0 and left the header (the type byte and three       *)
(* zero bytes for the length) and the body of the message in handshake.io;   *)
(* the message is in flight. The code reports the timing checkpoint of the   *)
(* entry of the table at the position (the shared call of s2n_imx_ck.ml),    *)
(* tests the result, finds that the record type is 22, and calls             *)
(* s2n_handshake_finish_header on handshake.io (offset 1344), which writes   *)
(* the length into the header. The call is made through its lift             *)
(* (S2N_IMW_FINISH_HEADER: one outcome, the invariant between calls with     *)
(* the message complete); its result 0 is tested at offset 1352 and the      *)
(* code goes on at offset 928: the label lemma S2N_IMW_L928 (the send of the *)
(* record), applied by T_SUB.                                                *)
(*                                                                           *)
(* The checkpoint is a committed callee that changes only its stack window,  *)
(* but the lift needs, at its call, the invariant inside a call, the extra   *)
(* conjunct s2n_imw_drvonly, the message in handshake.io, the room in        *)
(* handshake.io (from the invariant inside a call and the message not being  *)
(* the Finished of the client) and the kept values of out, which are         *)
(* predicates of the state: they are carried over the checkpoint by the      *)
(* blindness lemmas to the stack window of the pass (S2N_IMW_ENV_BLIND_SINV  *)
(* and the assumed S2N_IMX_ENV_BLIND_AUX of s2n_imx_ck.ml, with the bound of *)
(* the length of the body from S2N_IMX_FLIGHT_LEN). After the lift           *)
(* the invariant between calls that it gives is carried over the test of the *)
(* result by S2N_IMW_ENV_BLIND_INV.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imx_ck.ml";;

(* the blindness at the entry: the invariant inside the call, and the extra *)
(* conjunct, the message in handshake.io and the kept values of out (with   *)
(* the bound of the length of the body, from the legality of the flight)    *)
let S2N_IMX_BLIND_SA_TAC =
  MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g1:tls_ghost`; `mt:byte`;
                `body:byte list`] S2N_IMX_FLIGHT_LEN) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_SINV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`g1:tls_ghost`;
           "h",`h1:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_sinv")] THEN
  MP_TAC(s2n_imw_spec S2N_IMX_ENV_BLIND_AUX
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`g1:tls_ghost`;
           "h",`h1:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_aux")];;

(* handshake.io has the room that the lift asks for: from the invariant     *)
(* inside the call and the message not being the Finished of the client      *)
let S2N_IMX_HIO_OK_TAC (st:term) =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_srv_inv_send_in" (concl th) &&
      rand(concl th) = st) asl) in
    let sp = REWRITE_RULE[S2N_HSL_INV_SPLIT] inv in
    let hio = find (fun th -> has_const_named "s2n_int_hio" (concl th))
                (CONJUNCTS sp) in
    let nf = snd(find (fun (_,th) ->
      concl th = `~(tls_nfin (tls_ev_msgs (tls_g_tr g1)) = 2)`) asl) in
    ASSUME_TAC(MATCH_MP S2N_HSL_HIO_OK_OF_INT_HIO (CONJ hio nf)));;

(* the position as the lift states it, in the val forms of its arguments    *)
let S2N_IMX_POS_VAL_TAC =
  W(fun (asl,w) ->
    let lt v = snd(find (fun (_,th) ->
      concl th = mk_binop `(<):num->num->bool` v `4294967296`) asl) in
    let vt = MP (SPEC `t0:num` S2N_IMX_VALW32) (lt `t0:num`)
    and vm = MP (SPEC `m0:num` S2N_IMX_VALW32) (lt `m0:num`) in
    let v2 = prove(`val(word 2:int32) = 2`,
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV) in
    SUBGOAL_THEN
     `s2n_rel_progress (val(word 2:int32)) (val(word t0:int32))
        (val(word m0:int32) + 1) (APPEND (tls_g_tr g1) (tls_g_fl g1))`
     ASSUME_TAC THENL
     [REWRITE_TAC[vt; vm; v2] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]);;

let s2n_imx_l848_lits =
  `[(word_sub stackpointer (word(sk + 130960)):int64),sk + 130832;
    (tlsb:int64),libs2n_tls_size]`;;

let s2n_imx_l848_fh_il = s2n_imw_ilist S2N_IMW_FINISH_HEADER
  ["n",`130832`; "stackpointer",`read SP s`; "returnaddress",`read X30 s`;
   "P",imwP; "h",`h1:H`; "g",`g1:tls_ghost`;
   "ht",`word t0:int32`; "mn",`word m0:int32`; "sm",`word 2:int32`];;

(* the start: the facts of the invariant inside a call, the configuration,  *)
(* the table lookups and the blindness lemmas                               *)
let S2N_IMX_L848_PRE_TAC =
  S2N_IMW_LAB_START_TAC THEN S2N_IMX_SFACTS_TAC THEN S2N_IMX_SCONFIG_TAC THEN
  ABBREV_TAC `cfgp:int64 = read (memory :> bytes64 (word_add conn (word 8)))
                           s0` THEN
  S2N_IMX_SGOT_CLOCK_TAC THEN S2N_IMW_CLOCK_TAC THEN S2N_IMW_APART_TAC THEN
  S2N_IMX_BOUNDS_TAC THEN S2N_IMX_NAME_TAC THEN S2N_IMX_MODE_TAC THEN
  S2N_IMX_MEAS_TAC THEN S2N_IMX_BLIND_SA_TAC;;

(* the blindness of the invariant between calls at the state st *)
let S2N_IMX_BLIND_INV_AT_TAC (st:term) (lbl:string) =
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_INV
          ["n",`130960`; "P",imwP; "s",st; "g",`g1:tls_ghost`;
           "h",`h1:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC lbl)];;

let s2n_imx_l848_l928_il =
  s2n_imw_ilist S2N_IMW_L928
   ["P",imwP; "e",`EvMsg F (tls_handshake (mt,body))`; "ct",`22`];;

(* the call of the checkpoint, the instructions up to the call of the lift  *)
(* (steps 19 to 23), the facts at the call, the lift, the test of its       *)
(* result (step 25), and the label lemma of the send                        *)
let S2N_IMX_L848_TAC =
  S2N_IMX_L848_PRE_TAC THEN S2N_IMX_STEPS_TAC THEN S2N_IMX_CKPT_TAC THEN
  ARM_STEPS_TAC ex (19--23) THEN S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_sinv" S2N_IMW_WENV `s23:armstate` THEN
  S2N_IMW_UNBLIND_TAC "blind_aux" S2N_IMW_WENV `s23:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s23:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMX_HIO_OK_TAC `s23:armstate` THEN S2N_IMX_POS_VAL_TAC THEN
  SUBGOAL_THEN `208 <= sk + 130832` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  S2N_IMW_ENV_AT 130832 128 THEN
  S2N_IMX_LOCAL_APART_TAC THEN S2N_IMX_LOCAL_REGIONS_TAC THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imx_l848_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMW_FINISH_HEADER) s2n_imx_l848_fh_il 24 THEN
  S2N_IMW_SLOT_FACTS_DROP THEN S2N_IMX_KEEPO_AT_TAC `s24:armstate` THEN
  S2N_IMX_BLIND_INV_AT_TAC `s24:armstate` "blind_inv24" THEN
  ARM_STEPS_TAC ex [25] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv24" S2N_IMW_WENV `s25:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s25:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMX_MEAS_END_TAC `s25:armstate` THEN
  SUBGOAL_THEN `?m. EvMsg F (tls_handshake (mt,body)) = EvMsg F m`
    ASSUME_TAC THENL
   [EXISTS_TAC `tls_handshake (mt,body)` THEN REFL_TAC; ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L928) s2n_imx_l848_l928_il 26;;

let S2N_IMW_L848 = prove(S2N_IMW_L848_STMT, S2N_IMX_L848_TAC);;
