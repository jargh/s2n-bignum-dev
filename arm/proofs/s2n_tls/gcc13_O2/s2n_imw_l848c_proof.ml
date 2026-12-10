(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE STATE AFTER THE HANDLER OF THE CHANGE_CIPHER_SPEC RECORD IN THE WRITE *)
(* ITERATION OF s2n_negotiate_impl (offsets 848 to 928: the label lemma      *)
(* S2N_IMW_L848C of s2n_negotiate_impl_write_spec.ml).                       *)
(*                                                                           *)
(* The handler returned 0 and left the byte of the record in handshake.io    *)
(* (the event EvCcs F is in flight). The code reports the timing checkpoint  *)
(* of the entry of the table at the position (the shared call of             *)
(* s2n_imx_ck.ml), tests the result, finds that the record type is 20 and    *)
(* not 22 (no header to complete), and goes on at offset 928: the label      *)
(* lemma S2N_IMW_L928 (the send of the record), applied by T_SUB. Its        *)
(* precondition is the invariant between calls at the ghost state g1. It is  *)
(* built at the entry from the invariant inside a call that the contract of  *)
(* the handler gives, the conjunct s2n_imw_drvonly (the four parts of the    *)
(* invariant between calls that the one inside a call does not have) and the *)
(* byte in handshake.io (S2N_IMX_SINV_DRV, a pure bridge), and carried over  *)
(* the call of the checkpoint by the blindness of the invariant to the stack *)
(* window of the pass (S2N_IMW_ENV_BLIND_INV); the cursors of out come from  *)
(* the kept values (keepo), the position fields, *blocked and the local word *)
(* are carried by the simulation.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imx_ck.ml";;

(* the bridge at the entry of the label lemma for the change_cipher_spec     *)
(* record: the invariant between calls at g1 from the one inside the call,   *)
(* the extra conjunct, the byte in handshake.io and the position             *)
let S2N_IMX_C_BRIDGE_TAC =
  SUBGOAL_THEN
   `s2n_srv_fl_pos conn (tls_g_tr g1) (tls_g_fl g1) (s0:armstate)`
   ASSUME_TAC THENL
   [REWRITE_TAC[s2n_srv_fl_pos; LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ALL_TAC;
      FIRST_ASSUM(fun th -> if concl th = `tls_g_fl g1 = [EvCcs F]` then
                  REWRITE_TAC[th; s2n_srv_fl_nc] else NO_TAC)] THEN
    W(fun (asl,w) ->
      let lt v = snd(find (fun (_,th) ->
        concl th = mk_binop `(<):num->num->bool` v `4294967296`) asl) in
      let vt = MP (SPEC `t0:num` S2N_IMX_VALW32) (lt `t0:num`)
      and vm = MP (SPEC `m0:num` S2N_IMX_VALW32) (lt `m0:num`) in
      let v2 = prove(`val(word 2:int32) = 2`,
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV) in
      let fld k v = snd(find (fun (_,th) ->
        concl th = mk_eq(
          vsubst [mk_small_numeral k,`k:num`]
            `read (memory :> bytes32 (word_add conn (word k))) s0`, v)) asl) in
      REWRITE_TAC[fld 2060 `word 2:int32`; fld 2028 `word t0:int32`;
                  fld 2032 `word m0:int32`; vt; vm; v2] THEN
      FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_srv_io_state conn (tls_g_fl g1) (tls_g_hb g1) (s0:armstate)`
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_srv_io_state; NOT_CONS_NIL; CONS_11;
                    distinctness "tls_ev"];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_g_fl g1 = [EvCcs F] ==> s2n_srv_io_ccs conn (s0:armstate)`
    ASSUME_TAC THENL [DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
    `pkv:num->int64->num option`; `ka:int64`; `kl:num`; `mds:num->int64`;
    `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
    `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C option`;
    `kv:num->int64->kex_obj option`; imwP; `cfg:tls_cfg`; `conn:int64`;
    `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`; `io:int64`;
    `iol:num`; `inpf:num->byte list`; `outpf:num->byte list`;
    `live:H->(int64#num)list`; `h1:H`; `g1:tls_ghost`; `s0:armstate`]
    S2N_IMX_SINV_DRV) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* the blindness of the invariant between calls at the entry *)
let S2N_IMX_BLIND_TAC =
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_INV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`g1:tls_ghost`;
           "h",`h1:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_inv")];;

(* the start: the facts of the invariant inside a call, the configuration,  *)
(* the table lookups, the kept values of out, the bridge and the blindness  *)
let S2N_IMX_L848C_PRE_TAC =
  S2N_IMW_LAB_START_TAC THEN S2N_IMX_SFACTS_TAC THEN S2N_IMX_SCONFIG_TAC THEN
  ABBREV_TAC `cfgp:int64 = read (memory :> bytes64 (word_add conn (word 8)))
                           s0` THEN
  S2N_IMX_SGOT_CLOCK_TAC THEN S2N_IMW_CLOCK_TAC THEN S2N_IMW_APART_TAC THEN
  S2N_IMX_BOUNDS_TAC THEN S2N_IMX_NAME_TAC THEN S2N_IMX_MODE_TAC THEN
  S2N_IMX_KEEPO_TAC THEN S2N_IMX_MEAS_TAC THEN S2N_IMX_C_BRIDGE_TAC THEN
  S2N_IMX_BLIND_TAC;;

let s2n_imx_l848c_l928_il =
  s2n_imw_ilist S2N_IMW_L928 ["P",imwP; "e",`EvCcs F`; "ct",`20`];;

(* the call of the checkpoint, the three instructions that follow it (the   *)
(* record type is not 22), the invariant at offset 928 and the label lemma  *)
let S2N_IMX_L848C_TAC =
  S2N_IMX_L848C_PRE_TAC THEN S2N_IMX_STEPS_TAC THEN S2N_IMX_CKPT_TAC THEN
  ARM_STEPS_TAC ex (19--21) THEN S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s21:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s21:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMX_MEAS_END_TAC `s21:armstate` THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L928) s2n_imx_l848c_l928_il 22;;

let S2N_IMW_L848C = prove(S2N_IMW_L848C_STMT, S2N_IMX_L848C_TAC);;
