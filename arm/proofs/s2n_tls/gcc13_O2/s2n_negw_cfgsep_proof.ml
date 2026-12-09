(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The obligation S2N_NEGW_OBL_CFGSEP of the wrapper s2n_negotiate: the      *)
(* configuration of the connection is apart from the stack window, the       *)
(* connection, the image, the thread-local block and the library region.     *)
(*                                                                           *)
(* The configuration is a live block of the allocator (the invariant between *)
(* calls: s2n_int_heap) other than the connection (the core lemma            *)
(* S2N_NEGW_CFGSEP_CORE of s2n_inv_zone.ml), and the live blocks are apart   *)
(* from the regions that the environment names.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone.ml";;

(* the conjuncts of a theorem that unfolds a definition, those of the part
   with the given head *)
let negw_part defth hd_name th =
  find (negw_has_head hd_name) (CONJUNCTS (REWRITE_RULE[defth] th));;

(* the unfolded facts of the environment, as in S2N_NEGW_GEOM_OF_ENV *)
let negw_unfold_env_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env_hyp" th then
      MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_stack; s2n_srv_env_lib;
                          s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS;
                          ALL; ALL_APPEND] th)
    else NO_TAC) THEN STRIP_TAC;;

(* the connection and its configuration are live blocks (from the invariant
   between calls) *)
let negw_srv_inv_blocks_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_inv" th then
      let heap_th = negw_part s2n_srv_inv "s2n_srv_heap" th in
      let memb = hd(CONJUNCTS(REWRITE_RULE[s2n_srv_heap] heap_th)) in
      let int2 = negw_part s2n_srv_inv "s2n_srv_int2" th in
      let core = negw_part s2n_srv_int2 "s2n_srv_int_core" int2 in
      let ih = negw_part s2n_srv_int_core "s2n_int_heap" core in
      MAP_EVERY ASSUME_TAC [memb; MATCH_MP S2N_INT_HEAP_CONFIG ih]
    else NO_TAC);;

let S2N_NEGW_OBL_CFGSEP_PROVED = prove(S2N_NEGW_OBL_CFGSEP_STMT,
  STRIP_TAC THEN negw_srv_inv_blocks_tac THEN negw_unfold_env_tac THEN
  MATCH_MP_TAC S2N_NEGW_CFGSEP_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
    `sk:num`] THEN
  ASM_REWRITE_TAC[]);;
