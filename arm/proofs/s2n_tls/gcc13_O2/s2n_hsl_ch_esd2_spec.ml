(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_HSL_CH_ESD2: the lemma S2N_HSL_CH_ESD of s2n_hsl_ch_ghosts_spec.ml    *)
(* (the thirteen hypotheses of the discharge of the contract of              *)
(* s2n_establish_session and its predicate P, at the entry state of the      *)
(* handler of the ClientHello, for the witnesses of the domain-name map of   *)
(* the configuration that it introduces) with three more facts about those   *)
(* witnesses as the last conjuncts of the conclusion:                        *)
(*  - every key that the map finds has a value of 32 bytes,                  *)
(*    (!k. mfound k ==> LENGTH (mval k) = 32);                               *)
(*  - each of the four pointers of such a value is NULL or the default       *)
(*    certificate of its own type,                                           *)
(*    (!k t. mfound k /\ t < 4 ==>                                          *)
(*     S2N_CHV2_MAPPTR (mval k) t = word 0 \/                                *)
(*     S2N_CHV2_MAPPTR (mval k) t = dc t);                                   *)
(*  - each of the pointers of the connection to the matches of the server    *)
(*    name (fem, fwm) is NULL or the default certificate of its type,        *)
(*    (!t. t < 4 ==> (fem t = word 0 \/ fem t = dc t) /\                     *)
(*     (fwm t = word 0 \/ fwm t = dc t)).                                    *)
(* They are conjuncts of the antecedent of s2n_client_hello_recv (the        *)
(* groups B09 and B20 of s2n_hsl_ch_ghosts_spec.ml) at the witnesses that    *)
(* S2N_HSL_CH_CHR_ANTPRE gives; the lemma ESD does not say them because its  *)
(* conclusion only has the hypotheses of the discharge. The lemma is proved  *)
(* in s2n_hsl_ch_esd2_proof.ml; here it is assumed.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;

(* the three facts, in the order of the list above *)
let s2n_hsl_ch_esd2_len = last(conjuncts s2n_hsl_ch_mapg);;
let s2n_hsl_ch_esd2_ptr = s2n_hsl_ch_ca 56;;
let s2n_hsl_ch_esd2_fem = s2n_hsl_ch_ca 55;;
let s2n_hsl_ch_esd2_extra =
  [s2n_hsl_ch_esd2_len; s2n_hsl_ch_esd2_ptr; s2n_hsl_ch_esd2_fem];;

let S2N_HSL_CH_ESD2_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj [s2n_hsl_ch_inv_app; list_mk_conj s2n_hsl_ch_gh;
                          list_mk_conj s2n_hsl_ch_es_gh],
       list_mk_exists(s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars,
         list_mk_conj (s2n_hsl_ch_esd_hyps_sub @ [s2n_hsl_ch_esd_p_s] @
                       s2n_hsl_ch_esd2_extra))));;

let S2N_HSL_CH_ESD2 =
  let th = assume_spec S2N_HSL_CH_ESD2_STMT in fun () -> th;;
