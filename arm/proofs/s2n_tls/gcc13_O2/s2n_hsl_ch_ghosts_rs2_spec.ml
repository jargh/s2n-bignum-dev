(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The ghost extraction of the handler of the ClientHello for the variant    *)
(* RS2 of the K/T summaries (s2n_chv2_kt_rs2_spec.ml): the statements of     *)
(* s2n_hsl_ch_ghosts_spec.ml that mention the relation R of the receive      *)
(* callbacks of the extensions, with R := S2N_KT_RS2 .. P (the summary of    *)
(* the key share callback with the verdicts of the model, one more parameter *)
(* P:tls_prims) in place of S2N_KT_RS. The other summaries (E, mb, mw',      *)
(* merr, wo, wl) are those of s2n_chv2_kt_spec.ml.                           *)
(*                                                                           *)
(* WHAT CHANGES. Only the conjunct 79 of the antecedent of the chain         *)
(* statement mentions R: 11 of its 46 leaves (the callbacks, CB). So the     *)
(* statements that change are the callback lemma (S2N_HSL_CH_CB_RS2), the    *)
(* assembled antecedent of the chain (S2N_HSL_CH_CHR_ANTPRE_RS2), and the    *)
(* discharge of the contract of s2n_establish_session at the entry state    *)
(* (S2N_HSL_CH_ESD_RS2, and S2N_HSL_CH_ESD2_RS2 with the three facts about   *)
(* the map witnesses of S2N_HSL_CH_ESD2): their hypothesis 10 is the whole   *)
(* of A79 at the stack pointer of the call. Unchanged, with the same         *)
(* statements and proofs: the groups B01 to B26, B79, B79P and EA01 to       *)
(* EA13, S2N_HSL_CH_MAPEX, S2N_HSL_CH_DHX, S2N_HSL_CH_ES_ANTPRE, the         *)
(* predicate P of the discharge and the hypotheses 1 to 9, 11 to 13 of it    *)
(* (the guards below fail the load if that is not so). The statements are    *)
(* assumed here (the callback lemma stays assumed: it is the K/T lemma of    *)
(* the instance); the others are proved in s2n_hsl_ch_ghosts_rs2_proof.ml.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_esd2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_rs2_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The ghost substitution with R := S2N_KT_RS2 .. P.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_rs2_term =
  `S2N_KT_RS2 (mdr:num->int64->num->byte list->bool) (d:num->byte list)
     (val (ecnt:byte)) (ecv:num->int64) (eids:num->int16)
     (cvsz:num->byte) (cvnid:num->int32)
     (kv:num->int64->kex_obj option) (pt:tls_ptf) (P:tls_prims)`;;

let s2n_hsl_ch_raw_sub2_rs2 =
  map (fun (n,ov) ->
         if ov = `R:num->num->num->num->num->bool`
         then (s2n_hsl_ch_rs2_term,ov) else (n,ov))
      s2n_hsl_ch_raw_sub2;;

let s2n_hsl_ch_sub_rs2 =
  let raw = map (fun (n,ov) -> (s2n_hsl_ch_pf n,ov))
              (s2n_hsl_ch_raw_sub @ s2n_hsl_ch_raw_sub2_rs2) in
  map (fun (n,ov) -> (s2n_hsl_ch_expand raw n,ov)) raw;;

let s2n_hsl_ch_ca79_rs2 =
  s2n_hsl_ch_beta
    (vsubst s2n_hsl_ch_sub_rs2 (el 78 s2n_hsl_ch_chr_ant_conjs));;
let s2n_hsl_ch_a79_leaves_rs2 = s2n_hsl_ch_leaves s2n_hsl_ch_ca79_rs2;;
let s2n_hsl_ch_cb_leaves_rs2 =
  map (fun i -> el i s2n_hsl_ch_a79_leaves_rs2) s2n_hsl_ch_cb_idx;;

(* the conjuncts of the antecedent other than the 79th do not mention R *)
let () =
  if exists (fun i ->
       i <> 79 &&
       not(aconv (s2n_hsl_ch_beta (vsubst s2n_hsl_ch_sub_rs2
                                    (el (i-1) s2n_hsl_ch_chr_ant_conjs)))
                 (s2n_hsl_ch_ca i)))
       (s2n_hsl_ch_upto 1 79) ||
     exists (fun i ->
       not(aconv (s2n_hsl_ch_beta (vsubst s2n_hsl_ch_sub_rs2
                                    (el (i-1) s2n_hsl_ch_chr_pre_conjs)))
                 (s2n_hsl_ch_cp i)))
       (s2n_hsl_ch_upto 1 102)
  then failwith "s2n_hsl_ch_ghosts_rs2: a conjunct other than A79 changed";;

(* the leaves of A79 that are not those of the callbacks are unchanged *)
let () =
  if length s2n_hsl_ch_a79_leaves_rs2 <> length s2n_hsl_ch_a79_leaves ||
     exists (fun i ->
       not(mem i s2n_hsl_ch_cb_idx) &&
       not(aconv (el i s2n_hsl_ch_a79_leaves_rs2)
                 (el i s2n_hsl_ch_a79_leaves)))
       (s2n_hsl_ch_upto 0 (length s2n_hsl_ch_a79_leaves - 1))
  then failwith "s2n_hsl_ch_ghosts_rs2: a leaf of A79 other than a callback";;

(* ------------------------------------------------------------------------- *)
(* The statements.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_CB_RS2_STMT =
  s2n_hsl_ch_mk_lemma []
   [list_mk_exists(s2n_hsl_ch_chosen, list_mk_conj s2n_hsl_ch_cb_leaves_rs2)];;

(* the whole antecedent and precondition of the chain at the entry *)
let s2n_hsl_ch_asm_concl_rs2 =
  map s2n_hsl_ch_ca (filter (fun i -> i <> 69 && i <> 79)
                            (s2n_hsl_ch_upto 1 79)) @
  s2n_hsl_ch_a79_leaves_rs2 @ s2n_hsl_ch_a69 @
  map s2n_hsl_ch_cp (filter (fun i -> i <> 10 && i <> 58)
                            (s2n_hsl_ch_upto 9 102)) @
  s2n_hsl_ch_p10 @ s2n_hsl_ch_p58_all;;

let S2N_HSL_CH_CHR_ANTPRE_RS2_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj s2n_hsl_ch_hyps_base,
       list_mk_exists(s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars,
                      list_mk_conj s2n_hsl_ch_asm_concl_rs2)));;

(* the discharge of s2n_establish_session: the hypotheses with R := RS2 *)
let s2n_hsl_ch_esd_sub_rs2 =
  s2n_hsl_ch_sub_rs2 @
  snd(chop_list (length s2n_hsl_ch_sub) s2n_hsl_ch_esd_sub);;

let s2n_hsl_ch_esd_hyps_sub_rs2 =
  map (fun c -> s2n_hsl_ch_beta (vsubst s2n_hsl_ch_esd_sub_rs2 c))
      s2n_hsl_ch_esd_hyps;;

(* the predicate P and all the hypotheses but the 10th are unchanged *)
let () =
  let p' = s2n_hsl_ch_beta
             (vsubst s2n_hsl_ch_esd_sub_rs2
                (inst [s2n_hsl_ch_ko_ty,`:K`] s2n_esgd_p_tm)) in
  if not(aconv p' s2n_hsl_ch_esd_p_tm) ||
     exists (fun i ->
       i <> 9 && not(aconv (el i s2n_hsl_ch_esd_hyps_sub_rs2)
                           (el i s2n_hsl_ch_esd_hyps_sub)))
       (s2n_hsl_ch_upto 0 (length s2n_hsl_ch_esd_hyps - 1))
  then failwith "s2n_hsl_ch_ghosts_rs2: the discharge changed outside A79";;

let S2N_HSL_CH_ESD_RS2_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj [s2n_hsl_ch_inv_app; list_mk_conj s2n_hsl_ch_gh;
                          list_mk_conj s2n_hsl_ch_es_gh],
       list_mk_exists(s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars,
         list_mk_conj (s2n_hsl_ch_esd_hyps_sub_rs2 @
                       [s2n_hsl_ch_esd_p_s]))));;

let S2N_HSL_CH_ESD2_RS2_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj [s2n_hsl_ch_inv_app; list_mk_conj s2n_hsl_ch_gh;
                          list_mk_conj s2n_hsl_ch_es_gh],
       list_mk_exists(s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars,
         list_mk_conj (s2n_hsl_ch_esd_hyps_sub_rs2 @
                       [s2n_hsl_ch_esd_p_s] @ s2n_hsl_ch_esd2_extra))));;

(* ------------------------------------------------------------------------- *)
(* The lemmas, assumed here.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_CB_RS2 =
  let th = assume_spec S2N_HSL_CH_CB_RS2_STMT in fun () -> th;;
let S2N_HSL_CH_CHR_ANTPRE_RS2 =
  let th = assume_spec S2N_HSL_CH_CHR_ANTPRE_RS2_STMT in fun () -> th;;
let S2N_HSL_CH_ESD_RS2 =
  let th = assume_spec S2N_HSL_CH_ESD_RS2_STMT in fun () -> th;;
let S2N_HSL_CH_ESD2_RS2 =
  let th = assume_spec S2N_HSL_CH_ESD2_RS2_STMT in fun () -> th;;
