(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv(conn, extension) meets the generalized contract *)
(* of the recv callbacks of s2n_extension_recv_gen_spec.ml with the verdict  *)
(* of the library on each share: the instance of                             *)
(* s2n_client_key_share_recv_gen_kv_spec.ml (read it, and                    *)
(* s2n_client_key_share_recv_gen_spec.ml, for the description of the         *)
(* instance, the connection that has no client share, the library's data and *)
(* the second region, the outcomes) for the theorem of the function of       *)
(* s2n_client_key_share_recv_hvc_spec.ml, with the changes of that           *)
(* statement (read its header): the parameters ptv, ssz and V, the           *)
(* contracts of AWS-LC of s2n_lib_vc_hvc_spec.ml at 3072 bytes of stack      *)
(* (hypotheses in addition to the generic ones, which the hybrid groups      *)
(* use), the facts about the curves of the ECC preferences (the NID is one   *)
(* of the four, ssz of it is the share size, and the verdict V of an entry   *)
(* is the library's for the curve of its code), and in the outcome of        *)
(* success the verdicts vc of the library on the entries are the verdicts V  *)
(* of the model: vc = MAP (\(g,k). V g k) ks, so that the curve kept is      *)
(* s2n_key_share_curve of the entries with these verdicts; and when the      *)
(* policy has no hybrid group (nk = 0) the bytes of the blobs of the         *)
(* client's KEM group parameters (784 to 855) and of its KEM key slot (864   *)
(* to 871) are those of the entry (the relation R of the contract says it).  *)
(* The statement is built from that of the gen kv spec by s2n_hvcg_modify    *)
(* below, and the theorem is proved from that of the function                *)
(* (S2N_CLIENT_KEY_SHARE_RECV_HVC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) *)
(* as the gen kv theorem is from that of the kv spec.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_kv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_hvc_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The construction of the statement from that of the gen kv spec.           *)
(* ------------------------------------------------------------------------- *)

let s2n_hvcg_vc_hyps =
  [`evp_pkey_new_vc_contract pnf ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_set_type_vc_contract stf ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_set1_tls_encodedpoint_vc_contract s1f ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)
     (pt:num->byte list->byte list) (ptv:num->byte list->bool)
     (ssz:num->num)`;
   `evp_pkey_ctx_new_id_vc_contract cnf ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_ctx_init_vc_contract pif ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_ctx_set_ec_paramgen_curve_nid_vc_contract scf ea el ev 3072 ka
     kl (kv:num->int64->kex_obj option) (ko:num->K)`;
   `evp_pkey_paramgen_vc_contract pgf ea el ev 3072 ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`];;

(* the bytes of the blobs and of the key slot are those of the entry *)
let s2n_hvcg_blobs_kept =
 `(nk:num) = 0
  ==> s2n_elp_bytes_gcc13_O2 (c':num) 784 72 =
      s2n_elp_bytes_gcc13_O2 (cc:num) 784 72 /\
      s2n_elp_bytes_gcc13_O2 c' 864 8 = s2n_elp_bytes_gcc13_O2 cc 864 8`;;

let s2n_hvcg_modify (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let ant,con = dest_imp bod in
  let pt = `pt:num->byte list->byte list` in
  let vs' = itlist (fun v acc ->
    if v = pt
    then v :: `ptv:num->byte list->bool` :: `ssz:num->num` ::
         `V:int16->byte list->bool` :: acc
    else v :: acc) vs [] in
  if length vs' <> length vs + 3 then failwith "s2n_hvcg_modify: pt" else
  (* the contracts of AWS-LC of the decoder with the verdict *)
  let cjs = conjuncts ant in
  let cjs' = itlist (fun c acc ->
    if s2n_hvc_is_head "evp_pkey_ctx_free_contract" c
    then c :: (s2n_hvcg_vc_hyps @ acc)
    else c :: acc) cjs [] in
  if length cjs' <> length cjs + 7 then failwith "s2n_hvcg_modify: vc" else
  let ant1 = list_mk_conj cjs' in
  (* the facts about the curves of the preferences and the verdicts *)
  let ant2 = s2n_hvc_replace_once "curves" (fun t ->
    if is_forall t then
      (let v,b = dest_forall t in
       if v = `j:num` && is_imp b && lhand b = `j < nc` &&
          (try lhand(rand b) = `~((cp:num->int64) j = word 0)`
           with Failure _ -> false)
       then Some(mk_conj(t,mk_conj(s2n_hvc_curve_facts,
                                   s2n_hvc_verdict_link)))
       else None)
    else None) ant1 in
  (* the verdicts of the model in the relation of the success *)
  let con1 = s2n_hvc_replace_once "verdicts" (fun t ->
    if is_conj t &&
       (try lhand t = `LENGTH(vk:bool list) = LENGTH(ks:(int16#byte list)list)`
        with Failure _ -> false)
    then Some(mk_conj(lhand t,mk_conj(
           `(vc:bool list) = MAP (\(g:int16,k:byte list).
                                   (V:int16->byte list->bool) g k)
                                 (ks:(int16#byte list)list)`,rand t)))
    else None) con in
  (* the blobs of the client's KEM group parameters are kept when nk = 0 *)
  let con2 = s2n_hvc_replace_once "blobs" (fun t ->
    if is_conj t &&
       (try lhand t = s2n_cksgk_new with Failure _ -> false)
    then Some(mk_conj(lhand t,mk_conj(s2n_hvcg_blobs_kept,rand t)))
    else None) con1 in
  list_mk_forall(vs',mk_imp(ant2,con2));;

let S2N_CLIENT_KEY_SHARE_RECV_GEN_HVC_GCC13_O2_STMT =
  s2n_hvcg_modify S2N_CLIENT_KEY_SHARE_RECV_GEN_KV_GCC13_O2_STMT;;

let () = assert
  (frees S2N_CLIENT_KEY_SHARE_RECV_GEN_HVC_GCC13_O2_STMT = []);;

let S2N_CLIENT_KEY_SHARE_RECV_GEN_HVC_GCC13_O2 =
  assume_spec S2N_CLIENT_KEY_SHARE_RECV_GEN_HVC_GCC13_O2_STMT;;
