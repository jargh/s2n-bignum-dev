(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv(conn, extension) in the image with the verdict  *)
(* of the library: the statement of s2n_client_key_share_recv_kv_spec.ml     *)
(* (read it, and s2n_client_key_share_recv_spec.ml, for the description of   *)
(* the function, its callees and the regions) for the decoder of the points  *)
(* of s2n_client_key_share_parse_ecc_hvc_spec.ml and the contracts of AWS-LC *)
(* of s2n_lib_vc_hvc_spec.ml, with these changes (the statement is built     *)
(* from that of the kv spec by s2n_hvc_modify below).                        *)
(*                                                                           *)
(* (1) The new parameters are ptv, the verdict of the library on a point of  *)
(* a group (of the NID of its curve), ssz, the size of the points of a NID   *)
(* (tls_nid_share_size in the environment), and V, the verdict on a share,   *)
(* the function of the group code and the key_exchange bytes of an entry.    *)
(* (2) The contract of the decoder of the point with the verdict,            *)
(* s2n_ks_parse_point_vc_contract_gcc13_O2, is a hypothesis in addition to   *)
(* the generic one (the latter is used for the hybrid groups).               *)
(* (3) The curves of the ECC preferences (the first nc of the array) are     *)
(* curves that the image has: the NID of each is that of X25519 (948) or of  *)
(* a NIST curve (415, 715, 716) and ssz of its NID is its share size byte,   *)
(* val (csz j) (the equation in this direction: the simulation rewrites with *)
(* the facts, and val (csz j) is the form of the share size elsewhere); and  *)
(* the verdict V of the entries is that of the library for the curve of the  *)
(* entry: for a curve j and a key_exchange k of its share size,              *)
(* ptv (val(cnid j)) k <=> V (cid j) k.                                      *)
(* (4) In the outcome in which the vector of shares is well formed (the last *)
(* branch of the postcondition), the verdicts vc of the library on the       *)
(* entries ks, that the postcondition of the generic statement leaves free   *)
(* (?vc), are the verdicts of the model: vc = MAP (\(g,k). V g k) ks. So the *)
(* client's curve kept is the fold of the entries with the verdicts V.       *)
(* The verdicts vk of the hybrid groups stay free.                           *)
(* (5) When the policy has no hybrid group (nk = 0) the blobs of the         *)
(* client's KEM group parameters and the slot of its KEM key are unchanged:  *)
(* in the outcome of a connection that is not NULL, the existential of the   *)
(* resources has the conjunct nk = 0 ==> cb1 = kb1 /\ cb2 = kb2 /\ cb3 = kb3 *)
(* /\ kce = kce0 (the bytes 784 to 855 and 864 to 871 of the connection).    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_kv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_hvc_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The construction of the statement from that of the kv spec.               *)
(* ------------------------------------------------------------------------- *)

let s2n_hvc_replace_once (name:string) (f:term->term option) (tm:term) =
  let cnt = ref 0 in
  let rec go t =
    match f t with
      Some t' -> incr cnt; t'
    | None ->
        match t with
          Comb(u,v) -> let u' = go u in let v' = go v in mk_comb(u',v')
        | Abs(v,b) -> mk_abs(v,go b)
        | _ -> t in
  let t' = go tm in
  if !cnt <> 1 then failwith ("s2n_hvc_replace_once: " ^ name) else t';;

let s2n_hvc_is_head (n:string) (t:term) =
  try fst(dest_const(fst(strip_comb t))) = n with Failure _ -> false;;

(* the facts about the curves of the ECC preferences and the verdicts: the  *)
(* size of the points in the direction that leaves val (csz j) as it is      *)
let s2n_hvc_curve_facts =
 `!j:num. j < (nc:num)
          ==> (val((cnid:num->int32) j) = 948 \/ val(cnid j) = 415 \/
               val(cnid j) = 715 \/ val(cnid j) = 716) /\
              (ssz:num->num) (val(cnid j)) = val((csz:num->byte) j)`;;

let s2n_hvc_verdict_link =
 `!(j:num) (k:byte list).
    j < (nc:num) /\ LENGTH k = val((csz:num->byte) j)
    ==> ((ptv:num->byte list->bool) (val((cnid:num->int32) j)) k <=>
         (V:int16->byte list->bool) ((cid:num->int16) j) k)`;;

(* the blobs of the client's KEM group parameters and the slot of its KEM   *)
(* key are unchanged when the policy has no hybrid group                     *)
let s2n_hvc_blobs_kept =
 `(nk:num) = 0 ==> (cb1:num) = (kb1:num) /\ (cb2:num) = (kb2:num) /\
                   (cb3:num) = (kb3:num) /\ (kce:int64) = (kce0:int64)`;;

let s2n_hvc_modify (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let ant,con = dest_imp bod in
  (* the new variables, after pt *)
  let pt = `pt:num->byte list->byte list` in
  let vs' = itlist (fun v acc ->
    if v = pt
    then v :: `ptv:num->byte list->bool` :: `ssz:num->num` ::
         `V:int16->byte list->bool` :: acc
    else v :: acc) vs [] in
  if length vs' <> length vs + 3 then failwith "s2n_hvc_modify: pt" else
  (* the contract of the decoder with the verdict, after the generic one *)
  let cjs = conjuncts ant in
  let cjs' = itlist (fun c acc ->
    if s2n_hvc_is_head "s2n_ks_parse_point_contract_gcc13_O2" c
    then c :: rev_itlist (fun a f -> mk_icomb(f,a))
                ((snd(strip_comb c)) @
                 [`ptv:num->byte list->bool`; `ssz:num->num`])
                `s2n_ks_parse_point_vc_contract_gcc13_O2` :: acc
    else c :: acc) cjs [] in
  if length cjs' <> length cjs + 1 then failwith "s2n_hvc_modify: parse" else
  let ant1 = list_mk_conj cjs' in
  (* the facts about the curves of the preferences *)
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
  (* the verdicts of the model in the postcondition *)
  let con1 = s2n_hvc_replace_once "verdicts" (fun t ->
    if is_comb t && is_const(rator t) && fst(dest_const(rator t)) = "?" &&
       is_abs(rand t) &&
       (let vc,b = dest_abs(rand t) in
        vc = `vc:bool list` && is_comb b && is_const(rator b) &&
        fst(dest_const(rator b)) = "?")
    then
      (let vc,b = dest_abs(rand t) in
       let vk,b2 = dest_abs(rand b) in
       let l1,r1 = dest_conj b2 in
       let l2,r2 = dest_conj r1 in
       if l1 = `LENGTH(vc:bool list) = LENGTH(ks:(int16#byte list)list)` &&
          l2 = `LENGTH(vk:bool list) = LENGTH(ks:(int16#byte list)list)`
       then Some(mk_comb(rator t,mk_abs(vc,mk_comb(rator b,mk_abs(vk,
         mk_conj(l1,mk_conj(l2,mk_conj(
           `(vc:bool list) = MAP (\(g:int16,k:byte list).
                                   (V:int16->byte list->bool) g k)
                                 (ks:(int16#byte list)list)`,r2))))))))
       else None)
    else None) con in
  (* the blobs of the client's KEM group parameters in the resources *)
  let con2 = s2n_hvc_replace_once "blobs" (fun t ->
    if is_exists t &&
       (try fst(dest_exists t) = `h':H` with Failure _ -> false)
    then
      (let vs,b = strip_exists t in
       Some(list_mk_exists(vs,list_mk_conj(conjuncts b @
                                          [s2n_hvc_blobs_kept]))))
    else None) con1 in
  list_mk_forall(vs',mk_imp(ant2,con2));;

let S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_hvc_modify
   S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () = assert
  (frees S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   = []);;

let S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees: the contracts replaced by the *)
(* hypotheses of the lemmas that give them (those of the generic version     *)
(* and, for the decoder with the verdict, the seven contracts of AWS-LC of   *)
(* s2n_lib_vc_hvc_spec.ml and that of EVP_PKEY_CTX_free), with 3072 bytes of *)
(* stack.                                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_hvc_recv_contracts =
  s2n_cks_recv_contracts @
  [`s2n_ks_parse_point_vc_contract_gcc13_O2 pc 3120 tga pnf stf s1f cnf pif
     scf pgf cff tlsb ea el ev ka kl (kv:num->int64->kex_obj option)
     (ko:num->K) pt (ptv:num->byte list->bool) (ssz:num->num)`,
   s2n_cks_evp_vc_hyps];;

let S2N_CLIENT_KEY_SHARE_RECV_HVC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 = s2n_cks_replace_hyps
    S2N_CLIENT_KEY_SHARE_RECV_HVC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
    s2n_hvc_recv_contracts;;

let () = assert
  (frees
    S2N_CLIENT_KEY_SHARE_RECV_HVC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   = []);;

let S2N_CLIENT_KEY_SHARE_RECV_HVC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
 S2N_CLIENT_KEY_SHARE_RECV_HVC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
