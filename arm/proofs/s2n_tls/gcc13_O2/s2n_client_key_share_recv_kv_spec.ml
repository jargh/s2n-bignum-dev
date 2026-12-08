(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv(conn, extension) in the image, with the exact   *)
(* value of the client's key and the fields that it keeps when a share is    *)
(* kept: the statement of s2n_client_key_share_recv_spec.ml (read it for the *)
(* description of the function, the contracts of its callees and the         *)
(* regions) with two additions to the outcome in which the vector of shares  *)
(* is well formed (the last branch of the postcondition, inside the part for *)
(* the entries ks that the function reads). The committed statement follows  *)
(* from this one by dropping them; the new statement is built from the       *)
(* committed one by inserting them (s2n_kskv_insert), and s2n_kskv_drop      *)
(* gives the committed one back from it.                                     *)
(*                                                                           *)
(* (1) After r = [], a conjunct about the client's ECC parameters (the curve *)
(* at s2n_ks_client_curve and the key of AWS-LC at s2n_ks_client_key) of a   *)
(* connection that has no client share yet (the curve cc0 and the key ce0    *)
(* that it enters with are NULL, as when a ClientHello is processed for the  *)
(* first time or after a HelloRetryRequest that kept no share; for other     *)
(* states the conjunct says nothing, since an old key is no key of the       *)
(* shares of this hello). With cc the curve kept (the let-bound value of the *)
(* statement, as a function of the entries ks and the verdicts of the        *)
(* library) and m' the contents of AWS-LC's region at the end:               *)
(*  - if no curve was kept (cc is NULL), the key of the client is NULL;      *)
(*  - otherwise the key is not NULL, and there are a curve j of the server's *)
(*    preferences (j < nc, with pointer cp j, code cid j and libcrypto nid   *)
(*    cnid j) and a share of the hello with that code and the key_exchange   *)
(*    bytes k (MEM (cid j,k) ks) such that cc is the curve cp j and the key  *)
(*    is the public key of the group val(cnid j) for the point k in AWS-LC's *)
(*    region: kv m' key = SOME(Kex_pkey(Evp_pkey_public (val(cnid j))        *)
(*    (pt (val(cnid j)) k))), where pt is the (parameter) function that      *)
(*    gives the public key of a group for the bytes of a point.              *)
(* So the key that the client's ECC parameters hold after the call is the    *)
(* key of exactly the share that the function kept: the share of the curve   *)
(* that the RFC 8446, 4.2.8 selection (the server's most preferred recorded  *)
(* curve with an accepted share) chooses. The proof tracks the value through *)
(* the loop over the entries: the parse of the share gives the value of the  *)
(* new key (the contract s2n_ks_parse_point_contract_gcc13_O2), the old key  *)
(* is freed, and no other call changes the value of an object that is live.  *)
(*                                                                           *)
(* (2) In the outcome in which a share is kept (the curve kept or the hybrid *)
(* group kept is not NULL) and the result is 0, the handshake type, the     *)
(* state machine and the early data state of the connection have the values  *)
(* that they had at the entry (htype, sm, eds): the function writes them     *)
(* only when no share is kept (the HelloRetryRequest), so they are in its    *)
(* frame but not changed on this path.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ks_client_key"; "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__early_data_state"];;

(* ------------------------------------------------------------------------- *)
(* The conjunct, and the construction of the statement from the committed    *)
(* one: s2n_kskv_insert puts the conjunct after r = [] (once), s2n_kskv_drop *)
(* takes it out again.                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_kskv_clause =
 `(cc0:int64) = word 0 /\ (ce0:int64) = word 0
  ==> ((cc:int64) = word 0
       ==> read (memory :> bytes64(word_add (conn:int64)
                  (word s2n_ks_client_key))) (s:armstate) = word 0) /\
      (~(cc = word 0)
       ==> ~(read (memory :> bytes64(word_add conn
                   (word s2n_ks_client_key))) s = word 0) /\
           ?j k. j < (nc:num) /\ cc = (cp:num->int64) j /\
                 MEM ((cid:num->int16) j,k) (ks:(int16#byte list)list) /\
                 ?m'. read (memory :> bytes((ka:int64),(kl:num))) s = m' /\
                      (kv:num->int64->kex_obj option) m'
                       (read (memory :> bytes64(word_add conn
                         (word s2n_ks_client_key))) s) =
                      SOME(Kex_pkey(Evp_pkey_public
                                     (val((cnid:num->int32) j))
                                     ((pt:num->byte list->byte list)
                                       (val(cnid j)) k))))`;;

let s2n_kskv_rnil = `(r:byte list) = []`;;

(* The outcome in which a share is kept (the curve or the hybrid group kept *)
(* is not NULL): the result 0, and the fields that the function writes only *)
(* when no share is kept have their values at the entry                     *)
let s2n_kskv_kept =
 `~(FST(kst:int64#int64#int64) = word 0) \/ ~((cc:int64) = word 0)`;;

let s2n_kskv_ok = `read X0 (s:armstate) = (word 0:int64)`;;

let s2n_kskv_keep3 =
 `read (memory :> bytes32(word_add (conn:int64)
          (word s2n_connection__handshake__handshake_type))) (s:armstate) =
  (htype:int32) /\
  read (memory :> bytes32(word_add conn
          (word s2n_connection__handshake__state_machine))) s = (sm:int32) /\
  read (memory :> bytes32(word_add conn
          (word s2n_connection__early_data_state))) s = (eds:int32)`;;

let s2n_kskv_modify fr fc stmt =
  let vs,bod = strip_forall stmt in
  let ant,con = dest_imp bod in
  let ens,args = strip_comb con in
  let cnt = ref 0 and cnt2 = ref 0 in
  let rec go tm =
    match tm with
      Comb(Comb(Const("/\\",_) as c,l),rest) when l = s2n_kskv_rnil ->
        incr cnt; fr c l rest go
    | Comb(Comb(Comb(Const("COND",_) as cd,c),a),b) when c = s2n_kskv_kept ->
        incr cnt2; mk_comb(mk_comb(mk_comb(cd,c),fc a),go b)
    | Comb(u,v) -> mk_comb(go u,go v)
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> tm in
  let post' = go (el 2 args) in
  if !cnt <> 1 || !cnt2 <> 1 then failwith "s2n_kskv_modify: sites" else
  list_mk_forall(vs,
    mk_imp(ant,list_mk_comb(ens,[el 0 args; el 1 args; post'; el 3 args])));;

let s2n_kskv_insert clause =
  s2n_kskv_modify
   (fun c l rest go ->
      mk_comb(mk_comb(c,l),mk_comb(mk_comb(c,clause),go rest)))
   (fun a -> if a = s2n_kskv_ok then mk_conj(a,s2n_kskv_keep3)
             else failwith "s2n_kskv_insert: kept branch");;

let s2n_kskv_drop =
  s2n_kskv_modify
   (fun c l rest go ->
      let cl,rest' = dest_conj rest in
      if cl <> s2n_kskv_clause then failwith "s2n_kskv_drop: no clause" else
      mk_comb(mk_comb(c,l),go rest'))
   (fun a ->
      let a1,a2 = dest_conj a in
      if a1 = s2n_kskv_ok && a2 = s2n_kskv_keep3 then a1
      else failwith "s2n_kskv_drop: kept branch");;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_kskv_insert s2n_kskv_clause
   S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () = assert
  (frees S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   = [] &&
   aconv (s2n_kskv_drop
    S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT)
    S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT);;

let S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees, as in the committed spec.     *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_KV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 = s2n_cks_replace_hyps
    S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
    s2n_cks_recv_contracts;;

let () = assert
  (s2n_cks_nhyps
    S2N_CLIENT_KEY_SHARE_RECV_KV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   = s2n_cks_nhyps
    S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT + 7);;

let S2N_CLIENT_KEY_SHARE_RECV_KV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
 S2N_CLIENT_KEY_SHARE_RECV_KV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
