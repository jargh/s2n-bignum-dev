(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv(conn, extension) meets the generalized contract *)
(* of the recv callbacks of s2n_extension_recv_gen_spec.ml with the exact    *)
(* value of the client's key and the fields kept when a share is kept: the   *)
(* instance of s2n_client_key_share_recv_gen_spec.ml (read it for the        *)
(* description of the instance, the connection that has no client share, the *)
(* library's data and the second region, the outcomes) with three additions  *)
(* to the outcome of success. The statement is built from that of           *)
(* s2n_client_key_share_recv_gen_spec.ml by them, and that statement follows *)
(* from this one (the new relation of the keys implies the old one, and the  *)
(* other additions are more conjuncts).                                      *)
(*                                                                           *)
(* (1) The relation of the keys, s2n_cksg_keys_gcc13_O2, is replaced by      *)
(* s2n_cksgk_keys_gcc13_O2 below. It has the old relation and, for the       *)
(* shares ks that the data l hold (the decoder s2n_get_key_shares_gcc13_O2:  *)
(* a vector that is not well formed is an error outcome) and a connection    *)
(* whose client curve cc0 at the entry is NULL (its client key is NULL in    *)
(* every state of the instance), the conjunct of                             *)
(* s2n_client_key_share_recv_kv_spec.ml for the final contents c' of the     *)
(* connection (read as 64-bit fields at s2n_ks_client_curve and              *)
(* s2n_ks_client_key) and the final contents m' of AWS-LC's region:          *)
(*  - if the client's curve at the end is NULL, so is its key;               *)
(*  - otherwise the key is not NULL, and there are a curve j of the server's *)
(*    preferences (j < nc, with pointer cp j, code cid j and libcrypto nid   *)
(*    cnid j) and a share of the hello with that code and the key_exchange   *)
(*    bytes k (MEM (cid j,k) ks) such that the curve is cp j and the key is  *)
(*    the object of AWS-LC's region that is the public key of the group      *)
(*    val(cnid j) for the point k: kv m' key = SOME(Kex_pkey(Evp_pkey_       *)
(*    public (val(cnid j)) (pt (val(cnid j)) k))).                           *)
(* (2) When a share is kept (the curve or the hybrid group kept is not       *)
(* NULL), the handshake type, the state machine and the early data state of  *)
(* the final connection are those of the entry (s2n_cksgk_keep3_gcc13_O2):   *)
(* the function writes them only when no share is kept, where the            *)
(* HelloRetryRequest clause s2n_cksg_hrr_gcc13_O2 applies.                   *)
(* (3) For a retried handshake (a protocol version above 33, 0x21, and the  *)
(* HelloRetryRequest bit of the handshake type), the success outcomes have   *)
(* exactly one share: LENGTH ks = 1 (RFC 8446, 4.2.8: after a                *)
(* HelloRetryRequest the client sends a single share).                       *)
(* The failure outcomes of the contract are as before. The proof uses the    *)
(* theorem of s2n_client_key_share_recv_kv_spec.ml as the function's         *)
(* theorem.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_kv_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ks_client_curve"; "s2n_ks_client_key"];;

(* ------------------------------------------------------------------------- *)
(* The relation of the keys, with the exact value of the client's key.       *)
(* ------------------------------------------------------------------------- *)

let s2n_cksgk_keys_gcc13_O2 = new_definition
 `s2n_cksgk_keys_gcc13_O2 (kv:num->int64->kex_obj option) (ko:num->K)
    (pt:num->byte list->byte list) (nc:num) (cp:num->int64)
    (cid:num->int16) (cnid:num->int32) (cc0:int64) (l:byte list) (m:num)
    (c':num) (m':num) <=>
    s2n_cksg_keys_gcc13_O2 kv ko m c' m' /\
    (!ks r.
       s2n_get_key_shares_gcc13_O2 l = SOME(ks,r)
       ==> (cc0 = word 0
            ==> ((word(s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_curve 8)
                  :int64) = word 0
                 ==> (word(s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_key 8)
                       :int64) = word 0) /\
                (~((word(s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_curve 8)
                     :int64) = word 0)
                 ==> ~((word(s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_key 8)
                         :int64) = word 0) /\
                     ?j k. j < nc /\
                           (word(s2n_elp_bytes_gcc13_O2 c'
                                  s2n_ks_client_curve 8):int64) = cp j /\
                           MEM (cid j,k) ks /\
                           kv m'
                            (word(s2n_elp_bytes_gcc13_O2 c'
                                   s2n_ks_client_key 8)) =
                           SOME(Kex_pkey(Evp_pkey_public (val(cnid j))
                                          (pt (val(cnid j)) k))))))`;;

(* ------------------------------------------------------------------------- *)
(* The fields that the function keeps when a share is kept (its handshake    *)
(* type, state machine and early data state: the function writes them only   *)
(* when no share is kept).                                                   *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__early_data_state"];;

let s2n_cksgk_keep3_gcc13_O2 = new_definition
 `s2n_cksgk_keep3_gcc13_O2 (c':num) (htype:int32) (sm:int32) (eds:int32) <=>
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__handshake__handshake_type 4 =
    val htype /\
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__handshake__state_machine 4 =
    val sm /\
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__early_data_state 4 = val eds`;;

(* ------------------------------------------------------------------------- *)
(* The statement: that of s2n_client_key_share_recv_gen_spec.ml with the     *)
(* relation of the keys replaced (once, in the relation of the success) and  *)
(* the fields kept when a share is kept added after the HelloRetryRequest    *)
(* clause.                                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_cksgk_old = `s2n_cksg_keys_gcc13_O2 (kv:num->int64->kex_obj option)
                       (ko:num->K) (m:num) (c':num) (m':num)`;;

let s2n_cksgk_new = `s2n_cksgk_keys_gcc13_O2 (kv:num->int64->kex_obj option)
                       (ko:num->K) (pt:num->byte list->byte list) (nc:num)
                       (cp:num->int64) (cid:num->int16) (cnid:num->int32)
                       (cc0:int64) (l:byte list) (m:num) (c':num) (m':num)`;;

let s2n_cksgk_old2 =
 `FST(kst:int64#int64#int64) = word 0 /\ (cur:int64) = word 0
  ==> s2n_cksg_hrr_gcc13_O2 (c':num) (htype:int32) (eds:int32)`;;

let s2n_cksgk_new2 =
 `(FST(kst:int64#int64#int64) = word 0 /\ (cur:int64) = word 0
   ==> s2n_cksg_hrr_gcc13_O2 (c':num) (htype:int32) (eds:int32)) /\
  (~(FST kst = word 0 /\ cur = word 0)
   ==> s2n_cksgk_keep3_gcc13_O2 c' htype (sm:int32) eds) /\
  (33 < val(s2n_connection_protocol_version_gcc13_O2 (actual:byte)
             (mode:int32) (cv:byte) (sv:byte)) /\ bit 4 htype
   ==> LENGTH(ks:(int16#byte list)list) = 1)`;;

let s2n_cksgk_replace told tnew tm =
  let cnt = ref 0 in
  let rec go t =
    if t = told then (incr cnt; tnew) else
    match t with
      Comb(u,v) -> mk_comb(go u,go v)
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> t in
  let t' = go tm in
  if !cnt <> 1 then failwith "s2n_cksgk_replace: not found once" else t';;

let S2N_CLIENT_KEY_SHARE_RECV_GEN_KV_GCC13_O2_STMT =
  s2n_cksgk_replace s2n_cksgk_old2 s2n_cksgk_new2
   (s2n_cksgk_replace s2n_cksgk_old s2n_cksgk_new
     S2N_CLIENT_KEY_SHARE_RECV_GEN_GCC13_O2_STMT);;

let () = assert
  (frees S2N_CLIENT_KEY_SHARE_RECV_GEN_KV_GCC13_O2_STMT = [] &&
   aconv (s2n_cksgk_replace s2n_cksgk_new s2n_cksgk_old
           (s2n_cksgk_replace s2n_cksgk_new2 s2n_cksgk_old2
             S2N_CLIENT_KEY_SHARE_RECV_GEN_KV_GCC13_O2_STMT))
         S2N_CLIENT_KEY_SHARE_RECV_GEN_GCC13_O2_STMT);;

let S2N_CLIENT_KEY_SHARE_RECV_GEN_KV_GCC13_O2 =
  assume_spec S2N_CLIENT_KEY_SHARE_RECV_GEN_KV_GCC13_O2_STMT;;
