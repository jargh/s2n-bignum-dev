(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send(conn, out) meets the generalized contract of    *)
(* the send callbacks of s2n_extension_send_gen_spec.ml for an ECDHE curve   *)
(* (the statement S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2 of            *)
(* s2n_server_key_share_send_gen_spec.ml, whose description this repeats)    *)
(* with the KEM state of the connection kept: the KEPT variant of the        *)
(* statement.                                                                *)
(*                                                                           *)
(* The postcondition Q of the committed statement does not constrain the     *)
(* kex_params after the call. For a connection whose hybrid curve has no key *)
(* (the 8 bytes at conn + 760 are zero, which the precondition P of the      *)
(* committed statement has) and whose shared secret of the KEM parameters of *)
(* the client (the blob of 24 bytes at conn + 832) is zero, the function     *)
(* writes neither for an ECDHE curve (s2n_server_key_share_send_kept_        *)
(* spec.ml): the precondition s2n_kssg_kex_kept_gcc13_O2 below is P with the *)
(* 24 bytes zero, and the postcondition s2n_kssg_kept_gcc13_O2 says that     *)
(* the 8 bytes and the 24 bytes are zero. It follows that P implies Q (the   *)
(* kex_params of the ServerHello that the function leaves can be wiped by    *)
(* wipe_all_keyshares of the secrets update with nothing to free), and a     *)
(* list of extensions whose callbacks keep the kex_params can keep Q after   *)
(* the key_share callback.                                                   *)
(*                                                                           *)
(* Nothing else changes: the variables, the hypotheses and the data are      *)
(* those of the committed statement, which the statement here is built from  *)
(* (s2n_kssg_add_kept below). It rests on the theorem of                     *)
(* s2n_server_key_share_send_kept_spec.ml.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_kept_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__kex_params"; "s2n_connection__kex_params_size";
   "s2n_kss_hpe_pkey"];;

let s2n_kssg_kex_kept_gcc13_O2 = new_definition
 `s2n_kssg_kex_kept_gcc13_O2 (conn:int64) (curve:int64) (ccurve:int64)
    (cpkey:int64) (skem:int64) (ckg:int64) (ckem:int64) (cpkdata:int64)
    (cpksz:int32) (hcurve:int64) (kx:num) <=>
   s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey skem ckg ckem cpkdata cpksz
    hcurve kx /\
   !s. read (memory :> bytes(word_add conn (word s2n_connection__kex_params),
                             s2n_connection__kex_params_size)) s = kx
       ==> read (memory :> bytes(word_add conn (word 832),24)) s = 0`;;

let s2n_kssg_kept_gcc13_O2 = new_definition
 `s2n_kssg_kept_gcc13_O2 (conn:int64) (kx:num) <=>
   !s. read (memory :> bytes(word_add conn (word s2n_connection__kex_params),
                             s2n_connection__kex_params_size)) s = kx
       ==> read (memory :> bytes64(word_add conn
                  (word s2n_kss_hpe_pkey))) s = word 0 /\
           read (memory :> bytes(word_add conn (word 832),24)) s = 0`;;

(* ------------------------------------------------------------------------- *)
(* The statement: that of the ECDHE curve, with P and Q replaced.            *)
(* ------------------------------------------------------------------------- *)

let s2n_kssg_add_kept (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 26 ||
     not(is_const c &&
         fst(dest_const c) = "s2n_extension_send_send_gcontract_gcc13_O2")
  then failwith "s2n_kssg_add_kept: not a send gcontract" else
  let p = el 22 args and q = el 23 args in
  let pc,pargs = strip_comb p in
  if not(is_const pc && fst(dest_const pc) = "s2n_kssg_kex_gcc13_O2") ||
     q <> `\x:num. T`
  then failwith "s2n_kssg_add_kept: unexpected P or Q" else
  let conn = el 0 pargs in
  let p' = list_mk_comb(`s2n_kssg_kex_kept_gcc13_O2`,pargs)
  and q' = mk_comb(`s2n_kssg_kept_gcc13_O2`,conn) in
  let args' = map (fun (i,t) ->
                    if i = 22 then p' else if i = 23 then q' else t)
                  (zip (0--25) args) in
  list_mk_forall(vs,mk_imp(hyp,list_mk_comb(c,args')));;

let S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_KEPT_GCC13_O2_STMT =
  s2n_kssg_add_kept S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2_STMT;;

let () =
  if frees S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_KEPT_GCC13_O2_STMT <> []
  then failwith "S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_KEPT_GCC13_O2_STMT";;

let S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_KEPT_GCC13_O2 =
  assume_spec S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_KEPT_GCC13_O2_STMT;;
