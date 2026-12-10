(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The "KEM state kept" variants (KEPT) of the statements of                 *)
(* s2n_server_key_share_send(conn, out) in the image                         *)
(* (s2n_server_key_share_send_spec.ml, which describes the function, and its *)
(* variants _fl and _live).                                                  *)
(*                                                                           *)
(* The frame of the statements contains the key of the hybrid curve of the   *)
(* server (8 bytes at conn + 760, s2n_kss_hpe_pkey) and the shared secret of *)
(* the KEM parameters of the client (the blob of 24 bytes at conn + 832),    *)
(* which a KEM group writes. For an ECDHE curve the function writes neither, *)
(* but the postcondition of the ECDHE case does not say so: a caller that    *)
(* has them zero at the entry (the ServerHello of the handshake, which wipes *)
(* the key shares afterwards) could not conclude that they are zero or       *)
(* freeable after the call. The KEPT variants are the statements with two    *)
(* more conjuncts in the ECDHE case (the case of a curve that is not a       *)
(* HelloRetryRequest, whether the call succeeds or fails): the 8 bytes at    *)
(* conn + 760 are zero (they are zero at the entry, by the precondition) and *)
(* the 24 bytes at conn + 832 are those at the entry, the new variable ss0   *)
(* (the last of the statement; the precondition has them as the ghost for a  *)
(* connection that is not NULL). Nothing else changes: the other variables,  *)
(* the hypotheses, the other conjuncts and the frame are those of the        *)
(* statement, which is built from it by s2n_kssk_add_kept below.             *)
(*                                                                           *)
(* The ECDHE case is proved once (the CORE statement: that of the FL variant *)
(* with the facts that select the case among its hypotheses, in              *)
(* s2n_server_key_share_send_kept_proof.ml); each variant follows from its   *)
(* committed theorem for the other cases (at the level of ensures, by the    *)
(* case split on the ghosts) and from the core for the ECDHE case.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_fl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_live_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_key_share_send"; "s2n_kss_hpe_pkey"; "s2n_ecdhe_server_curve";
   "HELLO_RETRY_MSG"];;

let () = assert (layout "s2n_kss_hpe_pkey" = 760);;

(* ------------------------------------------------------------------------- *)
(* The statement with the ghost ss0 (the last variable) for the 24 bytes at  *)
(* conn + 832 at the entry, the two clauses in the ECDHE case, and the       *)
(* fact of the ghost last in the precondition.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_kssk_add_kept (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 4 || not(is_const c && fst(dest_const c) = "ensures")
  then failwith "s2n_kssk_add_kept: not an ensures statement" else
  let ss0 = `ss0:num` in
  if mem ss0 vs then failwith "s2n_kssk_add_kept: ss0 is a variable" else
  let sp,pb = dest_abs(el 1 args) in
  let fact = vsubst [sp,`s:armstate`]
    `~(conn:int64 = word 0)
     ==> read (memory :> bytes(word_add conn (word 832),24)) s = ss0` in
  let pre' = mk_abs(sp,mk_conj(pb,fact)) in
  let sq,qb = dest_abs(el 2 args) in
  let c1 = vsubst [sq,`s:armstate`]
    `read (memory :> bytes64(word_add conn (word s2n_kss_hpe_pkey))) s =
     word 0`
  and c2 = vsubst [sq,`s:armstate`]
    `read (memory :> bytes(word_add conn (word 832),24)) s = ss0` in
  let ecdhe = `~(curve:int64 = word 0)` in
  let n = ref 0 in
  let rec walk tm =
    match tm with
      Comb(Comb(Comb(Const("COND",_),cnd),th),el') when cnd = ecdhe ->
        incr n;
        let h,rest = dest_conj th in
        mk_cond(cnd,mk_conj(h,mk_conj(c1,mk_conj(c2,rest))),walk el')
    | Comb(l,r) -> let l' = walk l in mk_comb(l',walk r)
    | Abs(v,b) -> mk_abs(v,walk b)
    | _ -> tm in
  let qb' = walk qb in
  if !n <> 1 then failwith "s2n_kssk_add_kept: unexpected postcondition" else
  list_mk_forall(vs @ [ss0],
    mk_imp(hyp,list_mk_comb(c,[el 0 args; pre'; mk_abs(sq,qb'); el 3 args])));;

let S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_kssk_add_kept
   S2N_SERVER_KEY_SHARE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_kssk_add_kept
   S2N_SERVER_KEY_SHARE_SEND_FL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_SERVER_KEY_SHARE_SEND_LIVE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 =
  s2n_kssk_add_kept
   S2N_SERVER_KEY_SHARE_SEND_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The core: the FL variant with the clauses, for a connection and a stuffer *)
(* that are not NULL, a curve (the group of the server is not a KEM group)   *)
(* and a message that is not a HelloRetryRequest: the five facts that select *)
(* the ECDHE case are added to its hypotheses.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_kssk_core (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let extra =
   [`~(conn:int64 = word 0)`; `~(out:int64 = word 0)`;
    `~(curve:int64 = word 0)`; `kg:int64 = word 0`;
    `~(s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
        (val(mn:int32)) = HELLO_RETRY_MSG)`] in
  list_mk_forall(vs,mk_imp(list_mk_conj(conjuncts hyp @ extra),ens));;

let S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 =
  s2n_kssk_core
   S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let s2n_kssk_check name t =
  if frees t <> [] then failwith ("s2n_kssk_check: " ^ name);;

let () = s2n_kssk_check "KEPT"
 S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let () = s2n_kssk_check "FL_KEPT"
 S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let () = s2n_kssk_check "LIVE_KEPT"
 S2N_SERVER_KEY_SHARE_SEND_LIVE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let () = s2n_kssk_check "ECDHE_KEPT"
 S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_SERVER_KEY_SHARE_SEND_LIVE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_LIVE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
  S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
