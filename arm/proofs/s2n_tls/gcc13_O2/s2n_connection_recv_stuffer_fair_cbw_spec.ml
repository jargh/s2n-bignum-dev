(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The fair variant of the statement of s2n_connection_recv_stuffer          *)
(* (s2n_connection_recv_stuffer_fair_spec.ml: read its header for what the   *)
(* function does and for the fair callback) for a receive callback whose     *)
(* contract is at the stack window cbw: the environments of the drivers      *)
(* give the contract of the callback for a window cbw that is not 256 (cbw   *)
(* at most 120000), and the contract for cbw does not give the one for 256   *)
(* (a contract for a smaller window is the stronger statement), so the       *)
(* statement for the window 256 cannot be used there.                        *)
(*                                                                           *)
(* The statement is that of s2n_connection_recv_stuffer_fair_spec.ml with    *)
(* these changes only: a new variable cbw:num (the last one), the hypothesis *)
(* 256 <= cbw (the first one), the callback contract s2n_recv_contract_of1   *)
(* at the window cbw in place of 256, and the stack window 64 + cbw (the     *)
(* frame of 64 bytes of the function and the window cbw of the callback      *)
(* below it) in place of 320, in the preconditions and in the frame. The     *)
(* statement for cbw = 256 is the committed one. s2n_rfc_variant fr stmt     *)
(* makes such a statement from one with the stack window fr + 256.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_fair_spec.ml";;

(* replace the terms of the list (exact matches, the first one found)        *)

let rec s2n_rfc_rep (pairs:(term*term)list) (t:term) : term =
  match (try Some(assoc t pairs) with Failure _ -> None) with
    Some t' -> t'
  | None ->
     (match t with
        Comb(l,r) -> mk_comb(s2n_rfc_rep pairs l,s2n_rfc_rep pairs r)
      | Abs(v,b) -> mk_abs(v,s2n_rfc_rep pairs b)
      | _ -> t);;

(* the numeral 256 of the callback contract in the hypothesis that the       *)
(* receive callback meets it, as the variable cbw                            *)

let s2n_rfc_contract_cbw (t:term) : term =
  let cbw = `cbw:num` in
  let rec go t =
    match t with
      Comb(l,r) ->
        let h,args = strip_comb t in
        if is_const h && fst(dest_const h) = "s2n_recv_contract_of1" &&
           length args = 16 && el 2 args = `256`
        then list_mk_comb(h,[el 0 args; el 1 args; cbw] @
                            map (fun i -> el i args) (3--15))
        else mk_comb(go l,go r)
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> t in
  go t;;

let s2n_rfc_variant (fr:int) (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let cbw = `cbw:num` in
  let ot = mk_small_numeral(fr + 256) in
  let nw = mk_binop `(+):num->num->num` (mk_small_numeral fr) cbw in
  let sp = `stackpointer:int64` in
  let sub_old = mk_comb(mk_comb(`word_sub:int64->int64->int64`,sp),
                        mk_comb(`word:num->int64`,ot))
  and sub_new = mk_comb(mk_comb(`word_sub:int64->int64->int64`,sp),
                        mk_comb(`word:num->int64`,nw)) in
  let win = s2n_rfc_rep [mk_pair(sub_old,ot),mk_pair(sub_new,nw)] in
  list_mk_forall(vs @ [cbw],
    mk_imp(win(list_mk_conj(`256 <= cbw` ::
                            map s2n_rfc_contract_cbw (conjuncts hyp))),
           win ens));;

let () = ignore(layout "s2n_connection_recv_stuffer");;

let S2N_CONNECTION_RECV_STUFFER_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
  = s2n_rfc_variant 64
      S2N_CONNECTION_RECV_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees
   S2N_CONNECTION_RECV_STUFFER_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_CONNECTION_RECV_STUFFER_FAIR_CBW_..._STMT";;

let S2N_CONNECTION_RECV_STUFFER_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_RECV_STUFFER_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
