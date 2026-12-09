(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The fair variants of the statements of the SEND chain: the send-side copy *)
(* of fair_variant of s2n_io_fair.ml (which makes the fair variants of the   *)
(* statements of the receive chain), with the window of the callback as a    *)
(* parameter.                                                                *)
(*                                                                           *)
(* The committed statements of s2n_connection_send_stuffer and of the        *)
(* functions that call it (s2n_flush, s2n_iow_flush, ...) take the           *)
(* committed contract of the send callback                                   *)
(* s2n_connection_send_stuffer_send_contract_gcc13_O2 f 256 .. outp intr.    *)
(* It has three defects for the handshake driver, all of the kind that       *)
(* s2n_io_fair.ml describes:                                                 *)
(*                                                                           *)
(*  - it says nothing of the other decoder of the region of the callbacks,   *)
(*    inp (the bytes that the receive callback has still to deliver): after  *)
(*    a send the tie inp(read (memory :> bytes(io,iol)) s) = tls_g_inp g of  *)
(*    the invariant of the drivers cannot be re-established;                 *)
(*  - it has no fair clause: with a callback that is fair (it sends a byte   *)
(*    or fails with an errno other than EAGAIN when it is asked for some)    *)
(*    a blocked send (the code S2N_ERR_IO_BLOCKED, errno 11) is possible     *)
(*    for the statement, but the outcome "blocked on write" of the drivers   *)
(*    needs ~fair_w;                                                         *)
(*  - it fixes the stack of the callback at 256 bytes, whereas the           *)
(*    environment of the drivers has the contract for cbw bytes (cbw at most *)
(*    120000), and the contract for cbw does not imply the one for 256.      *)
(*                                                                           *)
(* The window n of the callback is a parameter of the fair statements, with  *)
(* the hypothesis 48 <= n as the first conjunct of the antecedent: the other *)
(* callee of s2n_connection_send_stuffer, s2n_stuffer_skip_read, writes the  *)
(* 48 bytes below the frame of that function (its own frame of 32 bytes and  *)
(* the 16 of s2n_blob_validate), which the stack region of the statement     *)
(* (the frame and n more bytes) must cover: for n < 48 the statements would  *)
(* be false (the stores lie outside the region). The environment of the      *)
(* drivers has cbw >= 256.                                                   *)
(*                                                                           *)
(* s2n_sfv_variant stmt is the statement with three more variables, in this  *)
(* order, the last: inp:num->byte list, fair:bool and n:num (the window of   *)
(* the callback), the hypothesis that the committed contract holds replaced  *)
(* by s2n_send_contract_of1 fair f n .. inp outp intr (the weak contract of  *)
(* s2n_io_fair.ml if fair is false, the fair one, a single ensures, if it is *)
(* true), the stack window of the statement (its frame of fr bytes and the   *)
(* 256 of the callback: ow = fr + 256 bytes) as fr + n, in the preconditions *)
(* and in the frame, the hypothesis 48 <= n first in the antecedent, and two *)
(* more things in the postcondition: the conjunct that the call leaves inp   *)
(* of the region as it was (inp(read (memory :> bytes(io,iol)) s) = inp st,  *)
(* on every path), and what export adds to the outcome of a failed callback  *)
(* (export fair inp qb: a function of the new variables and of the body qb   *)
(* of the postcondition).                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_fair.ml";;

(* replace the terms of the list (exact matches, the first one found)        *)

let rec s2n_sfv_rep (pairs:(term*term)list) (t:term) : term =
  match (try Some(assoc t pairs) with Failure _ -> None) with
    Some t' -> t'
  | None ->
     (match t with
        Comb(l,r) -> mk_comb(s2n_sfv_rep pairs l,s2n_sfv_rep pairs r)
      | Abs(v,b) -> mk_abs(v,s2n_sfv_rep pairs b)
      | _ -> t);;

(* the committed callback contract (14 arguments: f, 256, pc, tga, tlsb, ea, *)
(* el, ev, eloc, ctx, io, iol, outp, intr) as s2n_send_contract_of1 fair f n *)
(* pc tga tlsb ea el ev eloc ctx io iol inp outp intr                        *)

let s2n_sfv_hyp (fair:term) (inp:term) (n:term) (tm:term) : term =
  let plain = `s2n_connection_send_stuffer_send_contract_gcc13_O2` in
  let sel = mk_comb(`s2n_send_contract_of1`,fair) in
  let rec go t =
    match t with
      Comb(l,r) ->
        let h,args = strip_comb t in
        if h = plain && length args = 14 then
          list_mk_comb(sel,
            [el 0 args; n; el 2 args; el 3 args; el 4 args; el 5 args;
             el 6 args; el 7 args; el 8 args; el 9 args; el 10 args;
             el 11 args; inp; el 12 args; el 13 args])
        else mk_comb(go l,go r)
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> t in
  go tm;;

let s2n_sfv_variant (fr:int) (export:term->term->term->term) (stmt:term)
    : term =
  let vs,bod = strip_forall stmt in
  let inp = variant (vs @ variables stmt) `inp:num->byte list` in
  let fair = variant (inp :: vs @ variables stmt) `fair:bool` in
  let n = variant (fair :: inp :: vs @ variables stmt) `n:num` in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 4 || not(is_const c && fst(dest_const c) = "ensures")
  then failwith "s2n_sfv_variant: not an ensures statement" else
  let ow = fr + 256 in
  let ot = mk_small_numeral ow in
  let nw = mk_binop `(+):num->num->num` (mk_small_numeral fr) n in
  let sp = `stackpointer:int64` in
  let sub_old = mk_comb(mk_comb(`word_sub:int64->int64->int64`,sp),
                        mk_comb(`word:num->int64`,ot))
  and sub_new = mk_comb(mk_comb(`word_sub:int64->int64->int64`,sp),
                        mk_comb(`word:num->int64`,nw)) in
  let bnd_old = mk_comb(mk_comb(`(<=):num->num->bool`,ot),
                        mk_comb(`val:int64->num`,sp))
  and bnd_new = mk_comb(mk_comb(`(<=):num->num->bool`,nw),
                        mk_comb(`val:int64->num`,sp)) in
  let win = s2n_sfv_rep
    [mk_pair(sub_old,ot),mk_pair(sub_new,nw); bnd_old,bnd_new] in
  let sq,qb = dest_abs(el 2 args) in
  let kept = vsubst [sq,`s:armstate`; inp,`inp:num->byte list`]
   `(inp:num->byte list)(read (memory :> bytes(io:int64,iol:num)) s) =
    inp(st:num)` in
  list_mk_forall(vs @ [inp; fair; n],
    mk_imp(mk_conj(mk_comb(mk_comb(`(<=):num->num->bool`,`48`),n),
                   win (s2n_sfv_hyp fair inp n hyp)),
           list_mk_comb(c,[win (el 0 args); win (el 1 args);
                           mk_abs(sq,mk_conj(win (export fair inp qb),kept));
                           win (el 3 args)])));;
