(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE LOOP OF s2n_negotiate_impl: what its proof assumes, and the           *)
(* statements of the end of the table (the tail from the middle of the loop  *)
(* body) that it needs (the proofs are in s2n_negotiate_impl_tailx_proof.ml  *)
(* and s2n_negotiate_impl_loop_proof.ml).                                    *)
(*                                                                           *)
(* The loop statement (S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2_STMT) is proved by   *)
(* induction on the measure bound n: at the loop body (offset 84) the test   *)
(* of the end of the table of handshakes decides between                     *)
(*  - the end (the entry is APPLICATION_DATA, the handshake is complete):    *)
(*    the branch of offset 124 goes to the middle of the tail (offset 336,   *)
(*    S2N_IMR_TAIL336X: the tail from there, with the escape of the exit     *)
(*    classes);                                                              *)
(*  - an entry that this side writes: the write pass                         *)
(*    (S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2, assumed: a207's);                  *)
(*  - an entry that the peer writes: the read pass (S2N_IMR_READ).           *)
(* Each pass ends at the loop body again with a smaller measure (the        *)
(* induction hypothesis), at the end of the loop (offset 328: the tail,      *)
(* S2N_IMR_TAILX, with the escape of the exit classes) or in a terminal      *)
(* outcome, and the postcondition of the loop for the ghost state at the     *)
(* start follows from that for the ghost state after the pass, which is a    *)
(* continuation of it (tls_cont).                                            *)
(*                                                                           *)
(* The pure fact assumed here (a finite check over the positions of the      *)
(* two rows of the table of the state machine of TLS 1.3, like S2N_ENT_SEND  *)
(* and S2N_ENT_READS): when a message of the server is in flight, the entry  *)
(* of the table at the position of the connection is one that the server     *)
(* writes.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_tail_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The passes as assumed callees of the loop (the read pass and the tail     *)
(* are proved in their own files, which rebind these names).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_READ = assume_spec S2N_IMR_READ_STMT;;
let S2N_IMR_TAIL = assume_spec S2N_IMR_TAIL_STMT;;

(* ------------------------------------------------------------------------- *)
(* The tail from the middle of the loop body: the branch of offset 124       *)
(* (the entry of the table is the end of the messages) goes to offset 336,   *)
(* after the instructions that load the message number (X1, sign extended)   *)
(* and shift the handshake type (X6: 128 bytes per type) of the tail. The    *)
(* statement is that of the tail (with the premises of S2N_IMR_TAIL_STMT)    *)
(* with those two registers in place of the bit of the result of             *)
(* s2n_handshake_is_complete and the unshifted type.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_TAIL336_STMT =
  let st = S2N_IMR_TAIL_STMT in
  let (vs,body) = strip_forall st in
  let (hyp,conc) = dest_imp body in
  let (ens,args) = strip_comb conc in
  match args with
    [arm_t;pre;post;frame] ->
      let (sv,pb) = dest_abs pre in
      let f = s2n_imr_fit vs in
      let pc328 = f `read PC s = word(pc + s2n_negotiate_impl + 328)` in
      let pc336 = f `read PC s = word(pc + s2n_negotiate_impl + 336)` in
      let x6 = f `read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                   (word s2n_connection__handshake__handshake_type))) s)` in
      let x6' = f `read X6 s = word_shl (word_zx(read (memory :> bytes32
                    (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s))
                   7` in
      let bit0 = f `bit 0 (read X0 s)` in
      let x1 = f `read X1 s = word_sx(read (memory :> bytes32 (word_add conn
                   (word s2n_connection__handshake__message_number))) s)` in
      let cs = conjuncts pb in
      let cs' = map (fun c ->
        if c = pc328 then pc336 else if c = x6 then x6' else
        if c = bit0 then x1 else c) cs in
      if cs' = cs then failwith "S2N_IMR_TAIL336_STMT" else
      list_mk_forall(vs,mk_imp(hyp,list_mk_comb(ens,
        [arm_t;mk_abs(sv,list_mk_conj cs');post;frame])))
  | _ -> failwith "S2N_IMR_TAIL336_STMT";;

let () = s2n_imr_check_stmt "S2N_IMR_TAIL336_STMT" S2N_IMR_TAIL336_STMT;;

let S2N_IMR_TAIL336 = assume_spec S2N_IMR_TAIL336_STMT;;

(* ------------------------------------------------------------------------- *)
(* The tails with the escape of the exit classes: the statements of the tail *)
(* of the design (at offset 328, and at offset 336 from the middle of the    *)
(* loop body) without the premises of the tails above (the bytes sent are    *)
(* the bytes written: the invariant of the head gives it; the exit classes:  *)
(* the escape disjunct in the postcondition).                                *)
(* ------------------------------------------------------------------------- *)

let s2n_imr_add_escape (st:term) : term =
  let (vs,body) = strip_forall st in
  let (hyp,conc) = dest_imp body in
  let (ens,args) = strip_comb conc in
  match args with
    [arm_t;pre;post;frame] ->
      let uf = s2n_imr_fit vs
        `s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s` in
      let es = s2n_imr_fit vs
        `s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s` in
      let post' = s2n_imr_replace uf (mk_disj(es,uf)) post in
      if post' = post then failwith "s2n_imr_add_escape" else
      list_mk_forall(vs,mk_imp(hyp,list_mk_comb(ens,
        [arm_t;pre;post';frame])))
  | _ -> failwith "s2n_imr_add_escape";;

let S2N_IMR_TAILX_STMT =
  s2n_imr_add_escape S2N_NEGOTIATE_IMPL_TAIL_GCC13_O2_STMT;;

let S2N_IMR_TAIL336X_STMT =
  let st = S2N_IMR_TAIL336_STMT in
  (* the committed tail with the pc, X6 and X1 of the middle of the loop *)
  let (vs,body) = strip_forall st in
  let (hyp,conc) = dest_imp body in
  let (ens,args) = strip_comb conc in
  match args with
    [arm_t;pre;post;frame] ->
      let (sv,pb) = dest_abs pre in
      let prem1 = s2n_imr_fit vs `tls_g_S g = tls_g_wire P g` in
      let prem2 = s2n_imr_fit vs
        `~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)` in
      let cs = filter (fun c -> c <> prem1 && c <> prem2) (conjuncts pb) in
      if length cs <> length (conjuncts pb) - 2 then
        failwith "S2N_IMR_TAIL336X_STMT" else
      s2n_imr_add_escape
        (list_mk_forall(vs,mk_imp(hyp,list_mk_comb(ens,
          [arm_t;mk_abs(sv,list_mk_conj cs);post;frame]))))
  | _ -> failwith "S2N_IMR_TAIL336X_STMT";;

let () = List.iter (fun (n,t) -> s2n_imr_check_stmt n t)
  ["S2N_IMR_TAILX_STMT",S2N_IMR_TAILX_STMT;
   "S2N_IMR_TAIL336X_STMT",S2N_IMR_TAIL336X_STMT];;

let S2N_IMR_TAILX = assume_spec S2N_IMR_TAILX_STMT;;
let S2N_IMR_TAIL336X = assume_spec S2N_IMR_TAIL336X_STMT;;

(* ------------------------------------------------------------------------- *)
(* The pure fact about the position of a message in flight.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_FLIGHT_SENDER_STMT =
 `!P cfg (g:tls_ghost) (t:num) (mn:num).
    tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ ~(tls_g_fl g = []) /\
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn (tls_g_tr g) /\
    s2n_rel_progress 2 t (mn + 1) (APPEND (tls_g_tr g) (tls_g_fl g))
    ==> tls13_sm_writer_gcc13_O2
          (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83`;;

let () = if frees S2N_IMR_FLIGHT_SENDER_STMT <> []
         then failwith "S2N_IMR_FLIGHT_SENDER_STMT: free variables";;

let S2N_IMR_FLIGHT_SENDER = assume_spec S2N_IMR_FLIGHT_SENDER_STMT;;
