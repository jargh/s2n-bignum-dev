(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The parts of the proof of the loop of s2n_handshake_message_process (the  *)
(* statement of the label at offset 80,                                      *)
(* S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT): the statements,        *)
(* assumed here and proved in their own files, of the paths of the code.     *)
(*                                                                           *)
(* S2N_MP_LOOP_X_STMT is the statement of the loop with two more conjuncts   *)
(* of the precondition: the room that the copies into handshake.io need      *)
(* (s2n_mp_room: the first message of hb ++ d fits the capacity 17413 that   *)
(* s2n_int_hio guarantees; under ~tls_srv_exit it is a consequence of the    *)
(* statement, as the exit class X10 says) and ~tls_srv_exit (the call does   *)
(* not leave through the escape). Each path is that statement with the       *)
(* conditions of the path as more conjuncts of the precondition; the paths   *)
(* together are all the cases, so that S2N_MP_LOOP_X follows from them by    *)
(* the cases of the conditions (the glue lemma is in the proof file of the   *)
(* function). The paths are those of TLS 1.3 (L13_..., state_machine = 2)    *)
(* and of TLS 1.2 (L12_...: the position is the first one, the entry of the  *)
(* table is the ClientHello of s2n_drv_t12), with the header of the message  *)
(* complete in handshake.io (T1) or not (T2), and in T2 the bytes of `in`    *)
(* not enough for the header (T2a) or enough (T2b).                          *)
(*                                                                           *)
(* The conditions (the OCaml functions c_.. of the state of the              *)
(* precondition, n.. is the negation):                                       *)
(*   sm      state_machine = 2: the tables of TLS 1.3 (nsm: TLS 1.2)         *)
(*   rt23    the record type of the entry of the table at the position is    *)
(*           that of application data (the error at the head; TLS 1.3 only) *)
(*   hi      handshake.io has a complete header: 3 < its write cursor (T1;   *)
(*           nhi: the header is not complete: T2)                            *)
(*   de      `in` has nothing left: d = [] (nde)                             *)
(*   lk      `in` has the bytes that the header lacks, 4 - the write cursor  *)
(*           of handshake.io <= the write cursor of `in` (T2b; nlk: all of   *)
(*           `in` is copied, the header stays incomplete and the call        *)
(*           returns after the wipe of the record: T2a)                      *)
(*   cp      hb ++ d is a complete message (ncp: it is incomplete after the  *)
(*           copies: the record is wiped, the result is 0)                   *)
(*   h0      the type of the message is 0 (HelloRequest: the error)          *)
(*   pass    (TLS 1.3) the checks of the entry of the table against the      *)
(*           message pass: its message type is not 13, its record type is    *)
(*           that of a handshake message, its message type is that of the    *)
(*           message and its writer is not the server (npass: the error)     *)
(*   ch      the type of the message is 1 (ClientHello; nch: the type of the *)
(*           client's Finished with TLS 1.3, the error of the message type   *)
(*           that the entry of the table (the ClientHello) does not have     *)
(*           with TLS 1.2)                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__in__write_cursor"; "TLS_HANDSHAKE";
   "TLS_APPLICATION_DATA"];;

(* ------------------------------------------------------------------------- *)
(* The statement of the loop with the room and ~tls_srv_exit as more         *)
(* conjuncts of the precondition.                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_room = new_definition
 `s2n_mp_room (hb:byte list) (d:byte list) <=>
    4 <= LENGTH (APPEND hb d)
    ==> 4 + tls_num [EL 1 (APPEND hb d); EL 2 (APPEND hb d);
                     EL 3 (APPEND hb d)] <= 17413`;;

let S2N_MP_ADD_PRE (extra:term->term) (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 4 || not(is_const c && fst(dest_const c) = "ensures")
  then failwith "S2N_MP_ADD_PRE: not an ensures statement" else
  let sp,pb = dest_abs(el 1 args) in
  list_mk_forall(vs,
    mk_imp(hyp,list_mk_comb(c,[el 0 args;
                               mk_abs(sp,mk_conj(pb,extra sp));
                               el 2 args; el 3 args])));;

let S2N_MP_EXTRA_PRE (sp:term) : term =
 `s2n_mp_room hb d /\ ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)`;;

let S2N_MP_LOOP_X_STMT =
  S2N_MP_ADD_PRE S2N_MP_EXTRA_PRE
   S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The conditions of the paths, as functions of the state of the             *)
(* precondition (conn, hb and d are variables of the statement).             *)
(* ------------------------------------------------------------------------- *)

let s2n_mpp_rd32 (off:string) (sp:term) : term =
  vsubst [sp,`s:armstate`]
    (parse_term (Printf.sprintf
      "read (memory :> bytes32 (word_add conn (word %s))) (s:armstate)" off));;

let s2n_mpp_entry (sp:term) : term =
  mk_comb(mk_comb(`EL:num->(num)list->num`,
    mk_comb(`val:int32->num`,
            s2n_mpp_rd32 "s2n_connection__handshake__message_number" sp)),
    mk_comb(`tls13_handshake_row_gcc13_O2`,
      mk_comb(`val:int32->num`,
              s2n_mpp_rd32 "s2n_connection__handshake__handshake_type" sp)));;

let c_sm (sp:term) : term =
  mk_eq(s2n_mpp_rd32 "s2n_connection__handshake__state_machine" sp,
        `word 2:int32`);;
let c_nsm (sp:term) : term = mk_neg(c_sm sp);;

let c_rt23 (sp:term) : term =
  mk_eq(mk_comb(`tls13_sm_record_type_gcc13_O2`,s2n_mpp_entry sp),
        `TLS_APPLICATION_DATA:num`);;
let c_nrt23 (sp:term) : term = mk_neg(c_rt23 sp);;

let c_hi (sp:term) : term =
  mk_binop `(<):num->num->bool` `3`
    (mk_comb(`val:int32->num`,
             s2n_mpp_rd32 "s2n_connection__handshake__io__write_cursor" sp));;
let c_nhi (sp:term) : term = mk_neg(c_hi sp);;

let c_de (sp:term) : term = `d:byte list = []`;;
let c_nde (sp:term) : term = mk_neg(c_de sp);;

let c_lk (sp:term) : term =
  mk_binop `(<=):num->num->bool`
    (mk_binop `(-):num->num->num` `4`
      (mk_comb(`val:int32->num`,
               s2n_mpp_rd32 "s2n_connection__handshake__io__write_cursor" sp)))
    (mk_comb(`val:int32->num`,
             s2n_mpp_rd32 "s2n_connection__in__write_cursor" sp));;
let c_nlk (sp:term) : term = mk_neg(c_lk sp);;

let c_cp (sp:term) : term = `tls_hs_complete (APPEND (hb:byte list) d)`;;
let c_ncp (sp:term) : term = mk_neg(c_cp sp);;

let c_h0 (sp:term) : term = `HD (APPEND (hb:byte list) d) = word 0:byte`;;
let c_nh0 (sp:term) : term = mk_neg(c_h0 sp);;

let c_ch (sp:term) : term = `HD (APPEND (hb:byte list) d) = word 1:byte`;;
let c_nch (sp:term) : term = mk_neg(c_ch sp);;

let c_pass (sp:term) : term =
  let e = s2n_mpp_entry sp in
  list_mk_conj
   [mk_neg(mk_eq(mk_comb(`tls13_sm_message_type_gcc13_O2`,e),`13`));
    mk_eq(mk_comb(`tls13_sm_record_type_gcc13_O2`,e),`TLS_HANDSHAKE:num`);
    mk_eq(mk_comb(`word:num->byte`,
                  mk_comb(`tls13_sm_message_type_gcc13_O2`,e)),
          `HD (APPEND (hb:byte list) d)`);
    mk_neg(mk_eq(mk_comb(`tls13_sm_writer_gcc13_O2`,e),`83`))];;
let c_npass (sp:term) : term = mk_neg(c_pass sp);;

let S2N_MP_PART_STMT (conds:(term->term) list) : term =
  S2N_MP_ADD_PRE (fun sp ->
    mk_conj(S2N_MP_EXTRA_PRE sp, list_mk_conj (map (fun c -> c sp) conds)))
    S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The paths of TLS 1.3.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_L13_RT23_STMT = S2N_MP_PART_STMT [c_sm; c_rt23];;
let S2N_MP_L13_T1A_STMT = S2N_MP_PART_STMT [c_sm; c_nrt23; c_hi; c_de];;
let S2N_MP_L13_T1INC_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_hi; c_nde; c_ncp];;
let S2N_MP_L13_T1HR_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_hi; c_nde; c_cp; c_h0];;
let S2N_MP_L13_T1M6F_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_hi; c_nde; c_cp; c_nh0; c_npass];;
let S2N_MP_L13_T1CH_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_hi; c_nde; c_cp; c_nh0; c_pass; c_ch];;
let S2N_MP_L13_T1FN_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_hi; c_nde; c_cp; c_nh0; c_pass; c_nch];;
let S2N_MP_L13_T2A0_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_nhi; c_nlk; c_de];;
let S2N_MP_L13_T2A1_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_nhi; c_nlk; c_nde];;
let S2N_MP_L13_T2BINC_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_nhi; c_lk; c_ncp];;
let S2N_MP_L13_T2BHR_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_nhi; c_lk; c_cp; c_h0];;
let S2N_MP_L13_T2BM6F_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_nhi; c_lk; c_cp; c_nh0; c_npass];;
let S2N_MP_L13_T2BCH_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_nhi; c_lk; c_cp; c_nh0; c_pass; c_ch];;
let S2N_MP_L13_T2BFN_STMT =
  S2N_MP_PART_STMT [c_sm; c_nrt23; c_nhi; c_lk; c_cp; c_nh0; c_pass; c_nch];;

(* ------------------------------------------------------------------------- *)
(* The paths of TLS 1.2 (the state machine is not 2: the position of the     *)
(* invariant is the first one, handshake type 0 and message number 0, and   *)
(* s2n_drv_t12 gives the entry of the tables: record type 22, message type   *)
(* 1, written by the client; its handler is that of the ClientHello).        *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_L12_T1A_STMT = S2N_MP_PART_STMT [c_nsm; c_hi; c_de];;
let S2N_MP_L12_T1INC_STMT = S2N_MP_PART_STMT [c_nsm; c_hi; c_nde; c_ncp];;
let S2N_MP_L12_T1HR_STMT =
  S2N_MP_PART_STMT [c_nsm; c_hi; c_nde; c_cp; c_h0];;
let S2N_MP_L12_T1CH_STMT =
  S2N_MP_PART_STMT [c_nsm; c_hi; c_nde; c_cp; c_nh0; c_ch];;
let S2N_MP_L12_T1X_STMT =
  S2N_MP_PART_STMT [c_nsm; c_hi; c_nde; c_cp; c_nh0; c_nch];;
let S2N_MP_L12_T2A0_STMT = S2N_MP_PART_STMT [c_nsm; c_nhi; c_nlk; c_de];;
let S2N_MP_L12_T2A1_STMT = S2N_MP_PART_STMT [c_nsm; c_nhi; c_nlk; c_nde];;
let S2N_MP_L12_T2BINC_STMT = S2N_MP_PART_STMT [c_nsm; c_nhi; c_lk; c_ncp];;
let S2N_MP_L12_T2BHR_STMT =
  S2N_MP_PART_STMT [c_nsm; c_nhi; c_lk; c_cp; c_h0];;
let S2N_MP_L12_T2BCH_STMT =
  S2N_MP_PART_STMT [c_nsm; c_nhi; c_lk; c_cp; c_nh0; c_ch];;
let S2N_MP_L12_T2BX_STMT =
  S2N_MP_PART_STMT [c_nsm; c_nhi; c_lk; c_cp; c_nh0; c_nch];;

(* ------------------------------------------------------------------------- *)
(* The invariant inside the function (s2n_drv_inv_mid) is blind to the stack *)
(* window of the call and to the thread-local block: the prologue writes     *)
(* only its stack frame, and the invariant at the label of the loop is that  *)
(* of the entry (as S2N_MP_SENDBLIND of s2n_mp_sendblind_spec.ml, for the    *)
(* invariant with the message in flight). Used by the proof of the statement *)
(* of the entry from that of the loop.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_MIDBLIND_STMT =
 `!pc imp hs12 sm12 sk w cbw stackpointer tlsb ea el ev ka kl conn blocked io
   iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
   (heap_repr:H->armstate->bool) live alloc free (h:H) mdr (mo:num->K) mds H
   HL aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads SEAL OPEN kv
   (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz (sko:num->N) SIGN dps
   xv (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q) tl tt P cfg g hb d
   s.
    s2n_srv_env_hyp pc imp sk w cbw stackpointer tlsb ea el ev ka kl conn
      blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
      regions align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv
      ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
      dps xv xo dhv dho rko ro tl tt /\
    heap_repr h s /\
    s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
      cfg conn recvf sendf rctx sctx io iol inpf outpf live h g hb d s /\
    s2n_srv_pos_ok conn s
    ==> s2n_hsl_blind
          (\s'. s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                  cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                  live h g hb d s' /\
                s2n_srv_pos_ok conn s')
          [word_sub stackpointer (word(sk + w)),sk + w;
           tlsb,libs2n_tls_size] s`;;

(* ------------------------------------------------------------------------- *)
(* The statements are closed and have no invented type variables.            *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_parts_stmts =
 ["LOOP_X",S2N_MP_LOOP_X_STMT; "MIDBLIND",S2N_MP_MIDBLIND_STMT;
  "L13_RT23",S2N_MP_L13_RT23_STMT; "L13_T1A",S2N_MP_L13_T1A_STMT;
  "L13_T1INC",S2N_MP_L13_T1INC_STMT; "L13_T1HR",S2N_MP_L13_T1HR_STMT;
  "L13_T1M6F",S2N_MP_L13_T1M6F_STMT; "L13_T1CH",S2N_MP_L13_T1CH_STMT;
  "L13_T1FN",S2N_MP_L13_T1FN_STMT; "L13_T2A0",S2N_MP_L13_T2A0_STMT;
  "L13_T2A1",S2N_MP_L13_T2A1_STMT; "L13_T2BINC",S2N_MP_L13_T2BINC_STMT;
  "L13_T2BHR",S2N_MP_L13_T2BHR_STMT; "L13_T2BM6F",S2N_MP_L13_T2BM6F_STMT;
  "L13_T2BCH",S2N_MP_L13_T2BCH_STMT; "L13_T2BFN",S2N_MP_L13_T2BFN_STMT;
  "L12_T1A",S2N_MP_L12_T1A_STMT; "L12_T1INC",S2N_MP_L12_T1INC_STMT;
  "L12_T1HR",S2N_MP_L12_T1HR_STMT; "L12_T1CH",S2N_MP_L12_T1CH_STMT;
  "L12_T1X",S2N_MP_L12_T1X_STMT; "L12_T2A0",S2N_MP_L12_T2A0_STMT;
  "L12_T2A1",S2N_MP_L12_T2A1_STMT; "L12_T2BINC",S2N_MP_L12_T2BINC_STMT;
  "L12_T2BHR",S2N_MP_L12_T2BHR_STMT; "L12_T2BCH",S2N_MP_L12_T2BCH_STMT;
  "L12_T2BX",S2N_MP_L12_T2BX_STMT];;

let () =
  List.iter (fun (n,t) ->
    if frees t <> [] then failwith ("s2n_mp_parts_spec: " ^ n ^ " has frees");
    let tvs = map dest_vartype (type_vars_in_term t) in
    if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
    then failwith ("s2n_mp_parts_spec: " ^ n ^ " has invented type variables"))
  s2n_mp_parts_stmts;;

let S2N_MP_LOOP_X = assume_spec S2N_MP_LOOP_X_STMT;;
let S2N_MP_MIDBLIND = assume_spec S2N_MP_MIDBLIND_STMT;;

let S2N_MP_L13_RT23 = assume_spec S2N_MP_L13_RT23_STMT;;
let S2N_MP_L13_T1A = assume_spec S2N_MP_L13_T1A_STMT;;
let S2N_MP_L13_T1INC = assume_spec S2N_MP_L13_T1INC_STMT;;
let S2N_MP_L13_T1HR = assume_spec S2N_MP_L13_T1HR_STMT;;
let S2N_MP_L13_T1M6F = assume_spec S2N_MP_L13_T1M6F_STMT;;
let S2N_MP_L13_T1CH = assume_spec S2N_MP_L13_T1CH_STMT;;
let S2N_MP_L13_T1FN = assume_spec S2N_MP_L13_T1FN_STMT;;
let S2N_MP_L13_T2A0 = assume_spec S2N_MP_L13_T2A0_STMT;;
let S2N_MP_L13_T2A1 = assume_spec S2N_MP_L13_T2A1_STMT;;
let S2N_MP_L13_T2BINC = assume_spec S2N_MP_L13_T2BINC_STMT;;
let S2N_MP_L13_T2BHR = assume_spec S2N_MP_L13_T2BHR_STMT;;
let S2N_MP_L13_T2BM6F = assume_spec S2N_MP_L13_T2BM6F_STMT;;
let S2N_MP_L13_T2BCH = assume_spec S2N_MP_L13_T2BCH_STMT;;
let S2N_MP_L13_T2BFN = assume_spec S2N_MP_L13_T2BFN_STMT;;
let S2N_MP_L12_T1A = assume_spec S2N_MP_L12_T1A_STMT;;
let S2N_MP_L12_T1INC = assume_spec S2N_MP_L12_T1INC_STMT;;
let S2N_MP_L12_T1HR = assume_spec S2N_MP_L12_T1HR_STMT;;
let S2N_MP_L12_T1CH = assume_spec S2N_MP_L12_T1CH_STMT;;
let S2N_MP_L12_T1X = assume_spec S2N_MP_L12_T1X_STMT;;
let S2N_MP_L12_T2A0 = assume_spec S2N_MP_L12_T2A0_STMT;;
let S2N_MP_L12_T2A1 = assume_spec S2N_MP_L12_T2A1_STMT;;
let S2N_MP_L12_T2BINC = assume_spec S2N_MP_L12_T2BINC_STMT;;
let S2N_MP_L12_T2BHR = assume_spec S2N_MP_L12_T2BHR_STMT;;
let S2N_MP_L12_T2BCH = assume_spec S2N_MP_L12_T2BCH_STMT;;
let S2N_MP_L12_T2BX = assume_spec S2N_MP_L12_T2BX_STMT;;
