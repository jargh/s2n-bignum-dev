(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PREMISES OF THE PIECE T21 OF s2n_handshake_read_io (assumed).         *)
(*                                                                           *)
(* The alert record (type 21) is in `in`; at the offset 488 the code calls   *)
(* s2n_process_alert_fragment(conn) and, if it succeeds, s2n_record_wipe     *)
(* (conn), and returns the result of the wipe; if the call fails it returns  *)
(* -1 (the code of the error is set by the callee).                          *)
(*                                                                           *)
(*  - S2N_RT21_PRE: the invariant of the state of s2n_rio_rdok gives what    *)
(*    the statement of the callee needs of the connection (the alert_in      *)
(*    stuffer is the view of the 2 bytes alert_in_data: the invariant has it *)
(*    for header_in only, reported), the GOT slots of memmove and memset,    *)
(*    the QUIC, session cache and alert behavior settings of the             *)
(*    configuration (s2n_cfg_ok), and that an established protocol version   *)
(*    means that the real ServerHello is in the trace (reported).            *)
(*  - S2N_RT21_PRE_WIPE: the same for s2n_record_wipe.                       *)
(*  - S2N_RT21_CFGOK: the failed outcomes of the call (the four errors and   *)
(*    the fatal alert) end as the failed outcome of the read, which keeps    *)
(*    s2n_cfg_ok and the block of the configuration (D3 of D1b-xii): the     *)
(*    call writes five regions of the connection, the stack window and the   *)
(*    thread-local block, and none of them is read by s2n_cfg_ok.            *)
(*  - S2N_RT21_CLOSE: an alert record with the description 0 (close_notify)  *)
(*    is an exit class of the bytes read (the class X13 of the abstract      *)
(*    machine, which the owner of the exit classes defines): the callee      *)
(*    returns 0 for it and sets the read side of the connection closed, a    *)
(*    state that no statement describes.                                     *)
(*  - S2N_RIO_ALERT_HEAD: after an alert that the wire accepts (type 21,     *)
(*    user_canceled after the ServerHello) the callee and the wipe leave the *)
(*    head invariant at the ghost state g1 of the record read: the memory    *)
(*    differs from that of the state at the label (the invariant inside the  *)
(*    call, s2n_rio_rdok) only in the regions that the two calls write       *)
(*    (s2n_rio_ah_w), with the contents that their statements give          *)
(*    (s2n_rio_ah_after); the abstract part of the invariant at g1, the      *)
(*    reads of g with the bytes sent equal to the wire (as at the label)     *)
(*    and the heap are premises (the proof of the piece has them). Proved    *)
(*    in s2n_rio_t21_head_proof.ml from the blindness of the memory part K   *)
(*    of the invariant to these regions (S2N_RT21_KBLIND).                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_alert_fragment_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_wipe_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__config"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__session_id_len";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type";
   "s2n_connection__in"; "s2n_connection__in__blob__size";
   "s2n_connection__in__read_cursor"; "s2n_connection__in__write_cursor";
   "s2n_connection__alert_in"; "s2n_connection__alert_in_data";
   "s2n_connection__alert_in__blob__size";
   "s2n_connection__alert_in__read_cursor";
   "s2n_connection__alert_in__write_cursor";
   "s2n_connection__alert_in__high_water_mark";
   "s2n_connection__alert_in__alloced";
   "s2n_connection__error_alert_received"; "s2n_connection__read_closed";
   "s2n_config__cache_delete"; "s2n_config__cache_delete_data";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type"; "s2n_config__alert_behavior";
   "got_memmove"; "got_memset"];;

(* ------------------------------------------------------------------------- *)
(* The arguments of the statements of the callees: the fields of the         *)
(* connection and of the configuration at the state s.                       *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21_rd w base off =
  Printf.sprintf "(read (memory :> %s (word_add %s (word %s))) s)" w base off;;

let s2n_rt21_cfg =
  s2n_rt21_rd "bytes64" "conn" "s2n_connection__config";;
let s2n_rt21_ibd = s2n_rt21_rd "bytes64" "conn" "s2n_connection__in";;
let s2n_rt21_irc =
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__in__read_cursor";;
let s2n_rt21_iwc =
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__in__write_cursor";;
let s2n_rt21_lv =
  Printf.sprintf "(read (memory :> bytes8 (word_add %s (word(val %s)))) s)"
    s2n_rt21_ibd s2n_rt21_irc;;
let s2n_rt21_d0 =
  Printf.sprintf
    "(read (memory :> bytes8
       (word_add (word_add %s (word(val %s))) (word 1))) s)"
    s2n_rt21_ibd s2n_rt21_irc;;
let s2n_rt21_cflags = "(read (memory :> bytes8 conn) s)";;
let s2n_rt21_fflags =
  Printf.sprintf "(read (memory :> bytes8 %s) s)" s2n_rt21_cfg;;
let s2n_rt21_est =
  s2n_rt21_rd "bytes8" "conn"
    "s2n_connection__actual_protocol_version_established";;
let s2n_rt21_beh =
  s2n_rt21_rd "bytes32" s2n_rt21_cfg "s2n_config__alert_behavior";;

let s2n_rt21_alert_arg_strs = [
  "(conn:int64)"; s2n_rt21_cflags; s2n_rt21_cfg;
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__mode";
  s2n_rt21_rd "bytes8" "conn" "s2n_connection__client_protocol_version";
  s2n_rt21_rd "bytes8" "conn" "s2n_connection__server_protocol_version";
  s2n_rt21_rd "bytes8" "conn" "s2n_connection__actual_protocol_version";
  s2n_rt21_est;
  s2n_rt21_rd "bytes8" "conn" "s2n_connection__session_id_len";
  s2n_rt21_rd "bytes8" "conn"
    "s2n_connection__client_cert_auth_type_overridden";
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__client_cert_auth_type";
  s2n_rt21_ibd; s2n_rt21_rd "bytes32" "conn" "s2n_connection__in__blob__size";
  s2n_rt21_irc; s2n_rt21_iwc; s2n_rt21_lv; s2n_rt21_d0;
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__alert_in__read_cursor";
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__alert_in__write_cursor";
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__alert_in__high_water_mark";
  s2n_rt21_rd "bytes8" "conn" "s2n_connection__alert_in__alloced";
  s2n_rt21_fflags;
  s2n_rt21_rd "bytes64" s2n_rt21_cfg "s2n_config__cache_delete";
  s2n_rt21_rd "bytes64" s2n_rt21_cfg "s2n_config__cache_delete_data";
  s2n_rt21_rd "bytes8" s2n_rt21_cfg
    "s2n_config__client_cert_auth_type_overridden";
  s2n_rt21_rd "bytes32" s2n_rt21_cfg "s2n_config__client_cert_auth_type";
  s2n_rt21_beh;
  "(word 0:int64)"; "0"; "0";
  "(word_sub (stackpointer:int64) (word (sk + 130832)):int64)"; "1";
  "(pc:num)"; "(word(pc + 431296 + 496):int64)";
  "(word_sub (stackpointer:int64) (word 112):int64)";
  "((imp:string->int64) \"__tls_get_addr\")";
  "((imp:string->int64) \"memmove\")";
  "((imp:string->int64) \"memset\")";
  "(tlsb:int64)"; "(ea:int64)"; "(el:num)"; "(ev:num)"];;

let s2n_rt21_alert_args = map parse_term s2n_rt21_alert_arg_strs;;
let s2n_rt21_alert_stmt =
  S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let (s2n_rt21_alert_vars,s2n_rt21_alert_body) =
  strip_forall s2n_rt21_alert_stmt;;
let s2n_rt21_alert_ante =
  vsubst (zip s2n_rt21_alert_args s2n_rt21_alert_vars)
         (fst(dest_imp s2n_rt21_alert_body));;

(* the same for s2n_record_wipe (called at the offset 604, with the frame    *)
(* of the function: 112 bytes)                                               *)

let s2n_rt21_wipe_arg_strs = [
  "(conn:int64)";
  s2n_rt21_rd "bytes64" "conn" "s2n_connection__header_in";
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__header_in__high_water_mark";
  s2n_rt21_rd "bytes8" "conn" "s2n_connection__header_in__alloced";
  s2n_rt21_ibd;
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__in__high_water_mark";
  s2n_rt21_rd "bytes8" "conn" "s2n_connection__in__alloced";
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__buffer_in__read_cursor";
  s2n_rt21_rd "bytes32" "conn" "s2n_connection__buffer_in__write_cursor";
  s2n_rt21_rd "bytes8" "conn" "s2n_connection__buffer_in__alloced";
  "(pc:num)"; "(word(pc + 431296 + 608):int64)";
  "(word_sub (stackpointer:int64) (word 112):int64)";
  "((imp:string->int64) \"__tls_get_addr\")";
  "((imp:string->int64) \"memset\")";
  "(tlsb:int64)"; "(ea:int64)"; "(el:num)"; "(ev:num)"];;

let s2n_rt21_wipe_args = map parse_term s2n_rt21_wipe_arg_strs;;
let s2n_rt21_wipe_stmt =
  S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let (s2n_rt21_wipe_vars,s2n_rt21_wipe_body) = strip_forall s2n_rt21_wipe_stmt;;
let s2n_rt21_wipe_ante =
  vsubst (zip s2n_rt21_wipe_args s2n_rt21_wipe_vars)
         (fst(dest_imp s2n_rt21_wipe_body));;

(* ------------------------------------------------------------------------- *)
(* The facts of the invariant that the calls need besides the antecedents.   *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21_extra = map parse_term
 [Printf.sprintf
   "read (memory :> bytes64
      (word_add conn (word s2n_connection__alert_in))) s =
      word_add conn (word s2n_connection__alert_in_data) /\\
    read (memory :> bytes32
      (word_add conn (word s2n_connection__alert_in__blob__size))) s = word 2";
  Printf.sprintf
   "read (memory :> bytelist(word_add %s (word(val %s)),2)) s = [%s; %s]"
   s2n_rt21_ibd s2n_rt21_irc s2n_rt21_lv s2n_rt21_d0;
  Printf.sprintf
   "read (memory :> bytelist(word_add %s (word(val %s)),
                            val %s - val %s)) s = d"
   s2n_rt21_ibd s2n_rt21_irc s2n_rt21_iwc s2n_rt21_irc;
  "read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
     (imp:string->int64) \"__tls_get_addr\" /\\
   read (memory :> bytes64(word(pc + got_memmove))) s = imp \"memmove\" /\\
   read (memory :> bytes64(word(pc + got_memset))) s = imp \"memset\" /\\
   read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
     word 0";
  Printf.sprintf "~bit 2 %s /\\ ~bit 1 %s /\\ ~bit 3 %s /\\ %s = word 0"
    s2n_rt21_cflags s2n_rt21_fflags s2n_rt21_fflags s2n_rt21_beh;
  Printf.sprintf
   "~(%s = word 0) ==> tls_sent_sh (tls_ev_msgs (tls_g_tr (g:tls_ghost)))"
   s2n_rt21_est];;

(* the tail variables and the rdok fact of the state s of the label *)

let s2n_rt21_rdok =
  let (_,b) = strip_forall S2N_RIO_T21_STMT in
  let pre = snd(dest_abs(el 1 (snd(strip_comb(snd(dest_imp b)))))) in
  el 24 (conjuncts pre);;

let s2n_rt21_vars = s2n_rio_vars @ s2n_rio_tail_extras @ [`s:armstate`];;

let S2N_RT21_PRE_STMT =
  list_mk_forall(s2n_rt21_vars,
    mk_imp(mk_conj(s2n_rio_hyps,s2n_rt21_rdok),
           mk_conj(s2n_rt21_alert_ante,list_mk_conj s2n_rt21_extra)));;

(* the regions that the wipe writes in the blobs are inside live blocks; the *)
(* header_in blob is not NULL (its data is the inline array of the           *)
(* connection: the frame of the wipe is the region (data, high water mark),  *)
(* which for a NULL blob with a high water mark is not in a block) and its   *)
(* data is apart from the alert_in stuffer and its two bytes, the data of    *)
(* `in` (a view of buffer_in, a block of the allocator) is apart from the    *)
(* connection: what the call of the alert fragment leaves in alert_in        *)
(* survives the wipe                                                         *)

let s2n_rt21_wipe_extra = map parse_term
 [Printf.sprintf "~(%s = word 0)"
   (s2n_rt21_rd "bytes64" "conn" "s2n_connection__header_in");
  Printf.sprintf
   "EX (contained (%s,val %s)) ((live:H->(int64#num)list) (h':H))"
   (s2n_rt21_rd "bytes64" "conn" "s2n_connection__header_in")
   (s2n_rt21_rd "bytes32" "conn" "s2n_connection__header_in__high_water_mark");
  Printf.sprintf
   "EX (contained (%s,val %s)) ((live:H->(int64#num)list) (h':H))"
   s2n_rt21_ibd
   (s2n_rt21_rd "bytes32" "conn" "s2n_connection__in__high_water_mark");
  Printf.sprintf
   "nonoverlapping (%s,val %s)
      (word_add conn (word s2n_connection__alert_in_data),2) /\\
    nonoverlapping (%s,val %s)
      (word_add conn (word s2n_connection__alert_in),40) /\\
    nonoverlapping (%s,val %s) (conn,s2n_connection_size)"
   (s2n_rt21_rd "bytes64" "conn" "s2n_connection__header_in")
   (s2n_rt21_rd "bytes32" "conn" "s2n_connection__header_in__high_water_mark")
   (s2n_rt21_rd "bytes64" "conn" "s2n_connection__header_in")
   (s2n_rt21_rd "bytes32" "conn" "s2n_connection__header_in__high_water_mark")
   s2n_rt21_ibd
   (s2n_rt21_rd "bytes32" "conn" "s2n_connection__in__high_water_mark")];;

let S2N_RT21_PRE_WIPE_STMT =
  list_mk_forall(s2n_rt21_vars,
    mk_imp(mk_conj(s2n_rio_hyps,s2n_rt21_rdok),
           mk_conj(s2n_rt21_wipe_ante,list_mk_conj s2n_rt21_wipe_extra)));;

(* ------------------------------------------------------------------------- *)
(* The regions that the alert fragment and the wipe write, and what they     *)
(* leave there (s is the state before the two calls, s' the state after).    *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_ah_w = new_definition
 `s2n_rio_ah_w (conn:int64) (stackpointer:int64) (sk:num) (tlsb:int64)
               (s:armstate) : (int64#num)list =
    [word_sub stackpointer (word (sk + 130832)),sk + 130832;
     tlsb,libs2n_tls_size;
     word_add conn (word s2n_connection__header_in__read_cursor),13;
     word_add conn (word s2n_connection__buffer_in__read_cursor),8;
     word_add conn (word s2n_connection__buffer_in__alloced),1;
     word_add conn (word s2n_connection__in),40;
     word_add conn (word s2n_connection__in_status),4;
     word_add conn (word s2n_connection__alert_in_data),2;
     word_add conn (word s2n_connection__alert_in__read_cursor),13;
     word_add conn (word s2n_connection__error_alert_received),8;
     word_add conn (word s2n_connection__read_closed),8;
     read (memory :> bytes64
       (word_add conn (word s2n_connection__header_in))) s,
       val(read (memory :> bytes32
         (word_add conn (word s2n_connection__header_in__high_water_mark))) s);
     read (memory :> bytes64
       (word_add conn (word s2n_connection__in))) s,
       val(read (memory :> bytes32
         (word_add conn (word s2n_connection__in__high_water_mark))) s)]`;;

let s2n_rio_ah_after = new_definition
 `s2n_rio_ah_after (conn:int64) (s:armstate) (s':armstate) <=>
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__alert_in__read_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__alert_in__write_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__alert_in__high_water_mark))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__alert_in__alloced))) s' =
    word_and (read (memory :> bytes8 (word_add conn
      (word s2n_connection__alert_in__alloced))) s) (word 0xfb) /\
    read (memory :> bytelist (word_add conn
      (word s2n_connection__alert_in_data),2)) s' =
    [word 0x77; word 0x77] /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__read_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__write_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__high_water_mark))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__header_in__alloced))) s' =
    word_and (read (memory :> bytes8 (word_add conn
      (word s2n_connection__header_in__alloced))) s) (word 0xfb) /\
    read (memory :> bytelist
      (read (memory :> bytes64 (word_add conn
         (word s2n_connection__header_in))) s,
       val(read (memory :> bytes32 (word_add conn
         (word s2n_connection__header_in__high_water_mark))) s))) s' =
    REPLICATE (val(read (memory :> bytes32 (word_add conn
      (word s2n_connection__header_in__high_water_mark))) s)) (word 0x77) /\
    read (memory :> bytes64 (word_add conn (word s2n_connection__in))) s' =
    word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__blob__size))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__blob__allocated))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__in__blob__growable))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__read_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__write_cursor))) s' = word 0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__high_water_mark))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__in__alloced))) s' = word 0 /\
    read (memory :> bytelist
      (read (memory :> bytes64 (word_add conn (word s2n_connection__in))) s,
       val(read (memory :> bytes32 (word_add conn
         (word s2n_connection__in__high_water_mark))) s))) s' =
    REPLICATE (val(read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__high_water_mark))) s)) (word 0x77) /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in_status))) s' = word 0 /\
    read (memory :> bytes8 (word_add conn
      (word s2n_connection__buffer_in__alloced))) s' =
    word_and (read (memory :> bytes8 (word_add conn
      (word s2n_connection__buffer_in__alloced))) s) (word 0xfb) /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__buffer_in__read_cursor))) s' =
    (if read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s =
        read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s
     then word 0
     else read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s) /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__buffer_in__write_cursor))) s' =
    (if read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__read_cursor))) s =
        read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s
     then word 0
     else read (memory :> bytes32 (word_add conn
          (word s2n_connection__buffer_in__write_cursor))) s)`;;

(* ------------------------------------------------------------------------- *)
(* The statements.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21_g1 = `s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool) (k:num)`;;
let s2n_rt21_inv1 =
  mk_comb(`tls_inv_abs P cfg:tls_ghost->bool`,s2n_rt21_g1);;
let s2n_rt21_hok1 =
  mk_comb(`tls_head_ok P cfg:tls_ghost->bool`,s2n_rt21_g1);;

let S2N_RIO_ALERT_HEAD_STMT =
  list_mk_forall(s2n_rt21_vars @ [`s':armstate`],
    mk_imp(list_mk_conj
      [s2n_rio_hyps; s2n_rt21_rdok;
       `s2n_rio_acc g (ty:byte) (d:byte list)`; `ty = word 21:byte`;
       `tls_srv_reads P cfg g`; `tls_g_S g = tls_g_wire P g`;
       s2n_rt21_inv1; s2n_rt21_hok1;
       `(heap_repr:H->armstate->bool) (h':H) s'`;
       `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
         MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29;
                    X30; SP] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r)
           (s2n_rio_ah_w conn stackpointer sk tlsb s))) s s'`;
       `s2n_rio_ah_after conn s s'`],
      parse_term
       "s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
          (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx io
          iol inpf outpf (live:H->(int64#num)list) (h':H)
          (s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool) (k:num)) s'"));;

let S2N_RT21_CLOSE_STMT =
  list_mk_forall(s2n_rt21_vars @ [`s':armstate`],
    mk_imp(list_mk_conj
      [s2n_rio_hyps; s2n_rt21_rdok;
       `tls_inv_abs P cfg g`; `tls_srv_reads P cfg g`;
       `tls_g_S g = tls_g_wire P g`; `ty = word 21:byte`;
       `LENGTH (d:byte list) = 2`; `EL 1 (d:byte list) = word 0:byte`;
       parse_term
        "inpf (read (memory :> bytes(io,iol)) s') =
           tls_g_inp
             (s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool) (k:num)) /\\
         outpf (read (memory :> bytes(io,iol)) s') =
           tls_g_S (s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool) (k:num))"],
      `s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s'`));;

(* ------------------------------------------------------------------------- *)
(* The failed outcomes of the call of the alert fragment have the failed     *)
(* outcome of the read, which keeps the configuration (s2n_cfg_ok and the    *)
(* block of the configuration, D3 of D1b-xii): the regions that the call     *)
(* writes (the stack window, the thread-local block and the five regions of  *)
(* the connection) are not read by s2n_cfg_ok and are apart from the blocks  *)
(* that it reads (assumed, a lemma of the agreement of the invariant).       *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21_alert_regions =
 `[word_sub (stackpointer:int64) (word (sk + 130832)),sk + 130832;
   (tlsb:int64),36; word_add (conn:int64) (word 1736),4;
   word_add conn (word 1808),2; word_add conn (word 1840),13;
   word_add conn (word 1860),8; word_add conn (word 2120),8]`;;

let s2n_rt21_alert_frame =
 `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
              SP] ,,
   MAYCHANGE (MAP (\r. memory :> bytes r)
     ([]:(int64#num)list))) (s:armstate) (s':armstate)`;;

let S2N_RT21_CFGOK_STMT =
  list_mk_forall(s2n_rt21_vars @ [`s':armstate`],
    mk_imp(list_mk_conj
      [s2n_rio_hyps; s2n_rt21_rdok;
       subst [s2n_rt21_alert_regions,`([]:(int64#num)list)`]
             s2n_rt21_alert_frame],
      parse_term
       "s2n_cfg_ok pc conn (s':armstate) /\\
        MEM (read (memory :> bytes64
              (word_add conn (word s2n_connection__config))) s',
             s2n_config_size) ((live:H->(int64#num)list) (h':H))"));;

let () = List.iter (fun (n,t) ->
  if frees t <> [] then
    failwith (n ^ " has frees: " ^
              String.concat " " (map (fun v -> fst(dest_var v)) (frees t)));
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> []
  then failwith (n ^ " has invented type variables"))
 ["PRE",S2N_RT21_PRE_STMT; "PRE_WIPE",S2N_RT21_PRE_WIPE_STMT;
  "ALERT_HEAD",S2N_RIO_ALERT_HEAD_STMT; "CLOSE",S2N_RT21_CLOSE_STMT;
  "CFGOK",S2N_RT21_CFGOK_STMT];;

let S2N_RT21_PRE = assume_spec S2N_RT21_PRE_STMT;;
let S2N_RT21_PRE_WIPE = assume_spec S2N_RT21_PRE_WIPE_STMT;;
let S2N_RIO_ALERT_HEAD = assume_spec S2N_RIO_ALERT_HEAD_STMT;;
let S2N_RT21_CLOSE = assume_spec S2N_RT21_CLOSE_STMT;;
let S2N_RT21_CFGOK = assume_spec S2N_RT21_CFGOK_STMT;;
