(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE MESSAGE SEND OF THE WRITE ITERATION OF s2n_negotiate_impl: the        *)
(* definitions, the five statements by case and the assumed lemmas of the    *)
(* lift S2N_IMW_MESSAGE_SEND of s2n_negotiate_impl_write_spec.ml (the call   *)
(* of s2n_handshake_message_send on the message or the change_cipher_spec    *)
(* record that the write iteration has made; the proof is in                 *)
(* s2n_imw_ms_proof.ml).                                                     *)
(*                                                                           *)
(* The lift is proved from five statements, one for each of the callees that *)
(* cover a state of the connection: nothing to send (the cursors of          *)
(* handshake.io are equal: s2n_handshake_message_send_noop_spec.ml,          *)
(* S2N_IMS_NOOP); the change_cipher_spec record                              *)
(* (s2n_handshake_message_send_ccs_hwm_spec.ml, S2N_IMS_CCS); a message into *)
(* the output buffer that is not allocated yet (the first message of the     *)
(* server, a ServerHello or a HelloRetryRequest:                             *)
(* s2n_iow_message_send_alloc_hwm_spec.ml, S2N_IMS_K4); a message with the   *)
(* null cipher into the buffer (a ServerHello after a HelloRetryRequest,     *)
(* s2n_handshake_message_send_ob_fair_hwm_spec.ml, S2N_IMS_OBA); a protected *)
(* message (EncryptedExtensions to Finished: the same callee with the cipher *)
(* of the handshake keys, S2N_IMS_OBB). Each statement is the one of the     *)
(* lift with the case fixed (the event, the content type, the shape of the   *)
(* buffers and the facts that the callee needs as antecedent: s2n_ims_case). *)
(*                                                                           *)
(* The invariant of the drivers is cut into the part that the callee keeps   *)
(* under the frame of the call (s2n_ims_keep: the callbacks' region, the     *)
(* output stuffer, the counters, the keys) and the rest (s2n_ims_rest), for  *)
(* which a blindness lemma says that it holds again after the call:          *)
(* S2N_IMS_BLIND (the buffers of the connection are as before; proved in     *)
(* s2n_imw_ms_blind_proof.ml, which the files of the cases need) and         *)
(* S2N_IMS_BLIND_K4 (the output buffer is a new block of the allocator;      *)
(* proved in s2n_imw_ms_blind_k4_proof.ml, which the file of the case K4     *)
(* needs). Also assumed: the bound of the number of protected records        *)
(* written (S2N_IMS_RO_BOUND), copies of the discharge lemmas of the         *)
(* contracts of the record writer (S2N_IMS_RWD3_DISCH, S2N_IMS_IOWA_DISCH)   *)
(* and of the encrypt functions of the ciphers (S2N_IMS_ENC_AES_GCM,         *)
(* S2N_IMS_ENC_CHACHA), and facts of the abstract machine about a message in *)
(* flight (S2N_IMS_FLIGHT_FACTS, S2N_IMS_PROT_STATE, S2N_IMS_OUT_NONNIL).    *)
(* The proofs of these four facts, with no hypothesis, are in                *)
(* s2n_imw_ms_pure_proof.ml (the files of the cases and of the lift need     *)
(* that file, whose theorems replace the assumed ones).                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_ccs_hwm_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_ob_fair_hwm_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_message_send_alloc_hwm_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_noop_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_hwm_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_aead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_writev_spec.ml";;
needs "common/tls13_server_iter.ml";;

(* ------------------------------------------------------------------------- *)
(* The ghost state with other records written and other bytes sent, the      *)
(* counters of the records, the chunks of a message.                         *)
(* ------------------------------------------------------------------------- *)

(* the ghost state with other records written and other bytes sent *)
let s2n_ims_with = new_definition
 `s2n_ims_with (g:tls_ghost) (ro':tls_rec list) (S':byte list) : tls_ghost =
    TlsGhost (tls_g_ss g) (tls_g_tr g) (tls_g_fl g) (tls_g_ri g) ro'
             (tls_g_R g) (tls_g_rest g) S' (tls_g_inp g)`;;

let s2n_ims_chunks_ok = new_definition
 `s2n_ims_chunks_ok (chs:(byte list)list) <=>
    ALL (\c. 1 <= LENGTH c /\ LENGTH c <= 2 EXP 14) chs`;;

let s2n_ims_recs = new_definition
 `s2n_ims_recs (t:byte) (p:bool) (chs:(byte list)list) : tls_rec list =
    MAP (\c. TlsRec t c p) chs`;;

let s2n_ims_cat = define
 `s2n_ims_cat ([]:(byte list)list) = ([]:byte list) /\
  s2n_ims_cat (CONS c cs) = APPEND c (s2n_ims_cat cs)`;;

(* ------------------------------------------------------------------------- *)
(* The parts of the invariant of the drivers (keep and rest) and the facts   *)
(* that the callees need.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ---- the invariant of the drivers in two parts for the message send ----- *)
let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__out"; "s2n_connection__out__read_cursor";
   "s2n_connection__wire_bytes_out"; "s2n_connection__wire_bytes_in";
   "s2n_connection__header_in"; "s2n_connection__buffer_in";
   "s2n_connection__in"; "s2n_connection__alert_in";
   "s2n_connection__handshake__io"; "s2n_connection__early_data_state";
   "s2n_connection__secure"; "s2n_connection__initial";
   "s2n_connection__server"; "s2n_connection__client";
   "s2n_connection__actual_protocol_version_established"];;

(* the counter of the bytes written, as s2n_int_misc has it *)
let s2n_ims_wbo = new_definition
 `s2n_ims_wbo (conn:int64) (g:tls_ghost) (s:armstate) <=>
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_out))) s) =
    LENGTH (tls_g_S g) MOD 2 EXP 64`;;

let s2n_ims_misc = new_definition
 `s2n_ims_misc (conn:int64) (g:tls_ghost) (s:armstate) <=>
    let ms = tls_ev_msgs (tls_g_tr g)
    and mp = tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)) in
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__early_data_state))) s) =
    (if mp = [] then 0 else 2) /\
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_in))) s) =
    LENGTH (tls_g_R g) MOD 2 EXP 64 /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__server))) s =
    (if tls_sent_sh ms then sec else ini) /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__client))) s =
    (if 1 <= tls_nfin ms then sec else ini) /\
    (~(read (memory :> bytes8
          (word_add conn
            (word s2n_connection__actual_protocol_version_established))) s =
       word 0)
     ==> tls_sent_sh mp) /\
    s2n_int_noprot g`;;

(* the stuffers other than out and handshake.io *)
let s2n_ims_bufs = new_definition
 `s2n_ims_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
              (s:armstate) <=>
    ALL (\off. s2n_int_stuffer (word_add conn (word off)) live h s)
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__alert_in] /\
    (let ind = read (memory :> bytes64
                 (word_add conn (word s2n_connection__in))) s
     and insz = val(read (memory :> bytes32
                 (word_add conn (word (s2n_connection__in + 8)))) s)
     and bd = read (memory :> bytes64
                 (word_add conn (word s2n_connection__buffer_in))) s
     and bsz = val(read (memory :> bytes32
                 (word_add conn (word (s2n_connection__buffer_in + 8)))) s)
     in (ind = word 0 \/ (ind = word_add bd (word 5) /\ insz + 5 <= bsz)) /\
        (~(bd = word 0) ==> bsz = 16384))`;;

(* the blob of out, as s2n_int_out has it *)
let s2n_ims_outk = new_definition
 `s2n_ims_outk (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    let out = word_add conn (word s2n_connection__out) in
    let odata = read (memory :> bytes64 out) s
    and osize = val(read (memory :> bytes32 (word_add out (word 8))) s)
    and oalc = val(read (memory :> bytes32 (word_add out (word 12))) s)
    and orc = val(read (memory :> bytes32 (word_add out (word 24))) s)
    and owc = val(read (memory :> bytes32 (word_add out (word 28))) s)
    and ohwm = val(read (memory :> bytes32 (word_add out (word 32))) s)
    and ofl = read (memory :> bytes8 (word_add out (word 36))) s
    and mfl = val(read (memory :> bytes16
                  (word_add conn
                    (word s2n_connection__max_outgoing_fragment_length))) s) in
    ofl = word 3 /\
    ~(mfl = 0) /\
    (odata = word 0
     ==> osize = 0 /\ oalc = 0 /\ orc = 0 /\ owc = 0 /\ ohwm = 0 /\
         tls_g_S g = []) /\
    (~(odata = word 0)
     ==> oalc = osize /\ MEM (odata,oalc) (live h) /\
         bit 0 (read (memory :> bytes8 (word_add out (word 16))) s) /\
         MIN mfl 16384 + 22 <= osize)`;;

let s2n_ims_outi = new_definition
 `s2n_ims_outi (pc:num) (conn:int64) (s:armstate) <=>
    let out = word_add conn (word s2n_connection__out) in
    let odata = read (memory :> bytes64 out) s
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    (odata = word 0
     ==> read (memory :> bytes64
           (word_add conn (word s2n_connection__server))) s = ini /\
         read (memory :> bytes64
           (word_add conn (word s2n_connection__client))) s = ini /\
         read (memory :> bytes64
           (word_add ini
             (word s2n_crypto_parameters__server_sequence_number))) s =
         word 0) /\
    read (memory :> bytes64
      (word_add ini (word s2n_crypto_parameters__cipher_suite))) s =
    word(pc + data_s2n_null_cipher_suite)`;;

(* what the message send writes and the invariant reads *)
let s2n_ims_keep = new_definition
 `s2n_ims_keep (pc:num) (P:tls_prims) (conn:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_int_stuffer (word_add conn (word s2n_connection__out)) live h s /\
    s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
      live h s /\
    s2n_ims_wbo conn g s /\
    s2n_ims_outk conn live h g s /\ s2n_ims_outi pc conn s /\
    s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_srv_heap conn live h s /\
    s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s /\
    (tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs conn s) /\
    s2n_srv_io_ro conn g s`;;

let s2n_ims_rest = new_definition
 `s2n_ims_rest (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_ims_bufs conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_ims_misc conn g s /\
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_fl g) s /\
    s2n_drv_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_map P conn s /\
    s2n_srv_fl_pos conn (tls_g_tr g) (tls_g_fl g) s`;;

let s2n_ims_cfree = new_definition
 `s2n_ims_cfree (off:num) (k:num) <=>
    off + k <= 4280 /\ 4 <= off /\ (off + k <= 576 \/ 592 <= off) /\
    (off + k <= 1776 \/ 1788 <= off) /\ (off + k <= 1858 \/ 1859 <= off) /\
    (off + k <= 1896 \/ 1900 <= off) /\ (off + k <= 1908 \/ 1909 <= off) /\
    (off + k <= 2104 \/ 2112 <= off)`;;

(* the variants of the connection lemmas for the frame of K4: the out
   stuffer *)
(* (40 bytes) is a piece of the frame instead of its cursors *)
let s2n_ims_cfree4 = new_definition
 `s2n_ims_cfree4 (off:num) (k:num) <=>
    off + k <= 4280 /\ 4 <= off /\ (off + k <= 576 \/ 592 <= off) /\
    (off + k <= 1752 \/ 1792 <= off) /\ (off + k <= 1858 \/ 1859 <= off) /\
    (off + k <= 1896 \/ 1900 <= off) /\ (off + k <= 1908 \/ 1909 <= off) /\
    (off + k <= 2104 \/ 2112 <= off)`;;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor"; "s2n_connection__out";
   "s2n_connection__initial"; "s2n_crypto_parameters__cipher_suite";
   "s2n_connection__actual_protocol_version";
   "data_s2n_null_cipher"; "data_s2n_unknown_protocol_version";
   "data_s2n_null_cipher_suite"];;

let s2n_ims_facts = new_definition
 `s2n_ims_facts (pc:num) (conn:int64) (g:tls_ghost) (s:armstate) <=>
    read (memory :> bytes32 (word(pc + data_s2n_null_cipher))) s = word 0 /\
    read (memory :> bytes8
      (word(pc + data_s2n_unknown_protocol_version))) s = word 0 /\
    read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__initial))) s)
                (word s2n_crypto_parameters__cipher_suite))) s =
    word(pc + data_s2n_null_cipher_suite) /\
    read (memory :> bytes8
      (word_add conn (word s2n_connection__actual_protocol_version))) s =
    word 34 /\
    (tls_g_fl g = [EvCcs F]
     ==> ~(read (memory :> bytes64
                (word_add conn (word s2n_connection__out))) s = word 0)) /\
    ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)`;;

(* the statement of a case of the lift: the event and the content type are  *)
(* given, the precondition has more conjuncts (functions of g, conn, pc)     *)
let s2n_ims_case (vars:term list) (e_tm:term) (ct_tm:term)
                 (extra:term -> term) : term =
  let vs,body = strip_forall S2N_IMW_MESSAGE_SEND_STMT in
  let ant,conc = dest_imp body in
  let e = `e:tls_ev` and ct = `ct:num` in
  let cs = filter (fun c -> not(is_disj c)) (conjuncts ant) in
  (* D19: the local blocked is also apart from the data of the image *)
  let datap = `(word(pc + 1016080):int64,205832)` and zerop = `(word
    0:int64,1)` in
  let cs = map (fun c ->
    try
      let l,r = dest_comb c in
      let h,args = strip_comb c in
      if fst(dest_const h) = "ALL" && is_list r &&
         rand l = `nonoverlapping (word_add (stackpointer:int64) (word 120),4)`
      then mk_comb(l, mk_list(dest_list r @ [datap; zerop], type_of datap))
      else c
    with Failure _ -> c) cs in
  let ant' = list_mk_conj cs in
  let sub tm = vsubst [e_tm,e; ct_tm,ct] tm in
  let ant'' = sub ant' and conc' = sub conc in
  let hd1,args = strip_comb conc' in
  (match args with
     [step;pre;post;frame] ->
       let sv,pb = dest_abs pre in
       let pre' = mk_abs(sv, mk_conj(pb, extra sv)) in
       let conc'' = list_mk_comb(hd1,[step;pre';post;frame]) in
       let vs' = filter (fun v -> v <> e && v <> ct) vs @ vars in
       list_mk_forall(vs', mk_imp(ant'',conc''))
   | _ -> failwith "s2n_ims_case");;

let ims_facts_tm sv = vsubst [sv,`s:armstate`]
  `s2n_ims_facts pc conn g s /\
   ~(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__write_cursor))) s =
     read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__read_cursor))) s)`;;

let S2N_IMS_CCS_STMT =
  s2n_ims_case [] `EvCcs F` `20` ims_facts_tm;;

(* ------------------------------------------------------------------------- *)
(* The statements by case.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_IMS_OBA_STMT =
  s2n_ims_case [`m:byte list`] `EvMsg F m` `22`
   (fun s -> mk_conj(ims_facts_tm s,
     mk_conj(vsubst [s,`s:armstate`] `~(read (memory :> bytes64 (word_add conn
                        (word s2n_connection__out))) s = word 0)`,
       `~(tls_sent_sh (tls_ev_msgs (tls_g_tr g)))`)));;

let S2N_IMS_OBB_STMT =
  s2n_ims_case [`m:byte list`] `EvMsg F m` `22`
   (fun s -> mk_conj(ims_facts_tm s,
     mk_conj(vsubst [s,`s:armstate`] `~(read (memory :> bytes64 (word_add conn
                        (word s2n_connection__out))) s = word 0)`,
       mk_conj(`tls_sent_sh (tls_ev_msgs (tls_g_tr g))`,
        mk_conj(`tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0`,
         mk_conj(`tls_msg_prot m`,
          mk_conj(`tls_nonhello_msg m`,
                  `tls_prefix_len (tls_ev_msgs (tls_g_tr g))`)))))));;

let S2N_IMS_K4_STMT =
  s2n_ims_case [`m:byte list`] `EvMsg F m` `22`
   (fun s -> mk_conj(ims_facts_tm s,
     mk_conj(vsubst [s,`s:armstate`] `read (memory :> bytes64 (word_add conn
                        (word s2n_connection__out))) s = word 0`,
       `~(tls_sent_sh (tls_ev_msgs (tls_g_tr g)))`)));;

let S2N_IMS_NOOP_STMT =
  let vs,body = strip_forall S2N_IMW_MESSAGE_SEND_STMT in
  let ant,conc = dest_imp body in
  let cs = conjuncts ant in
  let datap = `(word(pc + 1016080):int64,205832)` and zerop = `(word
    0:int64,1)` in
  let cs = map (fun c ->
    try
      let l,r = dest_comb c in
      let h,args = strip_comb c in
      if fst(dest_const h) = "ALL" && is_list r &&
         rand l = `nonoverlapping (word_add (stackpointer:int64) (word 120),4)`
      then mk_comb(l, mk_list(dest_list r @ [datap; zerop], type_of datap))
      else c
    with Failure _ -> c) cs in
  let ant' = list_mk_conj cs in
  let hd1,args = strip_comb conc in
  (match args with
     [step;pre;post;frame] ->
       let sv,pb = dest_abs pre in
       let extra = vsubst [sv,`s:armstate`]
         `read (memory :> bytes32 (word_add conn (word
           s2n_connection__handshake__io__read_cursor))) s =
          read (memory :> bytes32 (word_add conn (word
            s2n_connection__handshake__io__write_cursor))) s` in
       let pre' = mk_abs(sv, mk_conj(pb, extra)) in
       list_mk_forall(vs, mk_imp(ant',
         list_mk_comb(hd1,[step;pre';post;frame])))
   | _ -> failwith "noop");;

(* ------------------------------------------------------------------------- *)
(* The assumed lemmas.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The blindness of the rest of the invariant to the message send: the call  *)
(* writes the footprint listed (the stack window, the thread-local block,    *)
(* the local above the stack pointer, the error location, the callbacks'     *)
(* region, the output stuffer and its blob, the sequence numbers of the two  *)
(* blocks of crypto parameters and the memory of AWS-LC) and keeps the       *)
(* fields of the connection listed, among them the blob fields of out, which *)
(* the heap part of the rest reads. The bytes that are neither in the        *)
(* footprint nor in the carved regions are as before, and so are the live    *)
(* blocks other than the carved ones; bl lists the carved blocks: the        *)
(* connection and the blocks of the callee, which are live (carves_ok: not   *)
(* empty, not wrapping around the address space; the pointers of the live    *)
(* blocks are distinct by the allocator model). The blob of out is not NULL  *)
(* (S2N_IMS_BLIND_K4 is the lemma for the first message), and the local      *)
(* above the stack pointer is apart from the first page. Proved in           *)
(* s2n_imw_ms_blind_proof.ml (the files of the cases need that file, whose   *)
(* theorem replaces the assumed one).                                        *)
let S2N_IMS_BLIND_STMT =
 `!(n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (h:H) (h':H) g (s:armstate) (s':armstate)
    (bl:(int64#num)list).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     heap_repr h s /\
     ~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0) /\
     ALL (nonoverlapping (word_add stackpointer (word 120),4))
       [tlsb,libs2n_tls_size; blocked,4; eloc,4; ka,kl; io,iol;
        word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word 0,4096; ea,el; word(pc + 1016080),205832; word 0,1] /\
     ALL (nonoverlapping (word_add stackpointer (word 120),4)) regions /\
     s2n_hsee_carves_ok bl /\ MEM (conn,s2n_connection_size) bl /\
     ALL (\x. MEM x (live h)) bl /\
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
       P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     (!a:int64.
        ALL (nonoverlapping (a,1))
         (APPEND
           [word_sub stackpointer (word(sk + n)),sk + n; tlsb,36;
            word_add stackpointer (word 120),4; eloc,4; io,iol; conn,4;
            word_add conn (word 576),16; word_add conn (word 1752),40;
            word_add conn (word 1858),1; word_add conn (word 1896),4;
            word_add conn (word 1908),1; word_add conn (word 2104),8;
            ka,kl;
            read (memory :> bytes64 (word_add conn (word 1752))) s,
            val(read (memory :> bytes32 (word_add conn (word 1760))) s);
            word_add (read (memory :> bytes64 (word_add conn (word 168))) s)
                     (word 936),16;
            word_add (read (memory :> bytes64 (word_add conn (word 176))) s)
                     (word 936),16]
           (s2n_hsee_carves bl regions))
        ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (\blk. read (memory :> bytes blk) s' = read (memory :> bytes blk) s)
         (s2n_hsee_carves_live live bl h) /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     ao (read (memory :> bytes(ka,kl)) s') =
     ao (read (memory :> bytes(ka,kl)) s) /\
     read (memory :> bytes(word_add conn (word 4),1748)) s' =
     read (memory :> bytes(word_add conn (word 4),1748)) s /\
     read (memory :> bytes32 conn) s' = read (memory :> bytes32 conn) s /\
     read (memory :> bytes8 (word_add conn (word 1858))) s' =
     read (memory :> bytes8 (word_add conn (word 1858))) s /\
     read (memory :> bytes64 (word_add conn (word 1752))) s' =
     read (memory :> bytes64 (word_add conn (word 1752))) s /\
     read (memory :> bytes32 (word_add conn (word 1760))) s' =
     read (memory :> bytes32 (word_add conn (word 1760))) s /\
     read (memory :> bytes32 (word_add conn (word 1764))) s' =
     read (memory :> bytes32 (word_add conn (word 1764))) s /\
     read (memory :> bytes8 (word_add conn (word 1768))) s' =
     read (memory :> bytes8 (word_add conn (word 1768))) s /\
     read (memory :> bytes8 (word_add conn (word 1788))) s' =
     read (memory :> bytes8 (word_add conn (word 1788))) s
     ==> s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv P cfg
           conn recvf sendf rctx sctx live h' g s'`;;

let () = if frees S2N_IMS_BLIND_STMT <> []
         then failwith "S2N_IMS_BLIND_STMT: free variables";;

let S2N_IMS_BLIND = assume_spec S2N_IMS_BLIND_STMT;;

(* The blindness of the rest of the invariant to the message send that       *)
(* allocates the output buffer: the out stuffer is empty at s and has the    *)
(* fresh block (ob,nb) at s' (nb is below 2 EXP 32: the size fields are 32   *)
(* bits wide); the premises about the local above the stack pointer and      *)
(* about the carved blocks are those of S2N_IMS_BLIND. Proved in             *)
(* s2n_imw_ms_blind_k4_proof.ml (the file of the case K4 needs that file,    *)
(* whose theorem replaces the assumed one).                                  *)
let S2N_IMS_BLIND_K4_STMT =
 `!(n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (h:H) (h':H) g (s:armstate) (s':armstate)
    (bl:(int64#num)list) (ob:int64) (nb:num).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     heap_repr h s /\
     ALL (nonoverlapping (word_add stackpointer (word 120),4))
       [tlsb,libs2n_tls_size; blocked,4; eloc,4; ka,kl; io,iol;
        word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word 0,4096; ea,el; word(pc + 1016080),205832; word 0,1] /\
     ALL (nonoverlapping (word_add stackpointer (word 120),4)) regions /\
     s2n_hsee_carves_ok bl /\ MEM (conn,s2n_connection_size) bl /\
     ALL (\x. MEM x (live h)) bl /\
     read (memory :> bytes64 (word_add conn (word 1752))) s = word 0 /\
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
       P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     (!a:int64.
        ALL (nonoverlapping (a,1))
         (APPEND
           [word_sub stackpointer (word(sk + n)),sk + n; tlsb,36;
            word_add stackpointer (word 120),4; eloc,4; io,iol; conn,4;
            word_add conn (word 576),16; word_add conn (word 1752),40;
            word_add conn (word 1858),1; word_add conn (word 1896),4;
            word_add conn (word 1908),1; word_add conn (word 2104),8;
            ka,kl;
            word_add (read (memory :> bytes64 (word_add conn (word 168))) s)
                     (word 936),16;
            word_add (read (memory :> bytes64 (word_add conn (word 176))) s)
                     (word 936),16]
           (s2n_hsee_carves bl regions))
        ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (\blk. read (memory :> bytes blk) s' = read (memory :> bytes blk) s)
         (s2n_hsee_carves_live live bl h) /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     ao (read (memory :> bytes(ka,kl)) s') =
     ao (read (memory :> bytes(ka,kl)) s) /\
     read (memory :> bytes(word_add conn (word 4),1748)) s' =
     read (memory :> bytes(word_add conn (word 4),1748)) s /\
     read (memory :> bytes32 conn) s' = read (memory :> bytes32 conn) s /\
     read (memory :> bytes8 (word_add conn (word 1858))) s' =
     read (memory :> bytes8 (word_add conn (word 1858))) s /\
     ~(ob = word 0) /\ nb < 2 EXP 32 /\ MEM (ob,nb) (live h') /\
     ALL (nonoverlapping (ob,nb)) (live h) /\ heap_repr h' s' /\
     read (memory :> bytes64 (word_add conn (word 1752))) s' = ob /\
     read (memory :> bytes32 (word_add conn (word 1760))) s' = word nb /\
     read (memory :> bytes32 (word_add conn (word 1764))) s' = word nb /\
     bit 0 (read (memory :> bytes8 (word_add conn (word 1768))) s') /\
     read (memory :> bytes8 (word_add conn (word 1788))) s' = word 3
     ==> s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv P cfg
           conn recvf sendf rctx sctx live h' g s'`;;

let () = if frees S2N_IMS_BLIND_K4_STMT <> []
         then failwith "S2N_IMS_BLIND_K4_STMT: free variables";;

let S2N_IMS_BLIND_K4 = assume_spec S2N_IMS_BLIND_K4_STMT;;

(* the bound of the number of protected records written (an abstract fact   *)
(* of the conformance relation: the messages of a trace are of at most       *)
(* 2^24 + 3 bytes and there is a bounded number of them; a protected record  *)
(* carries at least one byte of a protected message. The number of           *)
(* change_cipher_spec records is not bounded by the trace relation)          *)
let S2N_IMS_RO_BOUND_STMT =
 `!P cfg (g:tls_ghost). tls_inv_abs P cfg g
    ==> LENGTH (FILTER tls_rec_prot (tls_g_ro g)) <= 2 EXP 40`;;

let S2N_IMS_RO_BOUND = assume_spec S2N_IMS_RO_BOUND_STMT;;

let S2N_IMS_RWD3_DISCH_STMT =
 `!pc tga mmf slf tlsb ea el ev ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv
   tag ivp ivb keyp actx encf a k cv1 mx
   (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
   sa sl.
     s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
      flg cty fiv riv tag ivp ivb keyp encf a k mx rcd nxt sa sl
     ==> s2n_record_write_writev_contract3_gcc13_O2
          (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
          aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip cp
          spp p cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx
          rcd nxt sa sl`;;

let S2N_IMS_RWD3_DISCH = INST_TYPE [`:L`,`:K`] (assume_spec
  S2N_IMS_RWD3_DISCH_STMT);;

(* a copy of the statement of the discharge lemma of
   s2n_iow_writev_alloc_aead_proof.ml, assumed *)
let S2N_IMS_IOWA_STMT =
 `!pc tga mmf msf slf tlsb ea el ev ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   fm ff sk
   conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv
   tag ivp ivb keyp actx encf a k cv1 mx
   (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
   sa sl.
     s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
      flg cty fiv riv tag ivp ivb keyp encf a k mx rcd nxt sa sl
     ==> s2n_iow_writev_contract3_aead_gcc13_O2
          (word(pc + s2n_record_writev)) pc tga mmf msf slf tlsb ea el ev ka
          kl aeadv blkv cipv ko SEAL regions align heap_repr live alloc free
          fm ff sk conn ct cfg ovr mfl htype mode spv ip cp spp p cs ra c flg
          cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt sa sl`;;

let () = if frees S2N_IMS_IOWA_STMT <> [] then failwith "S2N_IMS_IOWA_STMT: \
  free variables";;

let S2N_IMS_IOWA_DISCH = INST_TYPE [`:L`,`:K`] (assume_spec
  S2N_IMS_IOWA_STMT);;

(* the encrypt functions of the ciphers of TLS 1.3, their contracts from the *)
(* seal contract of the small class of the environment                       *)
let S2N_IMS_ENC_AES_GCM_STMT =
 `!pc tga slf sk tlsb ea el ev ka kl
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list).
     evp_aead_ctx_seal_contract slf ea el ev sk ka kl aeadv blkv cipv ko
                                SEAL /\
     sk + 64 <= 3568
     ==> s2n_record_writev_encrypt_contract_gcc13_O2
          (word(pc + s2n_aead_cipher_aes_gcm_encrypt)) 3568 pc tga slf tlsb
          ea el ev ka kl aeadv blkv cipv ko SEAL`;;

let S2N_IMS_ENC_CHACHA_STMT =
 `!pc tga slf sk tlsb ea el ev ka kl
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list).
     evp_aead_ctx_seal_contract slf ea el ev sk ka kl aeadv blkv cipv ko
                                SEAL /\
     sk + 64 <= 3568
     ==> s2n_record_writev_encrypt_contract_gcc13_O2
          (word(pc + s2n_aead_chacha20_poly1305_encrypt)) 3568 pc tga slf
          tlsb ea el ev ka kl aeadv blkv cipv ko SEAL`;;

let S2N_IMS_ENC_AES_GCM = INST_TYPE [`:L`,`:K`] (assume_spec
  S2N_IMS_ENC_AES_GCM_STMT);;

let S2N_IMS_ENC_CHACHA = INST_TYPE [`:L`,`:K`] (assume_spec
  S2N_IMS_ENC_CHACHA_STMT);;

(* abstract facts of a message in flight (pure lemmas, assumed) *)
let S2N_IMS_FLIGHT_FACTS_STMT =
 `!P cfg (g:tls_ghost) (e:tls_ev).
    tls_inv_abs P cfg g /\ tls_g_fl g = [e] /\
    ((?m. e = EvMsg F m) \/ e = EvCcs F)
    ==> ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) /\
        ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                 (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) = [])`;;

let S2N_IMS_FLIGHT_FACTS = assume_spec S2N_IMS_FLIGHT_FACTS_STMT;;

let S2N_IMS_PROT_STATE_STMT =
 `!P cfg (g:tls_ghost) (m:byte list).
    tls_inv_abs P cfg g /\ tls_g_fl g = [EvMsg F m] /\
    tls_sent_sh (tls_ev_msgs (tls_g_tr g))
    ==> tls_msg_prot m /\ tls_nonhello_msg m /\
        tls_prefix_len (tls_ev_msgs (tls_g_tr g)) /\
        tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0`;;

let S2N_IMS_PROT_STATE = assume_spec S2N_IMS_PROT_STATE_STMT;;

let S2N_IMS_OUT_NONNIL_STMT =
 `!P cfg (g:tls_ghost) (e:tls_ev).
    tls_inv_abs P cfg g /\ tls_g_fl g = [e] /\ tls_g_out P g = [] /\
    ((?m. e = EvMsg F m) /\ tls_sent_sh (tls_ev_msgs (tls_g_tr g)) \/
     e = EvCcs F /\ (?m. MEM (EvMsg F m) (tls_g_tr g)))
    ==> ~(tls_g_S g = [])`;;

let S2N_IMS_OUT_NONNIL = assume_spec S2N_IMS_OUT_NONNIL_STMT;;
