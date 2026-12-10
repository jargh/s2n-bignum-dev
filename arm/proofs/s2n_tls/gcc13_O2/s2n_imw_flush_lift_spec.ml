(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE FLUSH OF THE WRITE ITERATION OF s2n_negotiate_impl: what the lift     *)
(* S2N_IMW_FLUSH of s2n_negotiate_impl_write_spec.ml adds to the statements  *)
(* that it is made of (the proof is in s2n_imw_flush_lift_proof.ml).         *)
(*                                                                           *)
(* The callee is s2n_flush for a connection with no pending warning alert,   *)
(* in the fair form of s2n_iow_flush_fair_spec.ml: it sends the bytes        *)
(* pending in the output stuffer out through the send callback of the        *)
(* connection and rewinds the cursors, or fails with some of them sent. The  *)
(* lift states it on the invariant of the drivers (s2n_drv_inv): the bytes   *)
(* sent are the whole wire of the ghost state (success) or a prefix of it    *)
(* (the outcomes blocked on write and failed).                               *)
(*                                                                           *)
(* What the statements of the callee and of the invariant do not give is the *)
(* content of this file:                                                     *)
(*                                                                           *)
(*  - S2N_IWF_FLUSH_FAIR_WB (a hypothesis of the lift; the statement of      *)
(*    s2n_iow_flush_fair_wb_spec.ml, proved in s2n_iow_flush_fair_proof.ml): *)
(*    the fair statement with one more conjunct in its failed outcome,       *)
(*    wire_bytes_out is the old counter plus the m bytes sent (the fair      *)
(*    statement says nothing of the counter after a failure; s2n_int_misc,   *)
(*    a part of the invariant, ties it to the bytes sent);                   *)
(*                                                                           *)
(*  - the parts of s2n_drv_inv that read what the flush writes (the region   *)
(*    of the callbacks with its two decoders, the stuffer out with the bytes *)
(*    pending in it, the counter wire_bytes_out, the part of s2n_int_out     *)
(*    that reads the cursors and the bytes sent) are s2n_iwf_keep; the       *)
(*    others, s2n_iwf_rest, with the three ghost parts (tls_inv_abs,         *)
(*    tls_head_ok and the clause that the bytes sent are the whole wire when *)
(*    nothing is in flight), make the rest of the invariant                  *)
(*    (S2N_IWF_INV_SPLIT);                                                   *)
(*                                                                           *)
(*  - S2N_IWF_BLIND (a hypothesis of the lift; proved in                     *)
(*    s2n_imw_flush_blind_proof.ml by the owner of the invariant):           *)
(*    s2n_iwf_rest holds at every state whose memory agrees with that of     *)
(*    the entry outside the stack window of the call, the thread-local       *)
(*    block, the status blocked, errno, the region of the callbacks, the     *)
(*    flags word of the connection and the 8 bytes of the cursors of out     *)
(*    and the 8 bytes of the counter wire_bytes_out, if the flags word has   *)
(*    the value of the entry (a failed send may set a flag of it);           *)
(*                                                                           *)
(* The statement of the lift has the hypothesis that the handshake is not    *)
(* complete (as WRITE_HEADER has): with both Finished messages in the trace  *)
(* the secrets may still be in the window form of s2n_drv_secrets, which     *)
(* s2n_srv_int2 (the invariant of the blocked outcome) does not allow, and a *)
(* message in flight leaves bytes pending.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_fair_wb_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__out"; "s2n_connection__out__read_cursor";
   "s2n_connection__wire_bytes_out"; "s2n_connection__wire_bytes_in";
   "s2n_connection__header_in"; "s2n_connection__buffer_in";
   "s2n_connection__in"; "s2n_connection__alert_in";
   "s2n_connection__handshake__io"; "s2n_connection__early_data_state";
   "s2n_connection__secure"; "s2n_connection__initial";
   "s2n_connection__server"; "s2n_connection__client"];;

(* ---- the callee with the counter after a failed flush ------------------- *)

(* the callee: the fair statement of the flush with one more conjunct in    *)
(* its failed outcome, the counter wire_bytes_out is the old value plus the  *)
(* m bytes sent (the committed statements do not give it); the statement     *)
(* and its proof are those of s2n_iow_flush_fair_wb_spec.ml and              *)
(* s2n_iow_flush_fair_proof.ml                                               *)

let S2N_IWF_FLUSH_FAIR_WB_STMT =
  S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_IWF_FLUSH_FAIR_WB =
  S2N_IOW_FLUSH_FAIR_WB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ---- the invariant of the drivers in two parts -------------------------- *)

(* the counter of the bytes written, as s2n_int_misc has it *)
let s2n_iwf_wbo = new_definition
 `s2n_iwf_wbo (conn:int64) (g:tls_ghost) (s:armstate) <=>
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_out))) s) =
    LENGTH (tls_g_S g) MOD 2 EXP 64`;;

let s2n_iwf_misc = new_definition
 `s2n_iwf_misc (conn:int64) (g:tls_ghost) (s:armstate) <=>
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

let S2N_IWF_MISC_SPLIT = prove
 (`!(conn:int64) (g:tls_ghost) (s:armstate).
     s2n_int_misc conn g s <=> s2n_iwf_misc conn g s /\ s2n_iwf_wbo conn g s`,
  REWRITE_TAC[s2n_int_misc; s2n_iwf_misc; s2n_iwf_wbo; LET_DEF; LET_END_DEF]
    THEN
  CONV_TAC TAUT);;

let s2n_iwf_bufs = new_definition
 `s2n_iwf_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
              (s:armstate) <=>
    ALL (\off. s2n_int_stuffer (word_add conn (word off)) live h s)
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__alert_in;
         s2n_connection__handshake__io] /\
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

let S2N_IWF_BUFS_SPLIT = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s <=>
     s2n_iwf_bufs conn live h s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__out)) live h s`,
  REWRITE_TAC[s2n_int_bufs; s2n_iwf_bufs; ALL] THEN CONV_TAC TAUT);;

let s2n_iwf_outk = new_definition
 `s2n_iwf_outk (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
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

let s2n_iwf_outi = new_definition
 `s2n_iwf_outi (pc:num) (conn:int64) (s:armstate) <=>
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
           (word_add ini (word s2n_crypto_parameters__cipher_suite))) s =
         word(pc + data_s2n_null_cipher_suite) /\
         read (memory :> bytes64
           (word_add ini
             (word s2n_crypto_parameters__server_sequence_number))) s =
         word 0) /\
    read (memory :> bytes64
      (word_add ini (word s2n_crypto_parameters__cipher_suite))) s =
    word(pc + data_s2n_null_cipher_suite)`;;

let S2N_IWF_OUT_SPLIT = prove
 (`!pc conn (live:H->(int64#num)list) (h:H) g s.
     s2n_int_out pc conn live h g s <=>
     s2n_iwf_outk conn live h g s /\ s2n_iwf_outi pc conn s`,
  REWRITE_TAC[s2n_int_out; s2n_iwf_outk; s2n_iwf_outi; LET_DEF;
              LET_END_DEF] THEN CONV_TAC TAUT);;

let s2n_iwf_keep = new_definition
 `s2n_iwf_keep (pc:num) (P:tls_prims) (conn:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_int_stuffer (word_add conn (word s2n_connection__out)) live h s /\
    s2n_iwf_wbo conn g s /\
    s2n_iwf_outk conn live h g s`;;

let s2n_iwf_rest = new_definition
 `s2n_iwf_rest (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_iwf_bufs conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_iwf_misc conn g s /\
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_fl g) s /\
    s2n_drv_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s /\
    s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_map P conn s /\
    s2n_iwf_outi pc conn s /\
    s2n_srv_heap conn live h s /\
    s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s /\
    (tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs conn s) /\
    s2n_srv_fl_pos conn (tls_g_tr g) (tls_g_fl g) s /\
    s2n_srv_io_ro conn g s`;;

let S2N_IWF_INV_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
     (tls_g_fl g = [] ==> tls_g_S g = tls_g_wire P g) /\
     s2n_iwf_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx live h g s /\
     s2n_iwf_keep pc P conn io iol inpf outpf live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_int_core; s2n_iwf_rest;
              s2n_iwf_keep; S2N_IWF_MISC_SPLIT; S2N_IWF_BUFS_SPLIT;
              S2N_IWF_OUT_SPLIT] THEN
  CONV_TAC TAUT);;

(* ---- assumed lemmas ----------------------------------------------------- *)

let S2N_IWF_BLIND_STMT =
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
    stackpointer (h:H) g (s:armstate).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     heap_repr h s /\
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
              P cfg conn recvf sendf rctx sctx io iol inpf outpf
              live h g s
     ==> s2n_hsl_blind
          (\s'. read (memory :> bytes32 conn) s' =
                 read (memory :> bytes32 conn) s
                 ==> s2n_iwf_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv
                       aeadv cipv kv P cfg conn recvf sendf rctx sctx live
                       h g s')
          [word_sub stackpointer (word(sk + n)),sk + n;
           tlsb,libs2n_tls_size; blocked,4; eloc,4; io,iol; conn,4;
           word_add conn (word s2n_connection__out__read_cursor),8;
           word_add conn (word s2n_connection__wire_bytes_out),8] s`;;

let () = if frees S2N_IWF_BLIND_STMT <> []
         then failwith "S2N_IWF_BLIND_STMT: free variables";;

let S2N_IWF_BLIND = assume_spec S2N_IWF_BLIND_STMT;;
