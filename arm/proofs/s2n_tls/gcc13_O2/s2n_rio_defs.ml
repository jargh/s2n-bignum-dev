(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PROOF OF s2n_handshake_read_io: the definitions and the small lemmas  *)
(* that the statements of its parts (s2n_rio_stmts_spec.ml) and the proofs   *)
(* of the parts share.                                                       *)
(*                                                                           *)
(* The statement of the function has the head invariant s2n_drv_head at the  *)
(* entry and, for each outcome of the call, the postcondition s2n_drv_rd_    *)
(* post. The proof cuts the code at labels; the parts are lemmas about the  *)
(* states at those labels, whose invariants are the ones below.              *)
(*                                                                           *)
(*  - s2n_rio_g1 g ty d p k: the ghost state after the record (type ty,      *)
(*    fragment d, protected or not p) has been read, with k bytes taken from *)
(*    the input: the record is in ri, nothing is left in rest, nothing is in *)
(*    flight. s2n_rio_gf g k: the failed state of the same bytes: the        *)
(*    record is the rest (read and not accepted); tls_step to it with the    *)
(*    outcome failed holds of every record that the read delivers.           *)
(*  - s2n_rio_acc g ty d: the record is one that the wire of tls13_server_   *)
(*    trace.ml accepts (tls_wire_in: a handshake record, a change_cipher_    *)
(*    spec record with the byte 1, an alert user_canceled after the          *)
(*    ServerHello); s2n_rio_wire P g1: its wire part holds of g1.            *)
(*  - s2n_rio_tie P g ty d p k: the tie between the bytes consumed and the   *)
(*    record, for EVERY record that the read delivers (accepted by the wire  *)
(*    or not): the rest of g and the k bytes taken from the input make the   *)
(*    record bytes: for a plaintext record, tls_record (ty,v,d) for some     *)
(*    legacy version v; for a protected one, a record that the client        *)
(*    handshake traffic key opens (tls_unprotect) at the sequence number of  *)
(*    the next protected record (s2n_rio_nprot of the records read before)   *)
(*    to the inner type ty and the fragment d. A record that the wire does   *)
(*    not accept (a change_cipher_spec record with another byte than 1) is   *)
(*    accepted by the image after some tails of handshake.io: the proof of   *)
(*    the tail shows the exit class of the bytes from this tie.              *)
(*  - s2n_rio_recm, s2n_rio_recc: the memory part and the internal part of   *)
(*    the invariant inside the call (s2n_drv_inv_mid) at the state with the  *)
(*    record in `in` (header_in complete, the fragment d unread, the         *)
(*    incomplete tail hb in handshake.io): the internal part depends on the  *)
(*    records read (the sequence number of the client): it holds only for    *)
(*    a record that the wire accepts. The memory part also has the facts of  *)
(*    the heap and the buffers that do not depend on the records read        *)
(*    (s2n_int_heap, s2n_int_bufs, s2n_int_hio): the callees of the tails    *)
(*    (s2n_stuffer_copy, the handler of the record) need them for every      *)
(*    record, accepted or not, and so does the blindness of the invariant    *)
(*    to the stack window (the pointers that the memory part reads are live  *)
(*    blocks: S2N_RIO_RECM_PARTS gives the shape and blobs facts).           *)
(*  - s2n_rio_rdf: the outcomes of the call of s2n_read_full_record that     *)
(*    return -1 (blocked on read, with the head invariant at the new ghost   *)
(*    state; failed, not of the type blocked, with the configuration kept:  *)
(*    s2n_cfg_ok and its block live, as the failed outcomes of the posts of  *)
(*    the drivers have them); s2n_rio_rdok: the outcome                      *)
(*    that returns 0 with a record in `in` (the type is stored at the        *)
(*    record_type variable and the flag isSSLv2 is 0, on the stack of the    *)
(*    caller: stackpointer is that of the entry of the function).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_read_io_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;

(* ------------------------------------------------------------------------- *)
(* The ghost states of a record that has been read.                          *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_g1 = new_definition
 `s2n_rio_g1 (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num)
    : tls_ghost =
    TlsGhost (tls_g_ss g) (tls_g_tr g) []
             (APPEND (tls_g_ri g) [TlsRec ty d p]) (tls_g_ro g)
             (APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)))
             [] (tls_g_S g)
             (SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g))`;;

let s2n_rio_gf = new_definition
 `s2n_rio_gf (g:tls_ghost) (k:num) : tls_ghost =
    TlsGhost (tls_g_ss g) (tls_g_tr g) [] (tls_g_ri g) (tls_g_ro g)
             (APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)))
             (APPEND (tls_g_rest g) (SUB_LIST(0,k) (tls_g_inp g)))
             (tls_g_S g)
             (SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g))`;;

let s2n_rio_acc = new_definition
 `s2n_rio_acc (g:tls_ghost) (ty:byte) (d:byte list) <=>
    ty = word 22 \/ ty = word 20 /\ d = [word 1] \/
    ty = word 21 /\ LENGTH d = 2 /\ EL 1 d = word 90 /\
    tls_sent_sh (tls_ev_msgs (tls_g_tr g))`;;

let s2n_rio_wire = new_definition
 `s2n_rio_wire (P:tls_prims) (g:tls_ghost) <=>
    tls_wire_in P (tls_ms_suite (tls_ev_msgs (tls_g_tr g))) (tls_g_ss g)
      (tls_sh_prefix (tls_ev_msgs (tls_g_tr g))) 0 (tls_g_ri g)
      (tls_g_R g) /\
    tls_ri_epochs (tls_sent_sh (tls_ev_msgs (tls_g_tr g))) (tls_g_ri g)`;;

(* The number of protected records of a list: the sequence number of the    *)
(* next protected record (tls_wire_in numbers them from 0).                  *)

let s2n_rio_nprot = define
 `(s2n_rio_nprot ([]:tls_rec list) = 0) /\
  (s2n_rio_nprot (CONS (TlsRec t d prot) rs) =
     (if prot then 1 else 0) + s2n_rio_nprot rs)`;;

(* The record that the read delivered, as bytes: for every record, accepted *)
(* by the wire or not.                                                       *)

let s2n_rio_tie = new_definition
 `s2n_rio_tie (P:tls_prims) (g:tls_ghost) (ty:byte) (d:byte list)
    (p:bool) (k:num) <=>
    (~p ==> ?v. APPEND (tls_g_rest g) (SUB_LIST(0,k) (tls_g_inp g)) =
                tls_record (ty,v,d)) /\
    (p ==> tls_unprotect (tls_p_OPEN P)
             (tls_suite_aead (tls_ms_suite (tls_ev_msgs (tls_g_tr g))))
             (tls_c_hs_key P (tls_ms_suite (tls_ev_msgs (tls_g_tr g)))
                (tls_g_ss g) (tls_sh_prefix (tls_ev_msgs (tls_g_tr g))))
             (tls_c_hs_iv P (tls_ms_suite (tls_ev_msgs (tls_g_tr g)))
                (tls_g_ss g) (tls_sh_prefix (tls_ev_msgs (tls_g_tr g))))
             (s2n_rio_nprot (tls_g_ri g))
             (APPEND (tls_g_rest g) (SUB_LIST(0,k) (tls_g_inp g))) ty d)`;;

(* ------------------------------------------------------------------------- *)
(* The invariant inside the call after a record has been read into `in`.    *)
(* ------------------------------------------------------------------------- *)

(* The facts of the shape of the connection that the tails of the read     *)
(* driver need for every record (the invariant has them in s2n_int_shape,   *)
(* s2n_int_blobs and s2n_int_misc, which are inside recc and so only for    *)
(* the records that the wire accepts): the stuffer alert_in is a view of the *)
(* 2 bytes of the connection and is not growable (the call of the alert     *)
(* fragment), header_in is a view of its 5 bytes (the wipe of the record),  *)
(* and a protocol version established means that the ServerHello is in the  *)
(* trace (whether an ignored alert is user_canceled after the ServerHello). *)
(* None depends on the records read, and the read writes none of them.      *)

let s2n_rio_recx = new_definition
 `s2n_rio_recx (conn:int64) (tr:tls_ev list) (s:armstate) <=>
    read (memory :> bytes64
      (word_add conn (word s2n_connection__alert_in))) s =
    word_add conn (word s2n_connection__alert_in_data) /\
    read (memory :> bytes32
      (word_add conn (word (s2n_connection__alert_in + 8)))) s = word 2 /\
    ~bit 1 (read (memory :> bytes8
              (word_add conn (word (s2n_connection__alert_in + 36)))) s) /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__header_in))) s =
    word_add conn (word s2n_connection__header_in_data) /\
    read (memory :> bytes32
      (word_add conn (word (s2n_connection__header_in + 8)))) s = word 5 /\
    (~(read (memory :> bytes8
          (word_add conn
            (word s2n_connection__actual_protocol_version_established))) s =
       word 0)
     ==> tls_sent_sh (tls_ev_msgs tr))`;;

let s2n_rio_recm = new_definition
 `s2n_rio_recm (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (hb:byte list) (d:byte list) (s:armstate) <=>
    tls_hs_incomplete hb /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_drv_mem_mid pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_ri g) d s /\
    s2n_srv_pos_ok conn s /\
    s2n_srv_hs_in conn hb s /\
    s2n_srv_heap conn live h s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_bufs conn live h s /\
    s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_rio_recx conn (tls_g_tr g) s`;;

let s2n_rio_recc = new_definition
 `s2n_rio_recc (pc:num) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_drv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
      s`;;

(* The facts of the heap and the buffers that the internal part of the      *)
(* invariant inside the call has and the memory part has for every record.   *)

(* the facts of recx from the parts of the invariant that have them, the     *)
(* flight being empty (the established byte: s2n_int_misc)                   *)

let S2N_RIO_RECX_OF_PARTS = prove
 (`!conn live (h:H) (g:tls_ghost) s.
     s2n_int_shape conn s /\ s2n_int_blobs conn live h s /\
     s2n_int_misc conn g s /\ tls_g_fl g = []
     ==> s2n_rio_recx conn (tls_g_tr g) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rio_recx; s2n_int_shape; s2n_int_blobs; s2n_int_misc;
              LET_DEF; LET_END_DEF; ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[APPEND_NIL] THEN
  ASM_MESON_TAC[APPEND_NIL]);;

let S2N_RIO_INT_CORE_PARTS = prove
 (`!pc ka kl mds mdr blkv aeadv (cipv:num->int64->C option) kv P cfg conn
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
       s
     ==> s2n_int_heap pc cfg conn live h
           (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
         s2n_int_bufs conn live h s /\
         s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_int_core] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RIO_INT_CORE_RECX = prove
 (`!pc ka kl mds mdr blkv aeadv (cipv:num->int64->C option) kv P cfg conn
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
       s /\ tls_g_fl g = []
     ==> s2n_rio_recx conn (tls_g_tr g) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_RIO_RECX_OF_PARTS THEN
  EXISTS_TAC `live:H->(int64#num)list` THEN
  EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `s2n_drv_int_core pc ka kl mds mdr blkv aeadv
                (cipv:num->int64->C option) kv P cfg conn
                (live:H->(int64#num)list) (h:H) g s` THEN
  REWRITE_TAC[s2n_drv_int_core; s2n_int_heap] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_RIO_RECM_PARTS = prove
 (`!pc imp hs12 sm12 pkv ka kl cfg conn recvf sendf rctx sctx io iol inpf
    outpf (live:H->(int64#num)list) (h:H) g hb d s.
     s2n_rio_recm pc imp hs12 sm12 pkv ka kl cfg conn recvf sendf rctx sctx
       io iol inpf outpf live h g hb d s
     ==> s2n_int_bufs conn live h s /\ s2n_int_shape conn s /\
         s2n_int_blobs conn live h s /\
         s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rio_recm; s2n_int_heap] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RIO_INV_MID_REC = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g hb d s.
     s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
       cfg conn recvf sendf rctx sctx io iol inpf outpf live h g hb d s /\
     s2n_srv_pos_ok conn s <=>
     tls_g_fl g = [] /\ tls_g_rest g = [] /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F) /\
     s2n_rio_recm pc imp hs12 sm12 pkv ka kl cfg conn recvf sendf rctx sctx
       io iol inpf outpf live h g hb d s /\
     s2n_rio_recc pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv_mid; s2n_rio_recm; s2n_rio_recc] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if has_const_named "s2n_drv_int_core" (concl th) &&
         not(is_conj (concl th))
      then FIRST_ASSUM(fun fl ->
             if concl fl = `tls_g_fl g = ([]:tls_ev list)`
             then ASSUME_TAC(MATCH_MP S2N_RIO_INT_CORE_RECX (CONJ th fl))
             else NO_TAC)
      else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if has_const_named "s2n_drv_int_core" (concl th) &&
         not(is_conj (concl th))
      then MP_TAC(MATCH_MP S2N_RIO_INT_CORE_PARTS th) else NO_TAC) THEN
    STRIP_TAC;
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         EXISTS_TAC `st:tls_server_state` THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The outcomes of the call of s2n_read_full_record from the head state.     *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_rdf = new_definition
 `s2n_rio_rdf (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (conn:int64) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (tlsb:int64) (eloc:int64) (io:int64)
    (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (g:tls_ghost) (g':tls_ghost) (h':H) (s:armstate) <=>
    heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
    s2n_srv_env pc imp hs12 sm12 s /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g' /\
    ((read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
      word S2N_ERR_IO_BLOCKED /\
      read (memory :> bytes32 eloc) s = word 11 /\
      tls_step P cfg fair_r fair_w g g' OcBlockedRead /\
      tls_g_ss g' = tls_g_ss g /\ tls_g_tr g' = tls_g_tr g /\
      tls_g_ri g' = tls_g_ri g /\ tls_g_ro g' = tls_g_ro g /\
      tls_g_S g' = tls_g_S g /\
      s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
        P cfg conn recvf sendf rctx sctx io iol inpf outpf live h' g' s) \/
     (~s2n_drv_blocked_type
        (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s) /\
      tls_step P cfg fair_r fair_w g g' OcFailed /\
      s2n_cfg_ok pc conn s /\
      s2n_cfg_rel pkv ka kl conn cfg s /\
      s2n_srv_heap conn live h' s /\
      s2n_int_heap pc cfg conn live h'
        (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
      MEM (read (memory :> bytes64
             (word_add conn (word s2n_connection__config))) s,
           s2n_config_size) (live h')))`;;

let S2N_RIO_RD_POST_OF_RDF = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf
    outpf (heap_repr:H->armstate->bool) (live:H->(int64#num)list) g g'
    (h':H) s.
     s2n_rio_rdf pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf outpf
       heap_repr live g g' h' s /\
     read X0 s = word 0xffffffff
     ==> s2n_drv_rd_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
           kv P cfg fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol
           inpf outpf heap_repr live g g' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rio_rdf; s2n_drv_rd_post] THEN
  STRIP_TAC THEN EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[]);;

let s2n_rio_rdok = new_definition
 `s2n_rio_rdok (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (conn:int64) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (io:int64)
    (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (stackpointer:int64) (g:tls_ghost) (ty:byte) (d:byte list) (p:bool)
    (k:num) (hb:byte list) (h':H) (s:armstate) <=>
    heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
    k <= LENGTH (tls_g_inp g) /\ 0 < k /\
    read (memory :> bytes32 (word_sub stackpointer (word 36))) s = word 0 /\
    read (memory :> bytes8 (word_sub stackpointer (word 37))) s = ty /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__in__read_cursor))) s = word 0 /\
    hb = tls_g_hb g /\
    s2n_rio_tie P g ty d p k /\
    tls_step P cfg fair_r fair_w g (s2n_rio_gf g k) OcFailed /\
    s2n_rio_recm pc imp hs12 sm12 pkv ka kl cfg conn recvf sendf rctx sctx
      io iol inpf outpf live h' (s2n_rio_g1 g ty d p k) hb d s /\
    (s2n_rio_acc g ty d
     ==> s2n_rio_wire P (s2n_rio_g1 g ty d p k) /\
         s2n_rio_recc pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           (s2n_rio_g1 g ty d p k) s)`;;

(* ------------------------------------------------------------------------- *)
(* Facts of the head invariant that every part uses: the configuration has   *)
(* QUIC off, the connection and the configuration are live blocks (so apart  *)
(* from everything that the regions of the allocator are apart from, the     *)
(* stack window included), and the GOT slot of __tls_get_addr.               *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_HEAD_QUIC = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> ~bit 2 (read (memory :> bytes8 conn) s) /\
         ~bit 1 (read (memory :> bytes8
                 (read (memory :> bytes64 (word_add conn (word 8))) s)) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_head; s2n_drv_inv; s2n_drv_core; s2n_drv_mem;
              s2n_cfg_ok; LET_DEF; LET_END_DEF; WORD_ADD_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RIO_LIVE_REGION = prove
 (`!regions align heap_repr live alloc free (h:H) (s:armstate)
    (p:int64) (n:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> EX (contained (p,n)) regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`] o check (fun th ->
     can (find_term (fun t -> is_const t && fst(dest_const t) = "PAIRWISE"))
         (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(p:int64,n:num)`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let S2N_RIO_LIVE_APART = prove
 (`!regions align heap_repr live alloc free (h:H) (s:armstate)
    (p:int64) (n:num) (y:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\
     ALL (nonoverlapping y) regions
     ==> nonoverlapping (p,n) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s:armstate`; `p:int64`; `n:num`] S2N_RIO_LIVE_REGION) THEN
  ASM_REWRITE_TAC[]);;

let S2N_RIO_HEAD_MEMS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> MEM (conn,s2n_connection_size) (live h) /\
         MEM (read (memory :> bytes64 (word_add conn (word 8))) s,
              s2n_config_size) (live h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_head; s2n_drv_inv; s2n_drv_core; s2n_drv_int_core;
              s2n_srv_heap; s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  MESON_TAC[]);;

let S2N_RIO_HEAD_APART = prove
 (`!regions align heap_repr live alloc free pc imp hs12 sm12 pkv ka kl mds mdr
    blkv aeadv (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx
    io iol inpf outpf (h:H) g s (y:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     ALL (nonoverlapping y) regions
     ==> nonoverlapping (conn,s2n_connection_size) y /\
         nonoverlapping (read (memory :> bytes64 (word_add conn (word 8))) s,
                         s2n_config_size) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL S2N_RIO_HEAD_MEMS) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC S2N_RIO_LIVE_APART THEN
  MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_RIO_RDF_GOT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf
    outpf (heap_repr:H->armstate->bool) (live:H->(int64#num)list) g g'
    (h':H) s.
     s2n_rio_rdf pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fair_r fair_w conn recvf sendf rctx sctx tlsb eloc io iol inpf outpf
       heap_repr live g g' h' s
     ==> read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr"`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rio_rdf] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  FIRST_ASSUM(fun th ->
    ACCEPT_TAC(CONJUNCT1(MATCH_MP S2N_HSL_ENV_GOT th))));;
