(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The repaired contracts of the handlers of the change_cipher_spec records  *)
(* (s2n_hs_ccs_send_contract_rep, s2n_hs_ccs_recv_contract_rep: those of     *)
(* toplevel_handlers.ml, _in, with the extra conjuncts of the precondition   *)
(* that the lifts of the committed theorems of s2n_ccs_send and              *)
(* s2n_basic_ccs_recv need, each a definition of its own) and what they use. *)
(*                                                                           *)
(* The extra conjuncts (the contracts _in are not provable without them):    *)
(*                                                                           *)
(*  F1 tls_srv_next_event (tls_g_tr g) SendChangeCipherSpec (s2n_hsl_abs.ml) *)
(*     send contract only: the abstract machine allows the server to send a  *)
(*     change_cipher_spec record next, which the driver knows from the       *)
(*     position in the tables. The postcondition has the record in flight    *)
(*     and the view of the bytes read and written needs the window of RFC    *)
(*     8446, 5 (no record before the first ClientHello): ~tls_inv_abs for    *)
(*     the empty trace (TLS_CCS_FIRST_ILLEGAL), so that _in is false at a    *)
(*     state of the first position.                                          *)
(*  F2 s2n_hsl_hio_ok conn live h tr s: handshake.io owns its blob (the bit  *)
(*     alloced), a block of the allocator that is not the connection, with   *)
(*     room for the four bytes of a header once a message is in the trace,   *)
(*     and for the header and the body of the largest Finished (4 + 48 = 52: *)
(*     the blob of a stuffer that has held a ClientHello does not shrink     *)
(*     before the handshake is complete, when no handler is called any more; *)
(*     the Finished handlers exclude a full growable stuffer).               *)
(*     The committed theorems need the blob apart from the connection, the   *)
(*     stack and the image, and (ccs_send) room for the byte (they exclude   *)
(*     a stuffer that is full and growable); s2n_int_stuffer only says that  *)
(*     a stuffer with the bit alloced has a NULL or live blob.               *)
(*  F3 s2n_hsl_blind (\s'. s2n_hsl_rest ... g s') W s: the part of the       *)
(*     invariant that the handler does not describe (the memory part and the *)
(*     internal part without the stuffer handshake.io, and the ties of the   *)
(*     callbacks' region and the heap part) holds at every state whose       *)
(*     memory agrees with that of s outside the regions W of the footprint   *)
(*     of the handler (the stack window, the TLS block and the bytes of the  *)
(*     stuffer that the handler writes): the heap part of the invariant      *)
(*     (the objects that the pointers of the connection reach are apart from *)
(*     the blob of handshake.io and the application's configuration is apart *)
(*     from the regions) is to give a lemma with this conclusion.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_handlers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_abs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__io"; "s2n_connection__handshake__io__alloced";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection_size"];;

(* ------------------------------------------------------------------------- *)
(* The invariant without the stuffer handshake.io among the six stuffers of  *)
(* s2n_int_bufs: s2n_int_bufs is the conjunction of this and the stuffer.    *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_int_bufs_nohio = new_definition
 `s2n_hsl_int_bufs_nohio (conn:int64) (live:H->(int64#num)list) (h:H)
              (s:armstate) <=>
    ALL (\off. s2n_int_stuffer (word_add conn (word off)) live h s)
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out; s2n_connection__alert_in] /\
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

let S2N_HSL_INT_BUFS_SPLIT = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s <=>
     s2n_hsl_int_bufs_nohio conn live h s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
                     live h s`,
  REWRITE_TAC[s2n_int_bufs; s2n_hsl_int_bufs_nohio; ALL] THEN
  CONV_TAC TAUT);;

let s2n_hsl_int_core_nohio = new_definition
 `s2n_hsl_int_core_nohio (pc:num) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_hsl_int_bufs_nohio conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_misc conn g s /\
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_fl g) s /\
    s2n_int_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s`;;

let S2N_HSL_INT_CORE_SPLIT = prove
 (`!(pc:num) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate).
     s2n_srv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h
                      g s <=>
     s2n_hsl_int_core_nohio pc ka kl mds mdr blkv aeadv cipv kv P cfg conn
                            live h g s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
                     live h s /\
     s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s`,
  REWRITE_TAC[s2n_srv_int_core; s2n_hsl_int_core_nohio;
              S2N_HSL_INT_BUFS_SPLIT] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* What of the invariant a handler does not describe: the memory part, and   *)
(* the internal part without the stuffer handshake.io.                       *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_rest = new_definition
 `s2n_hsl_rest (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem_in pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_ri g) (tls_g_rest g) s /\
    s2n_hsl_int_core_nohio pc ka kl mds mdr blkv aeadv cipv kv P cfg conn
      live h g s /\
    s2n_srv_heap conn live h s`;;

let S2N_HSL_INV_SPLIT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     tls_inv_abs P cfg g /\
     s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
                     live h s /\
     s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s`,
  REWRITE_TAC[s2n_srv_inv_send_in; s2n_hsl_rest; S2N_HSL_INT_CORE_SPLIT] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* A change_cipher_spec record of the server in flight changes none of the   *)
(* parts of the internal part: the messages are those of the trace and the   *)
(* transcript hashed is that of the trace.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ABSORBED_CCS = prove
 (`!H ms r. s2n_absorbed H ms [EvCcs r] = s2n_absorbed H ms []`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_ABSORBED_NIL] THEN MATCH_MP_TAC S2N_ABSORBED_NOMSG THEN
  REWRITE_TAC[s2n_fl_msg]);;

let S2N_HSL_INT_CORE_NOHIO_CCS = prove
 (`!(pc:num) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H)
    (ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
    (R:byte list) (rest:byte list) (S:byte list) (inp:byte list)
    (s:armstate).
     s2n_hsl_int_core_nohio pc ka kl mds mdr blkv aeadv cipv kv P cfg conn
       live h (TlsGhost ss tr [EvCcs F] ri ro R rest S inp) s <=>
     s2n_hsl_int_core_nohio pc ka kl mds mdr blkv aeadv cipv kv P cfg conn
       live h (TlsGhost ss tr [] ri ro R rest S inp) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp; APPEND_NIL;
              TLS_EV_MSGS_APPEND_CCS; tls_g_out; tls_g_wire] THEN
  REWRITE_TAC[tls_srv_wire; TLS_EV_MSGS_APPEND_CCS; s2n_int_misc;
              s2n_int_noprot;
              s2n_int_out; s2n_int_hashes; s2n_int_kex; s2n_rel_hash_fl;
              S2N_ABSORBED_CCS; tls_ev_msgs;
              S2N_ABSORBED_NIL; s2n_fl_msg; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
              APPEND_NIL]);;

let S2N_HSL_REST_CCS = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H)
    (ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
    (R:byte list) (rest:byte list) (S:byte list) (inp:byte list)
    (s:armstate).
     s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h
       (TlsGhost ss tr [EvCcs F] ri ro R rest S inp) s <=>
     s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h
       (TlsGhost ss tr [] ri ro R rest S inp) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_rest; S2N_HSL_INT_CORE_NOHIO_CCS; tls_g_tr; tls_g_ri;
              tls_g_rest; tls_g_inp; tls_g_S]);;

(* ------------------------------------------------------------------------- *)
(* F2: the stuffer handshake.io owns its blob, a block of the allocator that *)
(* is not the connection, with room for the 4 bytes of a header once a       *)
(* message is in the trace.                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_hio_ok = new_definition
 `s2n_hsl_hio_ok (conn:int64) (live:H->(int64#num)list) (h:H)
                 (tr:tls_ev list) (s:armstate) <=>
    let hdata = read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__io__blob__data))) s
    and hsize = val(read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__io__blob__size))) s)
    and hflags = read (memory :> bytes8
          (word_add conn (word s2n_connection__handshake__io__alloced))) s in
    bit 0 hflags /\ MEM (hdata,hsize) (live h) /\ ~(hdata = conn) /\
    (~(tr = []) ==> 4 <= hsize) /\ (~(tr = []) ==> 52 <= hsize) /\
    ~(tls_nfin (tls_ev_msgs tr) = 2)`;;

(* The ownership and the room that the handlers need are given by the       *)
(* conjunct s2n_int_hio of the invariant (toplevel_internal.ml) until the    *)
(* handshake is complete: the blob has at least 17413 bytes. s2n_hsl_hio_ok  *)
(* also says that the handshake is not complete (a handler is called only    *)
(* for a message that the machine allows next, and none follows the          *)
(* Finished of the client): with it the lifts keep s2n_int_hio.              *)

let S2N_HSL_HIO_OK_OF_INT_HIO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (tr:tls_ev list)
    (s:armstate).
     s2n_int_hio conn live h (tls_ev_msgs tr) s /\
     ~(tls_nfin (tls_ev_msgs tr) = 2)
     ==> s2n_hsl_hio_ok conn live h tr s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC THEN ASM_ARITH_TAC];
    ASM_MESON_TAC[]]);;

(* A handler that writes the stuffer handshake.io (the cursors, the high     *)
(* water mark, the bytes, the flags byte but for its bits 0 and 1) but       *)
(* leaves the data pointer, the size, the allocated size and the growable    *)
(* flag of its blob alone keeps s2n_int_hio: for the messages of the call    *)
(* (the lifts: the message of the handler is in flight, not in the trace),   *)
(* and for the messages with one more (the absorption of the message by a    *)
(* driver), when the handshake is not complete before (s2n_hsl_hio_ok) and   *)
(* has a message.                                                            *)

let S2N_HSL_INT_HIO_KEEP = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate) (s':armstate).
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s /\
     (bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s) /\
      bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s)
      ==> bit 0 (read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__io__alloced))) s') /\
          bit 1 (read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__io__alloced))) s')) /\
     s2n_int_hio conn live h ms s
     ==> s2n_int_hio conn live h ms s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [e1;e2;e3;e4;fl;b0;b1;d] ->
        REWRITE_TAC[e1;e2;e3;e4] THEN
        ACCEPT_TAC(let m = MP fl (CONJ b0 b1) in
                   CONJ (CONJUNCT1 m) (CONJ (CONJUNCT2 m) d))
    | _ -> failwith "S2N_HSL_INT_HIO_KEEP"));;

let S2N_HSL_INT_HIO_APPEND = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (m:byte list) (s:armstate) (s':armstate).
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s /\
     (bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s) /\
      bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s)
      ==> bit 0 (read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__io__alloced))) s') /\
          bit 1 (read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__io__alloced))) s')) /\
     s2n_int_hio conn live h ms s /\ ~(tls_nfin ms = 2) /\ ~(ms = [])
     ==> s2n_int_hio conn live h (APPEND ms [m]) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [e1;e2;e3;e4;fl;b0;b1;d;nf;nn] ->
        let m = MP fl (CONJ b0 b1) in
        REWRITE_TAC[e1;e2;e3;e4] THEN MAP_EVERY ASSUME_TAC [nf;nn] THEN
        CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1 m); ALL_TAC] THEN
        CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT2 m); ALL_TAC] THEN
        DISJ1_TAC THEN
        DISJ_CASES_THEN2 STRIP_ASSUME_TAC
          (fun c2 -> CONTR_TAC(MP (NOT_ELIM nf) (CONJUNCT1 c2))) d THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `HD(APPEND ms [m]) = HD(ms:(byte list)list)`
          SUBST1_TAC THENL
         [UNDISCH_TAC `~(ms:(byte list)list = [])` THEN
          STRUCT_CASES_TAC(ISPEC `ms:(byte list)list` list_CASES) THEN
          REWRITE_TAC[APPEND; HD; NOT_CONS_NIL];
          FIRST_ASSUM(fun th ->
            ACCEPT_TAC(MP th (ASSUME `~(ms:(byte list)list = [])`)))]
    | _ -> failwith "S2N_HSL_INT_HIO_APPEND"));;

(* ------------------------------------------------------------------------- *)
(* F3: J holds at every state whose memory agrees with that of s outside    *)
(* the regions W of the footprint of a handler (to be replaced by a lemma of *)
(* the heap part).                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_blind = new_definition
 `s2n_hsl_blind (J:armstate->bool) (W:(int64#num)list) (s:armstate) <=>
    !s'. (!a:int64. ALL (nonoverlapping (a,1)) W
                    ==> read (memory :> bytes8 a) s' =
                        read (memory :> bytes8 a) s)
         ==> J s'`;;

(* ------------------------------------------------------------------------- *)
(* WHAT A SEND HANDLER KEEPS (the review of the statements of the send       *)
(* side). The driver calls s2n_flush, which empties the output stuffer out,  *)
(* then a send handler, then writes the header of the message and calls      *)
(* s2n_handshake_message_send, which needs room in out for the first record  *)
(* after the bytes that are pending in it (none: the write cursor is 0) and  *)
(* dispatches on whether out has a buffer (the first record of the           *)
(* handshake allocates it). The postcondition of the contract of a send      *)
(* handler (s2n_srv_inv_send_in, s2n_srv_io_hmsg) says nothing of the        *)
(* cursors and the pointer of out, so that the values that the flush left    *)
(* could not be carried across the handler. s2n_hsl_keepo conn s is the      *)
(* list of the fields of out as numbers: the data pointer, the size, the     *)
(* allocated size, the growable byte, the read and write cursors, the high   *)
(* water mark and the flags byte, then the three words of the handshake      *)
(* state (D9): the handshake type (conn + 2028), the message number (conn +  *)
(* 2032) and the state machine (conn + 2060), then the five words of the     *)
(* input side that s2n_srv_in_rel reads (D10): the write cursor of header_in *)
(* (conn + 1660), the data pointer of `in` (conn + 1712), its read and write *)
(* cursors (conn + 1736, 1740) and the read cursor of buffer_in (conn +      *)
(* 1696), then the status of the record (D6 of D1b-xi: in_status, conn +     *)
(* 1792), each as a number (a 32-bit value, the pointer 64-bit). The         *)
(* contract has a ghost kepto, the value at the entry (a conjunct of the     *)
(* precondition), and says that it is the value at the return when the       *)
(* handler succeeds (the handlers write neither out nor the other nine       *)
(* words: they are outside their footprints). The lemmas of s2n_hsl_keep.ml  *)
(* give the field equalities and what the driver needs from them.            *)
(*                                                                           *)
(* WHY THE THREE WORDS (D9, found by the proof of the write pass). The code  *)
(* after a send handler reads them: the entry of the table of the state      *)
(* machine of the event of the message, the header of the message, the test  *)
(* of the loop and the advance of the message number. The postcondition of   *)
(* the contract (s2n_srv_inv_send_in) only relates them to the trace         *)
(* (s2n_rel_progress: the trace of a ClientHello alone is related to the     *)
(* type 35 and to the type 51 alike), so the values that the driver read     *)
(* before the call could not be carried across it. The receive contracts     *)
(* do not have this: the handler of the ClientHello writes the three words   *)
(* (they use s2n_hsl_keepv, which does not read them).                       *)
(*                                                                           *)
(* WHY THE FIVE WORDS OF THE INPUT SIDE (D10, found by the proof of the      *)
(* write pass). The invariant of the driver (s2n_drv_inv) has, besides what  *)
(* s2n_srv_inv_send_in has, the pending input equal to the bytes of the      *)
(* ghost (s2n_srv_pending_in conn s = tls_g_rest g), the relation of the     *)
(* cursors of header_in, `in` and buffer_in (s2n_srv_in_rel) and the         *)
(* position of a head state (s2n_srv_pos_ok, a function of the state         *)
(* machine and the message number): the postcondition of a send handler says *)
(* of the input side only that the pending input is the bytes of the ghost   *)
(* or that a record has been consumed (s2n_srv_pending_in_h), because the    *)
(* frame has the connection in it. A handler does not touch the input side;  *)
(* the equality of the lists at the entry and at the return gives            *)
(* S2N_HSL_KEEPO_IN_REL, S2N_HSL_KEEPO_POS_OK and, with the pending input at *)
(* the entry, S2N_HSL_KEEPO_PENDING_IN (the header_in write cursor is the    *)
(* same, so the case of a consumed record, which needs the cursor 5, is      *)
(* excluded when the pending input at the entry is empty).                   *)
(*                                                                           *)
(* WHY THE STATUS OF THE RECORD (D6 of D1b-xi, found by the proof of the     *)
(* write pass). The head form of the invariant (s2n_srv_mem, s2n_drv_mem)    *)
(* says that no record is in progress (s2n_srv_in_status: in_status is 0).   *)
(* The invariant inside a call (s2n_srv_mem_in) does not say it: it is       *)
(* shared with the receive handlers, which are called with the status 1 (the *)
(* record is in `in`). A send handler neither reads nor writes the status    *)
(* (none of the 110 functions that the senders reach by direct calls         *)
(* accesses conn + 1792; on the dumps of the handlers it is 0 at the entry   *)
(* and at the return of every send), so that the driver has the head form    *)
(* again after the call from the one before it: S2N_HSL_KEEPO_IN_STATUS.     *)
(*                                                                           *)
(* D1b-xii (a228): the data pointer of buffer_in (conn + 1672) and its write *)
(* cursor (conn + 1700) are the last two elements (17 and 18): the last      *)
(* conjunct of s2n_srv_in_rel (a complete header means a block of buffer_in  *)
(* and nothing unread beyond the record) reads them, so that the head form   *)
(* after a send handler needs them kept (S2N_HSL_KEEPO_BUFIN).               *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_keepo = new_definition
 `s2n_hsl_keepo (conn:int64) (s:armstate) : num list =
    [val(read (memory :> bytes64
       (word_add conn (word s2n_connection__out__blob__data))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__out__blob__size))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__out__blob__allocated))) s);
     val(read (memory :> bytes8
       (word_add conn (word s2n_connection__out__blob__growable))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__out__read_cursor))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__out__write_cursor))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__out__high_water_mark))) s);
     val(read (memory :> bytes8
       (word_add conn (word s2n_connection__out__alloced))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__handshake__handshake_type))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__handshake__message_number))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__handshake__state_machine))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__header_in__write_cursor))) s);
     val(read (memory :> bytes64
       (word_add conn (word s2n_connection__in__blob__data))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__in__read_cursor))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__in__write_cursor))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__buffer_in__read_cursor))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__in_status))) s);
     val(read (memory :> bytes64
       (word_add conn (word s2n_connection__buffer_in__blob__data))) s);
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__buffer_in__write_cursor))) s)]`;;

(* ------------------------------------------------------------------------- *)
(* The repaired contracts.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_hs_ccs_send_contract_rep = new_definition
 `s2n_hs_ccs_send_contract_rep (off:num) (n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g (kepto:num list).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [] /\
     tls_srv_next_event (tls_g_tr g) SendChangeCipherSpec
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g s /\
               s2n_srv_io_msg conn [] s /\
               s2n_hsl_hio_ok conn live h (tls_g_tr g) s /\
               s2n_hsl_blind
                (\s'. s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv
                        aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol
                        inpf outpf live h g s')
                [word_sub stackpointer (word(sk + n)),sk + n;
                 tlsb,libs2n_tls_size;
                 read (memory :> bytes64
                        (word_add conn
                          (word s2n_connection__handshake__io__blob__data))) s,
                 1;
                 word_add conn
                   (word s2n_connection__handshake__io__write_cursor),8]
                s /\
               s2n_hsl_keepo conn s = kepto)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_hsl_keepo conn s = kepto /\
                     s2n_srv_io_msg conn [word 1] s /\
                     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                       blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io
                       iol inpf outpf live h'
                       (TlsGhost (tls_g_ss g) (tls_g_tr g) [EvCcs F]
                                 (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                 (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                       s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;
let s2n_hs_ccs_recv_contract_rep = new_definition
 `s2n_hs_ccs_recv_contract_rep (off:num) (n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g.
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [EvCcs T]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g s /\
               s2n_srv_io_body conn [word 1] s /\
               s2n_hsl_hio_ok conn live h (tls_g_tr g) s /\
               s2n_hsl_blind
                (\s'. s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv
                        aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol
                        inpf outpf live h g s')
                [word_sub stackpointer (word(sk + n)),sk + n;
                 tlsb,libs2n_tls_size;
                 word_add conn
                   (word s2n_connection__handshake__io__read_cursor),4]
                s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                       blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io
                       iol inpf outpf live h' g s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The events of the abstract machine that the handlers of the messages      *)
(* produce: the record event of the message type mt that a handler sends     *)
(* (sh: the ServerHello and not the HelloRetryRequest, which have the same   *)
(* type) or receives. The EncryptedExtensions sent are those without early   *)
(* data, the Certificate received is not empty (the client's certificate and *)
(* the early data are not in the scope of the statement).                    *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_send_ev = new_definition
 `s2n_hsl_send_ev (mt:byte) (sh:bool) : tls_server_record_event =
    if mt = tls_msg_server_hello
    then (if sh then HandshakeEvent SendServerHello
          else HandshakeEvent SendHelloRetryRequest)
    else if mt = tls_msg_encrypted_extensions
    then HandshakeEvent (SendEncryptedExtensions F)
    else if mt = tls_msg_certificate_request
    then HandshakeEvent SendCertificateRequest
    else if mt = tls_msg_certificate then HandshakeEvent SendCertificate
    else if mt = tls_msg_certificate_verify
    then HandshakeEvent SendCertificateVerify
    else if mt = tls_msg_finished then HandshakeEvent SendFinished
    else SendChangeCipherSpec`;;

let s2n_hsl_recv_ev = new_definition
 `s2n_hsl_recv_ev (mt:byte) : tls_server_record_event =
    if mt = tls_msg_client_hello then HandshakeEvent RecvClientHello
    else if mt = tls_msg_end_of_early_data
    then HandshakeEvent RecvEndOfEarlyData
    else if mt = tls_msg_certificate then HandshakeEvent (RecvCertificate F)
    else if mt = tls_msg_certificate_verify
    then HandshakeEvent RecvCertificateVerify
    else if mt = tls_msg_finished then HandshakeEvent RecvFinished
    else RecvChangeCipherSpec`;;

(* ------------------------------------------------------------------------- *)
(* WHAT A RECEIVE HANDLER KEEPS (the review of the proof of                  *)
(* s2n_handshake_message_process). The postcondition of the contract of a    *)
(* receive handler has the invariant s2n_srv_inv_send_in and nothing else,   *)
(* but the driver, after the handler, hashes the message that is in          *)
(* handshake.io (s2n_finish_read hashes the bytes of the stuffer from the    *)
(* start to its write cursor: those that the driver copied there; a handler  *)
(* reads the body and moves the read cursor) and looks at the record that    *)
(* it has consumed (the cursors of `in`, the write cursor of header_in, the  *)
(* cursors of buffer_in). s2n_hsl_keepv conn s is the list of those values   *)
(* (as numbers: the write cursor of header_in, the two cursors of buffer_in, *)
(* the data pointer, the two cursors and the flags byte of `in`, the data    *)
(* pointer and the write cursor of handshake.io) and the bytes of            *)
(* handshake.io up to its write cursor. The contract has a ghost kept, the   *)
(* value at the entry (a conjunct of the precondition), and says that it is  *)
(* the value at the return when the handler succeeds. The footprints of the  *)
(* handlers do not have those fields (they write the read cursor of          *)
(* handshake.io, not its write cursor nor its bytes); the lemmas of          *)
(* s2n_hsl_keep.ml give what the driver needs from the equality: the message *)
(* is still in handshake.io (s2n_srv_io_sending), the record is consumed     *)
(* (s2n_drv_in_rec with no bytes left) and buffer_in has nothing left to     *)
(* read (s2n_drv_buf_in).                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_keepv = new_definition
 `s2n_hsl_keepv (conn:int64) (s:armstate) : (num list)#(byte list) =
    let hdata = read (memory :> bytes64
          (word_add conn
            (word s2n_connection__handshake__io__blob__data))) s
    and hwc = val(read (memory :> bytes32
          (word_add conn
            (word s2n_connection__handshake__io__write_cursor))) s) in
    ([val(read (memory :> bytes32
          (word_add conn
            (word s2n_connection__header_in__write_cursor))) s);
      val(read (memory :> bytes32
          (word_add conn
            (word s2n_connection__buffer_in__read_cursor))) s);
      val(read (memory :> bytes32
          (word_add conn
            (word s2n_connection__buffer_in__write_cursor))) s);
      val(read (memory :> bytes64
          (word_add conn (word s2n_connection__in__blob__data))) s);
      val(read (memory :> bytes32
          (word_add conn (word s2n_connection__in__read_cursor))) s);
      val(read (memory :> bytes32
          (word_add conn (word s2n_connection__in__write_cursor))) s);
      val(read (memory :> bytes8
          (word_add conn (word s2n_connection__in__alloced))) s);
      val hdata; hwc],
     read (memory :> bytelist(hdata,hwc)) s)`;;

(* ------------------------------------------------------------------------- *)
(* The repaired contracts of the handlers of the messages: those of          *)
(* toplevel_handlers.ml (_in) with the extra conjuncts F1 (the abstract      *)
(* machine allows the event of the message type next), F2 (s2n_hsl_hio_ok)   *)
(* and F3, which is the parameter foot of the handler: a predicate of the    *)
(* stack pointer, the allocator state, the ghost state (and the body of a    *)
(* received message) and the entry state, which says what the invariant has  *)
(* to be blind to (s2n_hsl_blind, with the regions of the footprint of the   *)
(* handler and what else the handler keeps).  The send contract has one more *)
(* last conjunct in its success part, F4: the event of the message in flight *)
(* (tls_ev_event, which decodes the message) is the event of the sender, the *)
(* ServerHello or the HelloRetryRequest for the type 2 according to sh, and *)
(* the event of the type for the others (s2n_hsl_send_ev mt sh): the         *)
(* position of the event in the tables (s2n_srv_fl_pos) is that of its entry *)
(* only if the entry has this event. D1b-xv (a247): one more last conjunct,  *)
(* F5: the trace with the message has no HelloRetryRequest with a cookie     *)
(* (tls_hrr_nocookie of its messages: the HelloRetryRequest sender writes    *)
(* the two extensions supported_versions and key_share, every other sender   *)
(* sends a message that is not a HelloRetryRequest). It gives the clause     *)
(* s2n_srv_fl_nc of s2n_srv_fl_pos, which the write pass carries to the end  *)
(* of its iteration.                                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_hs_send_contract_rep = new_definition
 `s2n_hs_send_contract_rep (off:num) (mt:byte) (sh:bool) (n:num) (cbw:num)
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
    (foot:int64->H->tls_ghost->armstate->bool) <=>
    !stackpointer returnaddress (h:H) g (kepto:num list).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [] /\
     tls_srv_next_event (tls_g_tr g) (s2n_hsl_send_ev mt sh)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g s /\
               s2n_srv_io_msg conn [mt; word 0; word 0; word 0] s /\
               s2n_hsl_hio_ok conn live h (tls_g_tr g) s /\
               foot stackpointer h g s /\
               s2n_hsl_keepo conn s = kepto)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_hsl_keepo conn s = kepto /\
                     ?ss' body.
                       (~sh ==> ss' = tls_g_ss g) /\
                       s2n_srv_io_hmsg conn mt body s /\
                       s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                         blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx
                         io iol inpf outpf live h'
                         (TlsGhost ss' (tls_g_tr g)
                                   [EvMsg F (tls_handshake (mt,body))]
                                   (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                   (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                         s /\
                       tls_ev_event (EvMsg F (tls_handshake (mt,body))) =
                       SOME (s2n_hsl_send_ev mt sh) /\
                       tls_hrr_nocookie
                         (tls_ev_msgs
                           (APPEND (tls_g_tr g)
                                   [EvMsg F (tls_handshake (mt,body))]))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* The receive contract: the message of a record that is in one of the     *)
(* exit classes of the machine (tls_exit_msg: the ClientHello X1 to X6) is   *)
(* not a message that the handler is called with: the driver shows the exit  *)
(* (tls_srv_exit) when it reads the record, and at the call it has           *)
(* ~tls_srv_exit, which gives ~tls_exit_msg (TLS_EXIT_MSG_SRV_EXIT of        *)
(* s2n_hsl_abs.ml). So the antecedent says it and the postcondition has no   *)
(* exit disjunct: the handler fails (X0 = -1) or succeeds with the message   *)
(* in flight.                                                                *)
(*                                                                           *)
(* The postcondition of a success also says that the handler keeps what the  *)
(* driver needs after it: s2n_hsl_keepv conn s has the same value as at the  *)
(* entry (the message in handshake.io, the cursors of the record consumed,   *)
(* of header_in and of buffer_in).                                           *)

let s2n_hs_recv_contract_rep = new_definition
 `s2n_hs_recv_contract_rep (off:num) (mt:byte) (n:num) (cbw:num)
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
    (foot:int64->H->tls_ghost->byte list->armstate->bool) <=>
    !stackpointer returnaddress (h:H) g body (kept:(num list)#(byte list)).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_srv_next_event (tls_g_tr g) (s2n_hsl_recv_ev mt) /\
     ~tls_exit_msg P cfg (tls_ev_msgs (tls_g_tr g)) (tls_handshake (mt,body))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_pend_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g (tls_handshake (mt,body)) s /\
               s2n_srv_io_body conn body s /\
               s2n_hsl_hio_ok conn live h (tls_g_tr g) s /\
               foot stackpointer h g body s /\
               s2n_hsl_keepv conn s = kept /\
               (let t = val(read (memory :> bytes32 (word_add conn
                              (word s2n_connection__handshake__handshake_type)
                              )) s)
                and mn = val(read (memory :> bytes32 (word_add conn
                              (word s2n_connection__handshake__message_number)
                              )) s) in
                tls13_sm_writer_gcc13_O2
                  (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
                tls13_sm_record_type_gcc13_O2
                  (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
                mt = word(tls13_sm_message_type_gcc13_O2
                  (EL mn (tls13_handshake_row_gcc13_O2 t)))))
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_hsl_keepv conn s = kept /\
                     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                       blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io
                       iol inpf outpf live h'
                       (TlsGhost (tls_g_ss g) (tls_g_tr g)
                                 [EvMsg T (tls_handshake (mt,body))]
                                 (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                 (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                       s /\
                     s2n_srv_fl_pos conn (tls_g_tr g)
                       [EvMsg T (tls_handshake (mt,body))] s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;
