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
     in ind = word 0 \/ (ind = word_add bd (word 5) /\ insz + 5 <= bsz))`;;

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
      (tls_g_ss g) s`;;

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
                     live h s`,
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
                     live h s`,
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
              s2n_int_hashes; s2n_int_kex; s2n_rel_hash_fl; S2N_ABSORBED_CCS;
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
    (~(tr = []) ==> 4 <= hsize) /\ (~(tr = []) ==> 52 <= hsize)`;;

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
    !stackpointer returnaddress (h:H) g.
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
                s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_srv_io_ccs conn s /\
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
(* The repaired contracts of the handlers of the messages: those of          *)
(* toplevel_handlers.ml (_in) with the extra conjuncts F1 (the abstract      *)
(* machine allows the event of the message type next), F2 (s2n_hsl_hio_ok)   *)
(* and F3, which is the parameter foot of the handler: a predicate of the    *)
(* stack pointer, the allocator state, the ghost state (and the body of a    *)
(* received message) and the entry state, which says what the invariant has  *)
(* to be blind to (s2n_hsl_blind, with the regions of the footprint of the   *)
(* handler and what else the handler keeps).                                 *)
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
    !stackpointer returnaddress (h:H) g.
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
               foot stackpointer h g s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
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
                         s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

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
    !stackpointer returnaddress (h:H) g body.
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_srv_next_event (tls_g_tr g) (s2n_hsl_recv_ev mt)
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
               foot stackpointer h g body s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     tls_exit_msg P cfg (tls_ev_msgs (tls_g_tr g))
                       (tls_handshake (mt,body)) \/
                     read X0 s = word 0 /\
                     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                       blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io
                       iol inpf outpf live h'
                       (TlsGhost (tls_g_ss g) (tls_g_tr g)
                                 [EvMsg T (tls_handshake (mt,body))]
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
