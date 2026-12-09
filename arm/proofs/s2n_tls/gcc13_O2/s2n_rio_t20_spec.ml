(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PIECE T20 OF s2n_handshake_read_io: the definitions and the assumed   *)
(* lemmas that its proof (s2n_rio_t20_proof.ml) uses.                        *)
(*                                                                           *)
(* The piece is the tail for a change_cipher_spec record (type 20) that the  *)
(* call of s2n_read_full_record has put in the stuffer `in`: after the table *)
(* checks and the copy of the one byte of the record into handshake.io, the  *)
(* code calls the handler of the record through the table of the state       *)
(* machine (s2n_basic_ccs_recv), wipes handshake.io and the record, and      *)
(* advances the message number when the entry of the table at the message    *)
(* number is a change_cipher_spec record of the peer.                        *)
(*                                                                           *)
(* THE ASSUMED LEMMAS (hypotheses of the theorem; the first two are about    *)
(* the abstract side, the last about the invariant):                         *)
(*  - S2N_RT20_ROOM: handshake.io has room for one more byte of the          *)
(* incomplete tail hb (the first message of the handshake bytes read is not  *)
(* larger than the capacity of handshake.io, class X10), at a state whose    *)
(* bytes sent are the wire of the trace (without that fact no exit class     *)
(* holds);                                                                   *)
(*  - S2N_RT20_WRITER: at a state of the invariant in which the server       *)
(* reads, the entry of the table at the message number is written by the     *)
(* peer (writer 67);                                                         *)
(*  - S2N_RT20_KBLIND: the invariant without the message number is blind to  *)
(* the regions that the tail writes (as S2N_MP_KBLIND of                     *)
(* s2n_mp_kblind_spec.ml for the callees of the message processing); its     *)
(* antecedent has the buffers, shape and blobs facts of the stuffers (the    *)
(* region of the blob of `in` is read through pointers of the state).        *)
(*                                                                           *)
(* The statement S2N_RT20_X8_STMT (the image accepts a change_cipher_spec    *)
(* record with one byte, any value, plaintext or protected, after a nonempty *)
(* incomplete tail of handshake.io: that case is an exit class) is proved in *)
(* the proof file from the exit class X8 of the abstract side.               *)
(* ========================================================================= *)


needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "common/tls13_server_nfin.ml";;

(* ------------------------------------------------------------------------- *)
(* The regions of the frame of the tail, as a list: the stack window, the    *)
(* TLS block, errno, the fields of header_in, buffer_in, in, in_status,      *)
(* handshake.io and the message number that the callees write, and the blobs *)
(* of handshake.io and of `in`.                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_rt20_wl = new_definition
 `s2n_rt20_wl (conn:int64) (sp:int64) (sk:num) (tlsb:int64) (eloc:int64)
              (hdata:int64) (hsize:int32) (ind:int64) (ihwm:int32)
    : (int64#num)list =
    [word_sub sp (word(sk + 130832)),sk + 130832; tlsb,36; eloc,4;
     word_add conn (word 1624),5; word_add conn (word 1656),13;
     word_add conn (word 1696),8; word_add conn (word 1708),1;
     word_add conn (word 1712),40; word_add conn (word 1792),4;
     word_add conn (word 1896),13; word_add conn (word 2032),4;
     hdata,val hsize; ind,val ihwm]`;;


(* ------------------------------------------------------------------------- *)
(* The part of the invariant K of s2n_mp_kblind_spec.ml that does not read   *)
(* the message number: s2n_srv_fields_in without its conjuncts about the     *)
(* message number (fnm), and these (mnp).                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_rt20_fnm = new_definition
 `s2n_rt20_fnm (conn:int64) (tr:tls_ev list) (s:armstate) <=>
    read (memory :> bytes32 (word_add conn (word s2n_connection__mode))) s =
    word 0 /\
    read (memory :> bytes8
           (word_add conn (word s2n_connection__negotiate_in_use))) s =
    word 1 /\
    (let sm = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__state_machine))) s)
     and t = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__handshake_type))) s) in
     t < 256 /\
     (sm = 2 ==> (t = 35 \/ t = 51) /\ ~(tls13_handshake_gcc13_O2 t = []) /\
                 ODD(t DIV FULL_HANDSHAKE) /\ ODD(t DIV MIDDLEBOX_COMPAT)) /\
     (~(sm = 2) ==> t = 0)) /\
    (tls_sent_sh (tls_ev_msgs tr)
     ==> read (memory :> bytes8
                (word_add conn
                  (word s2n_connection__actual_protocol_version))) s =
         word 34) /\
    tls_hrr_nocookie (tls_ev_msgs tr) /\
    (let apv = val(read (memory :> bytes8
                 (word_add conn
                   (word s2n_connection__actual_protocol_version))) s) in
     apv = 0 \/ apv = 33 \/ apv = 34)`;;

let s2n_rt20_mnp = new_definition
 `s2n_rt20_mnp (conn:int64) (tr:tls_ev list) (s:armstate) <=>
    (let sm = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__state_machine))) s)
     and t = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__handshake_type))) s)
     and mn = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__message_number))) s) in
     mn < 30 /\ s2n_rel_progress sm t mn tr /\
     (sm = 2 ==> mn < LENGTH(tls13_handshake_gcc13_O2 t)))`;;


let s2n_rt20_K = new_definition
 `s2n_rt20_K (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_rt20_fnm conn (tls_g_tr g) s /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_cfg_ok pc conn s /\
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_misc conn g s /\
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
    s2n_mp_heap_k pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s /\
    s2n_srv_heap conn live h s`;;


(* ------------------------------------------------------------------------- *)
(* The assumed lemmas of the abstract side.                                  *)
(* ------------------------------------------------------------------------- *)

(* the room: the incomplete tail of handshake.io leaves room for the byte *)
let S2N_RT20_ROOM_STMT =
 `!P cfg (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num).
    tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
    tls_g_S g = tls_g_wire P g /\
    ~tls_srv_exit P cfg (tls_g_R (s2n_rio_g1 g ty d p k)) (tls_g_S g)
    ==> LENGTH (tls_g_hb g) < tls_hio_cap`;;
let S2N_RT20_ROOM = assume_spec S2N_RT20_ROOM_STMT;;

(* the exit: a change_cipher_spec record with one byte after a nonempty     *)
(* tail of handshake.io (the statement is stronger than the exit class X8   *)
(* needs: it is proved in the proof file from that class)                   *)
let S2N_RT20_X8_STMT =
 `!P cfg (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num).
    tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
    tls_g_S g = tls_g_wire P g /\ s2n_rio_tie P g ty d p k /\
    ~(tls_g_hb g = []) /\ HD (tls_g_hb g) = word 1 /\
    ty = word 20 /\ LENGTH d = 1
    ==> tls_srv_exit P cfg (tls_g_R (s2n_rio_g1 g ty d p k)) (tls_g_S g)`;;

(* the writer of the entry at the position of a state that reads is the peer *)
let S2N_RT20_WRITER_STMT =
 `!P cfg (g:tls_ghost) (t:num) (mn:num).
    tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
    (t = 35 \/ t = 51) /\ mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn (tls_g_tr g)
    ==> tls13_sm_writer_gcc13_O2 (EL mn (tls13_handshake_row_gcc13_O2 t)) =
      67`;;
let S2N_RT20_WRITER = assume_spec S2N_RT20_WRITER_STMT;;

(* ------------------------------------------------------------------------- *)
(* The assumed lemma of the blindness of the invariant.                      *)
(* ------------------------------------------------------------------------- *)

(* the bits of the flags bytes that the invariant reads, at s' as at s: the *)
(* three of s2n_mp_bits and bits 0 and 1 of the flags byte of handshake.io  *)

let s2n_rt20_bits = new_definition
 `s2n_rt20_bits (conn:int64) (s:armstate) (s':armstate) <=>
    s2n_mp_bits conn s s' /\
    (bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__handshake__io__alloced))) s') <=>
     bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__handshake__io__alloced))) s)) /\
    (bit 1 (read (memory :> bytes8
       (word_add conn (word s2n_connection__handshake__io__alloced))) s') <=>
     bit 1 (read (memory :> bytes8
       (word_add conn (word s2n_connection__handshake__io__alloced))) s))`;;

(* THE LEMMA (assumed, as S2N_MP_KBLIND of s2n_mp_kblind_spec.ml): the part  *)
(* of the invariant that does not read the message number holds at every     *)
(* state that agrees with s outside the regions that the change_cipher_spec  *)
(* tail writes (s2n_rt20_wl: the stack window, the TLS block, errno, the     *)
(* fields of header_in, buffer_in, in, in_status and handshake.io that the   *)
(* callees write, the message number, the blobs of handshake.io and in).     *)

let S2N_RT20_KBLIND_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer tlsb ea el ev ka kl conn blocked io
   iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
   (heap_repr:H->armstate->bool) live alloc free (h:H) mdr (mo:num->K) mds H
   HL aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads SEAL OPEN kv
   (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz (sko:num->N) SIGN dps
   xv (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q) tl tt P cfg gk s.
    s2n_srv_env_hyp pc imp sk 130832 cbw stackpointer tlsb ea el ev ka kl
      conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
      intr regions align heap_repr live alloc free mdr mo mds H HL aeadv blkv
      cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
      SIGN dps xv xo dhv dho rko ro tl tt /\
    heap_repr h s /\
    ~bit 0 (read (memory :> bytes8
              (word_add conn (word s2n_connection__in__alloced))) s) /\
    s2n_int_bufs conn live h s /\ s2n_int_shape conn s /\
    s2n_int_blobs conn live h s /\
    s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg conn
      recvf sendf rctx sctx io iol inpf outpf live h gk s
    ==> s2n_hsl_blind
          (\s'. s2n_rt20_bits conn s s' ==>
                s2n_rt20_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                  kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
                  h gk s')
          (s2n_rt20_wl conn stackpointer sk tlsb eloc
             (read (memory :> bytes64
               (word_add conn
                 (word s2n_connection__handshake__io__blob__data))) s)
             (read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__handshake__io__blob__size))) s)
             (read (memory :> bytes64
               (word_add conn (word s2n_connection__in__blob__data))) s)
             (read (memory :> bytes32
               (word_add conn (word s2n_connection__in__high_water_mark))) s))
          s`;;

let () = if frees S2N_RT20_KBLIND_STMT <> [] then
  failwith ("S2N_RT20_KBLIND_STMT free: " ^ String.concat " "
    (map (fun v -> fst(dest_var v)) (frees S2N_RT20_KBLIND_STMT)));;

let S2N_RT20_KBLIND = assume_spec S2N_RT20_KBLIND_STMT;;
