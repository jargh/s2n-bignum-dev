(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The part of the invariant of the drivers that the stuffer area of the     *)
(* connection does not describe (s2n_mp_K), the regions of that area that    *)
(* s2n_handshake_message_process writes through its callees (s2n_mp_wbuf),   *)
(* and the lemma that the part is blind to them and to the stack window and  *)
(* the TLS block (S2N_MP_KBLIND, assumed).                                   *)
(*                                                                           *)
(* WHY. The callees of s2n_handshake_message_process that are not handlers   *)
(* (s2n_stuffer_copy, s2n_stuffer_reread, s2n_handshake_parse_header,        *)
(* s2n_record_wipe) write the stuffers handshake.io, in, header_in and       *)
(* buffer_in of the connection, the field in_status and the bytes of the     *)
(* blobs of handshake.io and `in`, their stack frames and the TLS block, and *)
(* nothing else of the invariant: the head invariant (s2n_drv_head) and the  *)
(* invariant of the handlers at the call (s2n_srv_inv_pend_in) at the state  *)
(* after them need that the parts of the invariant that do not read these    *)
(* bytes are the same. The committed statements of those callees are about   *)
(* memory, not about the invariant, so that the lemma is the one that the    *)
(* foots of the handlers (s2n_hsl_blind in s2n_hsl_defs.ml, F3) ask for, for *)
(* another footprint.                                                        *)
(*                                                                           *)
(* THE REGIONS (s2n_mp_wbuf conn s, nine of them, those of the frames of the *)
(* callees): the inline data of header_in, its read and write cursors, high  *)
(* water mark and flags byte, the cursors of buffer_in and its flags byte,   *)
(* the stuffer in, in_status, the cursors and the high water mark of         *)
(* handshake.io, the bytes of the blob of in that the wipe overwrites, and   *)
(* the blob of handshake.io into which the bytes are copied. The lemma adds  *)
(* the stack window of the call and the TLS block, which the environment     *)
(* (s2n_srv_env_hyp and the representation of the heap) keeps apart from     *)
(* everything that the invariant reads.                                      *)
(*                                                                           *)
(* THE BITS AND THE ANTECEDENT. The invariant reads bit 0 of the flags bytes *)
(* of header_in, buffer_in and in (the ownership of their blobs, s2n_owned); *)
(* the code writes the bytes (it clears the tainted bit, and zeroes `in`)    *)
(* but keeps that bit: the lemma has it as a hypothesis on the state s'      *)
(* (s2n_mp_bits). When `in` owns its blob (bit 0 of its flags byte) the      *)
(* ownership reads its data pointer and its size, which are inside the       *)
(* regions: the lemma is for the states in which it does not (s2n_drv_in_rec *)
(* says so inside the function). The other bits of these bytes               *)
(* (s2n_int_blobs: the growable and tainted bits) are read by the stuffer    *)
(* part of the invariant, which is not in s2n_mp_K. The antecedent has that  *)
(* stuffer part (s2n_int_bufs, s2n_int_shape, s2n_int_blobs; D1b-xiv, found  *)
(* by the prover of the lemma for the record reader): the last region of     *)
(* s2n_mp_wbuf is read through pointers of the state (the data and the high  *)
(* water mark of `in`), and without the facts of the stuffers (`in` is a     *)
(* view inside the live block of buffer_in) it could cover bytes that K      *)
(* reads, e.g. the struct of the stored hello.                               *)
(*                                                                           *)
(* s2n_mp_K is the invariant of the head (s2n_drv_head), of the state inside *)
(* s2n_handshake_message_process (s2n_drv_inv_mid) and of the call of a      *)
(* receive handler (s2n_srv_inv_pend_in) without: the abstract part (it      *)
(* reads no memory), the stuffers (s2n_int_bufs, s2n_int_shape,              *)
(* s2n_int_blobs, the pending input s2n_srv_pending_in, the relation         *)
(* s2n_srv_in_rel of the cursors of the stuffers, the position               *)
(* s2n_srv_pos_ok (two fields of the connection: the head has it, D1b-vi)    *)
(* and the status of the record s2n_srv_in_status (the field in_status, 0 at *)
(* a head: D1b-xi, which also gives the head S = wire), the state of         *)
(* handshake.io s2n_srv_io_state and s2n_srv_hs_in, the record               *)
(* s2n_drv_in_rec and s2n_drv_buf_in). The split theorems below say that,    *)
(* and are proved from the definitions.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__header_in_data"; "s2n_connection__header_in_data_size";
   "s2n_connection__header_in__read_cursor";
   "s2n_connection__header_in__alloced";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__alloced"; "s2n_connection__in";
   "s2n_connection__in__alloced"; "s2n_connection__in_status";
   "s2n_connection__in__blob__data"; "s2n_connection__in__high_water_mark";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size"];;

(* ------------------------------------------------------------------------- *)
(* The regions: seven of the connection (the bytes at conn + offset), the    *)
(* bytes of the blob of `in` up to its high water mark, and the blob of      *)
(* handshake.io, as they are at the state s.                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_wbuf = new_definition
 `s2n_mp_wbuf (conn:int64) (s:armstate) : (int64#num)list =
    [word_add conn (word s2n_connection__header_in_data),
       s2n_connection__header_in_data_size;
     word_add conn (word s2n_connection__header_in__read_cursor),13;
     word_add conn (word s2n_connection__buffer_in__read_cursor),8;
     word_add conn (word s2n_connection__buffer_in__alloced),1;
     word_add conn (word s2n_connection__in),40;
     word_add conn (word s2n_connection__in_status),4;
     word_add conn (word s2n_connection__handshake__io__read_cursor),12;
     read (memory :> bytes64
       (word_add conn (word s2n_connection__in__blob__data))) s,
       val(read (memory :> bytes32
         (word_add conn (word s2n_connection__in__high_water_mark))) s);
     read (memory :> bytes64
       (word_add conn (word s2n_connection__handshake__io__blob__data))) s,
       val(read (memory :> bytes32
         (word_add conn (word s2n_connection__handshake__io__blob__size)))
         s)]`;;

(* bit 0 of the flags bytes of header_in, buffer_in and in is the same at s' *)
(* as at s                                                                   *)

let s2n_mp_bits = new_definition
 `s2n_mp_bits (conn:int64) (s:armstate) (s':armstate) <=>
    (bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__header_in__alloced))) s') <=>
     bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__header_in__alloced))) s)) /\
    (bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__buffer_in__alloced))) s') <=>
     bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__buffer_in__alloced))) s)) /\
    (bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__in__alloced))) s') <=>
     bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__in__alloced))) s))`;;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of s2n_int_heap that are not about the stuffers: the blocks *)
(* that the connection owns are live and apart, the configuration and the    *)
(* certificates, and the regions that the invariant reads through pointers   *)
(* outside the connection.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_heap_k = new_definition
 `s2n_mp_heap_k (pc:num) (cfg:tls_cfg) (conn:int64)
    (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate) <=>
    ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s) /\
    PAIRWISE nonoverlapping (s2n_owned conn s) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     MEM (config,s2n_config_size) (live h) /\
     ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h) /\
              MEM (read (memory :> bytes64
                    (word_add (SND p)
                      (word s2n_cert_chain_and_key__private_key))) s,48)
                  (live h))
         (s2n_default_certs config s)) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map)))
                s in
     let tbl = read (memory :> bytes64
                (word_add map (word s2n_map__table))) s
     and cap = val(read (memory :> bytes32
                (word_add map (word s2n_map__capacity))) s) in
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (if map = word 0 then []
                  else APPEND [map,24; tbl,48 * cap]
                              (s2n_fp_map_only tbl cap s)))) /\
    ALL (\r. EX (contained r) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size] \/
             (EX (contained r) (live h) /\
              ALL (nonoverlapping r) (s2n_owned conn s)))
        (s2n_fp_foreign cfg conn ms s) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
         (s2n_owned conn s))`;;

let S2N_MP_INT_HEAP_SPLIT = prove
 (`!pc cfg conn (live:H->(int64#num)list) (h:H) ms s.
     s2n_int_heap pc cfg conn live h ms s <=>
     s2n_int_shape conn s /\ s2n_int_blobs conn live h s /\
     s2n_mp_heap_k pc cfg conn live h ms s`,
  REWRITE_TAC[s2n_int_heap; s2n_mp_heap_k; CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The part K.                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_K = new_definition
 `s2n_mp_K (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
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
    s2n_srv_fields_in conn (tls_g_tr g) s /\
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
(* The head invariant, the invariant inside the function and the invariant   *)
(* at the call of a receive handler, as K and the stuffer part.              *)
(* ------------------------------------------------------------------------- *)

let NIL_NOT_CCS = prove
 (`~(([]:tls_ev list) = [EvCcs F])`,
  MESON_TAC[NOT_CONS_NIL]);;

let S2N_SRV_IO_RO_NIL = prove
 (`!(conn:int64) (g:tls_ghost) (s:armstate).
     tls_g_fl g = [] ==> s2n_srv_io_ro conn g s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_srv_io_ro; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; NIL_NOT_CCS]);;

let S2N_MP_HEAD_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
       cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     tls_g_fl g = [] /\ tls_g_S g = tls_g_wire P g /\
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
     s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_srv_pending_in conn s = tls_g_rest g /\
     s2n_srv_in_rel conn s /\ s2n_srv_pos_ok conn s /\
     s2n_srv_in_status conn s /\
     s2n_int_bufs conn live h s /\ s2n_int_shape conn s /\
     s2n_int_blobs conn live h s /\
     s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_head; s2n_drv_inv; s2n_drv_core; s2n_drv_mem;
              s2n_drv_int_core; S2N_MP_INT_HEAP_SPLIT; s2n_mp_K] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `tls_g_S (g:tls_ghost) = tls_g_wire P g` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NIL_NOT_CCS; S2N_SRV_FL_POS_NIL];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[NIL_NOT_CCS; S2N_SRV_FL_POS_NIL] THEN
    MATCH_MP_TAC S2N_SRV_IO_RO_NIL THEN ASM_REWRITE_TAC[]]);;

let S2N_MP_MID_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g hb d s.
     s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
       cfg conn recvf sendf rctx sctx io iol inpf outpf live h g hb d s <=>
     tls_g_fl g = [] /\ tls_g_rest g = [] /\ tls_hs_incomplete hb /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F) /\
     s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_drv_in_rec conn (tls_g_ri g) d s /\ s2n_drv_buf_in conn s /\
     s2n_srv_hs_in conn hb s /\
     s2n_int_bufs conn live h s /\ s2n_int_shape conn s /\
     s2n_int_blobs conn live h s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv_mid; s2n_drv_mem_mid; s2n_drv_int_core;
              S2N_MP_INT_HEAP_SPLIT; s2n_mp_K] THEN
  EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[NIL_NOT_CCS]);;

(* the secrets of the invariant at the call of a handler are those of the    *)
(* head when the handshake is not complete                                   *)

let S2N_MP_SECRETS_INT = prove
 (`!P conn ss ms s.
     ~(tls_nfin ms = 2)
     ==> (s2n_drv_secrets P conn ss ms s <=> s2n_int_secrets P conn ss ms s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[s2n_drv_secrets] THEN
  ASM_REWRITE_TAC[]);;

let S2N_MP_PEND_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g m s.
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)
     ==> (s2n_srv_inv_pend_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
            cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h
            g m s <=>
          tls_g_fl g = [] /\ tls_rec_incomplete (tls_g_rest g) /\
          (?st. tls_srv_view P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
                  (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) m st F)
          /\
          s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
            cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
          s2n_srv_pending_in_h conn (tls_g_ri g) (tls_g_rest g) s /\
          s2n_int_bufs conn live h s /\ s2n_int_shape conn s /\
          s2n_int_blobs conn live h s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core;
              s2n_srv_heap; S2N_MP_INT_HEAP_SPLIT; s2n_mp_K] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP S2N_MP_SECRETS_INT th]) THEN
  EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[NIL_NOT_CCS]);;

(* ------------------------------------------------------------------------- *)
(* THE LEMMA (assumed: to be proved by the owner of the invariant, as the    *)
(* foots of the handlers, from the footprints of the conjuncts of s2n_mp_K): *)
(* at every state s' whose memory agrees with that of s outside the regions  *)
(* and that has the bits of the flags bytes of s, K holds if it holds at s.  *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_KBLIND_STMT =
 `!pc imp hs12 sm12 sk w cbw stackpointer tlsb ea el ev ka kl conn blocked io
   iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
   (heap_repr:H->armstate->bool) live alloc free (h:H) mdr (mo:num->K) mds H
   HL aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads SEAL OPEN kv
   (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz (sko:num->N) SIGN dps
   xv (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q) tl tt P cfg g s.
    s2n_srv_env_hyp pc imp sk w cbw stackpointer tlsb ea el ev ka kl conn
      blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
      regions align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv
      ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
      dps xv xo dhv dho rko ro tl tt /\
    heap_repr h s /\
    ~bit 0 (read (memory :> bytes8
              (word_add conn (word s2n_connection__in__alloced))) s) /\
    s2n_int_bufs conn live h s /\ s2n_int_shape conn s /\
    s2n_int_blobs conn live h s /\
    s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg conn
      recvf sendf rctx sctx io iol inpf outpf live h g s
    ==> s2n_hsl_blind
          (\s'. s2n_mp_bits conn s s' ==>
                s2n_mp_K pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                  kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
                  h g s')
          (APPEND (s2n_mp_wbuf conn s)
                  [word_sub stackpointer (word(sk + w)),sk + w;
                   tlsb,libs2n_tls_size]) s`;;

let S2N_MP_KBLIND = assume_spec S2N_MP_KBLIND_STMT;;
