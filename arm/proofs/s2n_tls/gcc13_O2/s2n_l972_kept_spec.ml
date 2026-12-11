(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The parts of the invariant of the drivers that the tail L972 of the write *)
(* pass keeps, for every message that the server sends (the                  *)
(* HelloRetryRequest, the ServerHello, the EncryptedExtensions, the          *)
(* Certificate, the CertificateVerify, the Finished) and for the change_     *)
(* cipher_spec record, and the lemma that they are blind to the regions that *)
(* the tail writes (S2N_L972_KBLIND0_STMT, no longer assumed: the repaired   *)
(* statement S2N_L972K_BLIND0 of s2n_l972k_spec.ml is the one that the       *)
(* chain uses and proves, with the agreement framework of s2n_inv_agree.ml   *)
(* and s2n_hfrk_gen.ml and a zone for these regions).                        *)
(*                                                                           *)
(* The tail writes (s2n_l972_W, the union over the cases): the stack window  *)
(* of the iteration, the thread-local block, AWS-LC's region, errno, the     *)
(* first 392 bytes (the seven states) and the workspace of the handshake     *)
(* hashes, the cursors, the high water mark and the flags byte of out and of *)
(* handshake.io (the 13 bytes from the read cursor), the bytes of their      *)
(* blobs up to the high water mark (the wipe pattern), the message number,   *)
(* and, for the messages that derive keys: the extract secret type, the      *)
(* secrets of the connection, the two finished keys and their length, the    *)
(* pointers of the record modes, and the IVs and sequence numbers of the     *)
(* secure crypto parameters. The parts that read none of these regions are   *)
(* s2n_l972_kept0, those of the invariant of the drivers: they hold at every *)
(* state that agrees with the entry outside s2n_l972_W, for the ghost state  *)
(* g of the entry (the arguments of the parts that depend on the ghost state *)
(* are those that the absorbed state has too: the trace with the event in    *)
(* flight, the bytes sent, the input, the records read). The parts that read *)
(* the written regions are not here: out and the stuffers (s2n_srv_out,      *)
(* s2n_int_bufs, s2n_int_out), handshake.io (s2n_int_hio, s2n_srv_io_state), *)
(* the hashes, the position (the fields of the message number), the secrets  *)
(* and the record layer (s2n_rel_rec, s2n_int_misc, s2n_int_secrets,         *)
(* s2n_int_aead, s2n_int_kex): each has a lemma of its own in the lift. The  *)
(* parts that the lift needs at the absorbed state (s2n_imw_done) have the   *)
(* same arguments (the trace with the event in flight, the bytes sent, the   *)
(* input, the records read).                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__out"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__hashes"; "libs2n_tls_size";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__out__blob__data"; "s2n_connection__out__high_water_mark";
   "s2n_connection__secure"; "s2n_connection__client";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_tls13_secret_extract"; "s2n_tls13_secret_client_hs";
   "s2n_tls13_secret_server_hs"; "s2n_tls13_secret_client_app";
   "s2n_tls13_secret_server_app"; "s2n_tls13_secret_resumption";
   "s2n_tls13_secret_exporter"; "s2n_crypto_parameters__client_implicit_iv";
   "s2n_connection__handshake__client_finished";
   "s2n_connection__handshake__server_finished";
   "s2n_connection__handshake__finished_len"];;

let s2n_l972_W = new_definition
 `s2n_l972_W (stackpointer:int64) (sk:num) (n:num) (tlsb:int64) (ka:int64)
    (kl:num) (eloc:int64) (conn:int64) (hs:int64) (sec:int64) (iodata:int64)
    (hwm:num) (obdata:int64) (ohwm:num) : (int64#num)list =
    [word_sub stackpointer (word (sk + n)),sk + n; tlsb,libs2n_tls_size;
     ka,kl; eloc,4; hs,392; word_add hs (word 392),48;
     word_add hs (word 440),24;
     word_add conn (word (s2n_connection__out + 24)),13; obdata,ohwm;
     word_add conn (word (s2n_connection__handshake__io + 24)),13;
     iodata,hwm;
     word_add conn (word s2n_connection__handshake__message_number),4;
     word_add conn (word s2n_connection__secrets__extract_secret_type),4;
     word_add conn (word s2n_tls13_secret_extract),48;
     word_add conn (word s2n_tls13_secret_client_hs),48;
     word_add conn (word s2n_tls13_secret_server_hs),48;
     word_add conn (word s2n_tls13_secret_client_app),48;
     word_add conn (word s2n_tls13_secret_server_app),48;
     word_add conn (word s2n_tls13_secret_resumption),48;
     word_add conn (word s2n_tls13_secret_exporter),48;
     word_add conn (word s2n_connection__client),16;
     word_add sec (word s2n_crypto_parameters__client_implicit_iv),48;
     word_add conn (word s2n_connection__handshake__client_finished),48;
     word_add conn (word s2n_connection__handshake__server_finished),48;
     word_add conn (word s2n_connection__handshake__finished_len),1]`;;

(* the stuffers other than out and handshake.io (as s2n_hsl_int_bufs_nohio   *)
(* without out)                                                              *)
let s2n_l972_int_bufs_keep = new_definition
 `s2n_l972_int_bufs_keep (conn:int64) (live:H->(int64#num)list) (h:H)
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

let s2n_l972_kept0 = new_definition
 `s2n_l972_kept0 (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (P:tls_prims) (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64)
    (rctx:int64) (sctx:int64) (io:int64) (iol:num) (inpf:num->byte list)
    (outpf:num->byte list) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_ok pc conn s /\
    s2n_drv_in_rec conn (tls_g_ri g) [] s /\
    s2n_drv_buf_in conn s /\
    s2n_l972_int_bufs_keep conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_choice cfg conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_map P conn s /\
    s2n_srv_heap conn live h s`;;

let S2N_L972_KBLIND0_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num) (n:num)
   (stackpointer:int64) (tlsb:int64) (ea:int64) (el:num) (ka:int64) (kl:num)
   (blocked:int64) (io:int64) (iol:num) (eloc:int64)
   (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pkv:num->int64->num option) (mds:num->int64)
   (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
   (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
   (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg) (conn:int64)
   (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
   (inpf:num->byte list) (outpf:num->byte list) (h:H) (g:tls_ghost)
   (s:armstate) (s':armstate).
    allocator_model regions align heap_repr live alloc free /\
    s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
    s2n_srv_apart_stack pc sk n stackpointer tlsb ea el ka kl blocked io iol
      eloc regions /\
    heap_repr h s /\
    s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
      conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
    (!a. ALL (nonoverlapping (a,1))
           (s2n_l972_W stackpointer sk n tlsb ka kl eloc conn
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__handshake__hashes))) s)
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__secure))) s)
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__handshake__io__blob__data))) s)
              (val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__io__high_water_mark)))
                s))
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__out__blob__data))) s)
              (val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__out__high_water_mark))) s)))
         ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)
    ==> s2n_l972_kept0 pc imp hs12 sm12 P cfg conn recvf sendf rctx sctx io
          iol inpf outpf live h g s'`;;

(* The configuration relation at the final state: as in                     *)
(* S2N_HFR_KBLIND_CFG of s2n_hsl_finish_read_kept_spec.ml, it reads AWS-LC's *)
(* region through the decoder pkv of the keys of the certificates, so it     *)
(* needs the same observation of the keys in the two states as well.         *)

let S2N_L972_KBLIND0_CFG_STMT =
  let vs,body = strip_forall S2N_L972_KBLIND0_STMT in
  let ant,_ = dest_imp body in
  let pk = `(pkv:num->int64->num option)
              (read (memory :> bytes(ka:int64,kl:num)) (s':armstate)) =
            pkv (read (memory :> bytes(ka,kl)) (s:armstate))` in
  list_mk_forall(vs,mk_imp(mk_conj(ant,pk),
    `s2n_cfg_rel pkv ka kl conn cfg (s':armstate)`));;

let () = if frees S2N_L972_KBLIND0_STMT <> [] ||
            frees S2N_L972_KBLIND0_CFG_STMT <> []
         then failwith "S2N_L972_KBLIND0_STMT: free variables";;

let S2N_L972_KBLIND0_CFG = assume_spec S2N_L972_KBLIND0_CFG_STMT;;
