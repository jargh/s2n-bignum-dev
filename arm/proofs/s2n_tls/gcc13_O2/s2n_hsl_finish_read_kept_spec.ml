(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The parts of the invariant that the call of s2n_finish_read keeps, and    *)
(* the lemma that they are blind to the regions that the call writes         *)
(* (S2N_HFR_KBLIND, ASSUMED: to be proved with the agreement framework of    *)
(* s2n_inv_agree.ml and s2n_inv_foot*.ml and a zone for these regions), and  *)
(* the same for the configuration relation, which reads AWS-LC's region      *)
(* through the decoder of the keys (S2N_HFR_KBLIND_CFG, ASSUMED).            *)
(*                                                                           *)
(* The call writes (s2n_hfr_W): the stack window, the thread-local block,    *)
(* AWS-LC's region, errno, the first 392 bytes (the seven states) and the    *)
(* workspace of the handshake hashes, the cursors and the flags byte of      *)
(* handshake.io (the 13 bytes from the read cursor), the bytes of its blob   *)
(* up to the high water mark, the resumption master secret, the message      *)
(* number, the pointer of the client's record mode and the IVs and sequence  *)
(* numbers of the secure crypto parameters (the key schedule). The parts     *)
(* that read none of these regions are the kept parts s2n_hfr_kept, those    *)
(* of the invariant before the message m (the ghost g with the event of m in *)
(* flight) and of the contract of the lift: they hold at every state whose   *)
(* memory agrees with that of the entry outside s2n_hfr_W.                   *)
(*                                                                           *)
(* The parts that read the written regions are not here: the hashes, the     *)
(* secrets, the position, handshake.io, the record layer (s2n_rel_rec), the  *)
(* pointers of the record layer (s2n_int_misc, s2n_int_out) and those that   *)
(* read AWS-LC's region through a decoder (s2n_int_aead, s2n_int_kex,        *)
(* s2n_cfg_rel): each has a lemma of its own in s2n_hsl_finish_read_parts.ml.*)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_size"; "s2n_handshake_hashes_size"; "libs2n_tls_size";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__message_number";
   "s2n_connection__client"; "s2n_tls13_secret_resumption";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_connection__handshake__hashes"; "s2n_connection__secure";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__high_water_mark"];;

let s2n_hfr_W = new_definition
 `s2n_hfr_W (stackpointer:int64) (sk:num) (n:num) (tlsb:int64) (ka:int64)
    (kl:num) (eloc:int64) (conn:int64) (hs:int64) (sec:int64) (iodata:int64)
    (hwm:num) : (int64#num)list =
    [word_sub stackpointer (word (sk + n)),sk + n; tlsb,libs2n_tls_size;
     ka,kl; eloc,4; hs,392; word_add hs (word 392),48;
     word_add hs (word 440),24;
     word_add conn (word (s2n_connection__handshake__io + 24)),13;
     iodata,hwm; word_add conn (word s2n_tls13_secret_resumption),48;
     word_add conn (word s2n_connection__handshake__message_number),4;
     word_add conn (word s2n_connection__client),16;
     word_add sec (word s2n_crypto_parameters__client_implicit_iv),48]`;;

let s2n_hfr_kept = new_definition
 `s2n_hfr_kept (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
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
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_hsl_int_bufs_nohio conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_choice cfg conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_map P conn s /\
    s2n_srv_heap conn live h s`;;

let S2N_HFR_KBLIND_STMT =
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
    s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
      P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
    s2n_drv_in_rec conn (tls_g_ri g) [] s /\
    s2n_drv_buf_in conn s /\
    (!a. ALL (nonoverlapping (a,1))
           (s2n_hfr_W stackpointer sk n tlsb ka kl eloc conn
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__handshake__hashes))) s)
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__secure))) s)
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__handshake__io__blob__data))) s)
              (val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__io__high_water_mark)))
                s)))
         ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)
    ==> s2n_hfr_kept pc imp hs12 sm12 P cfg conn recvf sendf rctx sctx io iol
          inpf outpf live h g s'`;;

let S2N_HFR_KBLIND = assume_spec S2N_HFR_KBLIND_STMT;;

(* The configuration relation (s2n_cfg_rel) at the final state: its reads   *)
(* are outside the written regions s2n_hfr_W (the policy, the cipher         *)
(* preferences and the other objects behind the configuration are foreign    *)
(* regions of the invariant: static objects of the image or live blocks      *)
(* apart from the blocks of the connection), except the keys of the          *)
(* certificates, which it reads in AWS-LC's region (written) through the     *)
(* decoder pkv: it holds at every state that agrees with the entry outside   *)
(* the written regions and whose region of AWS-LC has the same observation   *)
(* of the keys (the ties of the decoders give that for the key schedule).    *)

let S2N_HFR_KBLIND_CFG_STMT =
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
    s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
      P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
    s2n_drv_in_rec conn (tls_g_ri g) [] s /\
    s2n_drv_buf_in conn s /\
    (!a. ALL (nonoverlapping (a,1))
           (s2n_hfr_W stackpointer sk n tlsb ka kl eloc conn
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__handshake__hashes))) s)
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__secure))) s)
              (read (memory :> bytes64 (word_add conn
                (word s2n_connection__handshake__io__blob__data))) s)
              (val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__handshake__io__high_water_mark)))
                s)))
         ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
    pkv (read (memory :> bytes(ka,kl)) s') =
    pkv (read (memory :> bytes(ka,kl)) s)
    ==> s2n_cfg_rel pkv ka kl conn cfg s'`;;

let S2N_HFR_KBLIND_CFG = assume_spec S2N_HFR_KBLIND_CFG_STMT;;

let () = if frees S2N_HFR_KBLIND_STMT <> [] ||
            frees S2N_HFR_KBLIND_CFG_STMT <> []
         then failwith "S2N_HFR_KBLIND_STMT: free variables";;
