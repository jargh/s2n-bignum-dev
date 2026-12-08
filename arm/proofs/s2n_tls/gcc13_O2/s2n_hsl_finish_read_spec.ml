(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The statement of the lift of s2n_finish_read to the invariant of the      *)
(* drivers, for the call that s2n_handshake_message_process makes (offset    *)
(* 676) after a receive handler has returned (TO BE PROVED: the statement is *)
(* assumed; the proof is a lift in the style of s2n_hsl_finrecv.ml, from the *)
(* committed theorem of s2n_finish_read_spec.ml).                            *)
(*                                                                           *)
(* WHAT THE LEMMA SAYS, in words: for every environment of the top-level     *)
(* statement and every state of a server connection inside the call of       *)
(* s2n_handshake_message_process in which a receive handler has just         *)
(* returned 0 (s2n_srv_inv_send_in: the message m of the handler is in the   *)
(* events in flight, the invariant of the connection holds) and the message  *)
(* is the whole of the unprocessed handshake bytes, a call of                *)
(* s2n_finish_read returns with the heap of the allocator and either fails   *)
(* (-1) or returns 0 in the state of the loop of message_process with the    *)
(* message in the trace: s2n_drv_inv_mid for the ghost state of the trace    *)
(* with the event of m appended and nothing in flight, handshake.io empty    *)
(* (the wipe of step 2 of the function), no handshake bytes left to process  *)
(* (hb = [] in handshake.io, d = [] in `in`: the case that the driver has    *)
(* after ~tls_srv_exit; a message followed by more bytes of its record is    *)
(* the class X9), the transcript hashes that have absorbed m, the secrets    *)
(* and record keys that the message makes available, and the message number  *)
(* advanced. The position is that of a head state (s2n_srv_pos_ok: with the  *)
(* TLS 1.3 machine the number is at least 1: the handler of the ClientHello  *)
(* selects that machine with the number at 0 and the advance makes it 1; the *)
(* loop head and the exit of message_process need it). The record stays     *)
(* consumed (the cursors of `in` and the header of the record are those of   *)
(* the entry: s2n_drv_in_rec with d = []), which is what the driver tests    *)
(* next (offset 692) before it wipes the record.                             *)
(*                                                                           *)
(* THE PRECONDITION beyond s2n_srv_inv_send_in (what a caller must show):    *)
(*  (1) the message is in handshake.io (s2n_srv_io_sending: the write cursor *)
(*      is |m| and the bytes are m; the read cursor is anywhere up to it:    *)
(*      the handler has read the body). The function hashes the wc bytes of  *)
(*      the stuffer. The postcondition of the receive contracts gives it     *)
(*      through s2n_hsl_keepv conn s = kept (s2n_hsl_defs.ml: the write      *)
(*      cursor and the bytes of handshake.io are those of the call of the    *)
(*      handler), with S2N_HSL_KEEPV_IO_SENDING of s2n_hsl_keep.ml and the   *)
(*      invariant of the stuffer (the read cursor is not above the write     *)
(*      cursor);                                                             *)
(*  (2) the record is consumed as at the call of the handler, s2n_drv_in_rec *)
(*      conn ri [] s and s2n_drv_buf_in conn s, which the function does not  *)
(*      touch (its frame has no field of `in`, header_in, buffer_in): from   *)
(*      the same equality, S2N_HSL_KEEPV_IN_REC and S2N_HSL_KEEPV_BUF_IN;    *)
(*  (3) nothing is left of the handshake bytes of the records read beyond    *)
(*      the messages of the trace and of m: tls_hb (tr ++ [m]) ri = [], and  *)
(*      nothing is in rest (the statement of the mid state);                 *)
(*  (4) the handshake is not complete before m (the server's Finished may be *)
(*      in the trace, not the client's: ~(tls_nfin .. = 2); TLS_SRV_READS_   *)
(*      NFIN of common/tls13_server_nfin.ml gives it at the entry of         *)
(*      message_process), which keeps handshake.io owned (s2n_int_hio);      *)
(*  (5) managed_recv_io is clear (bit 8 of the first word of the             *)
(*      connection): with it set, s2n_advance_message (step 5) calls         *)
(*      s2n_socket_quickack, which writes the byte at offset 4 of the        *)
(*      receive IO context and calls setsockopt, outside every frame of the  *)
(*      statements. s2n_cfg_ok pins neither managed_recv_io nor              *)
(*      managed_send_io (scope: the application sets its own callbacks): it  *)
(*      should, and then (5) follows from the invariant.                     *)
(* The numeric antecedent is 2080 <= n: the committed theorem needs a window *)
(* of sk + 2080 bytes below the stack pointer (the frames of the function    *)
(* and of its callees) and the contract has sk + n.                          *)
(*                                                                           *)
(* THE FRAME is that of the contracts of the handlers: the stack window, the *)
(* thread-local block, AWS-LC's region, errno and the regions of the         *)
(* allocator. The committed theorem has a frame of fields; the objects of    *)
(* the invariant outside the fields that the function writes are kept by     *)
(* the lift, not by the frame, as for the handlers.                          *)
(*                                                                           *)
(* WHERE THE PROOF COMES FROM. The committed theorem of s2n_finish_read      *)
(* (with the contracts of its five steps: the transcript update, the wipe,   *)
(* the secrets and the key schedule updates, s2n_advance_message; the key    *)
(* schedule update is still a contract of that theorem) and, for the         *)
(* invariant, S2N_HSL_INT_HIO_APPEND, S2N_ABSORBED_RECV and the lemmas of    *)
(* s2n_hsl_defs.ml for a message that the driver absorbs; the abstract part  *)
(* of the post (the view of the trace with the message and no bytes left)    *)
(* is TLS_HB_OF_VIEW and TLS_VIEW_MID_MORE of common/tls13_server_iter.ml.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_finish_read"; "s2n_connection_size"; "libs2n_tls_size"];;

let s2n_hs_finish_read_contract = new_definition
 `s2n_hs_finish_read_contract (n:num) (cbw:num)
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
    !stackpointer returnaddress (h:H) g (m:byte list).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [EvMsg T m] /\ tls_g_rest g = [] /\
     tls_hb (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ri g) = [] /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_finish_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g s /\
               s2n_srv_io_sending conn m s /\
               s2n_drv_in_rec conn (tls_g_ri g) [] s /\
               s2n_drv_buf_in conn s /\
               ~bit 8 (read (memory :> bytes32 conn) s))
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv
                       aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol
                       inpf outpf live h'
                       (TlsGhost (tls_g_ss g)
                                 (APPEND (tls_g_tr g) [EvMsg T m]) []
                                 (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                 (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                       [] [] s /\
                     s2n_srv_pos_ok conn s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* the lemma: the contract for the message of a receive handler             *)

let S2N_HSL_FINISH_READ_CONTRACT_STMT =
 `!(n:num) (cbw:num) (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (sk:num) (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
   (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
   (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
   (sctx:int64) (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
   (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
   (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
   (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
   (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
   (dh:tls_dhf) (ptv:num->byte list->bool)
   (kct:num->byte list->num->byte list) (kss:num->byte list->num->byte list)
   (pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
   (mpc:num->int64->int64) (ksz:num->int32) (sko:num->N)
   (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32)
   (xv:num->int64->x509_obj option) (xo:num->X) (dhv:num->int64->bool)
   (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64) (tt:int64) (P:tls_prims)
   (cfg:tls_cfg).
     2080 <= n
     ==> s2n_hs_finish_read_contract n cbw pc imp hs12 sm12 sk tlsb ea el ev
         ka kl conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx
         inpf outpf intr regions align heap_repr live alloc free mdr mo mds H
         HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
         pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg`;;

let S2N_HSL_FINISH_READ_CONTRACT =
  assume_spec S2N_HSL_FINISH_READ_CONTRACT_STMT;;
