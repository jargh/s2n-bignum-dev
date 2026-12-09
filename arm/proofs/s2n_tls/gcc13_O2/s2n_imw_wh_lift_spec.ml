(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma of the lift of s2n_handshake_write_header to the      *)
(* write pass of s2n_negotiate_impl (S2N_IMW_WRITE_HEADER of                 *)
(* s2n_negotiate_impl_write_spec.ml; the proof is in                         *)
(* s2n_imw_wh_lift_proof.ml), ASSUMED until the owner of the invariant       *)
(* proves it (it is the lemma S2N_IMW_KBLIND_CCS of the same spec file with  *)
(* the four header bytes in place of the one byte of the change_cipher_spec  *)
(* record).                                                                  *)
(*                                                                           *)
(* The header writer is called on the stuffer handshake.io of the            *)
(* connection when it is empty (the read and write cursors are 0), with the  *)
(* state of the invariant inside a call: it writes the four bytes of the     *)
(* header [mt; 0; 0; 0] at the start of the blob, advances the write cursor  *)
(* and the high water mark (the two 4-byte fields at the offset of the       *)
(* write cursor), and uses the stack and the thread-local block. The part of *)
(* the invariant that the handler does not describe (s2n_hsl_rest: the ties  *)
(* of the callbacks' region, the memory part, the internal part without the  *)
(* stuffer handshake.io, the heap part) holds at every state whose memory    *)
(* agrees with that of the entry state outside these four regions.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__write_cursor"];;

let S2N_IWH_BLIND_STMT =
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
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
       cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_srv_io_msg conn [] s /\
     s2n_hsl_hio_ok conn live h (tls_g_tr g) s
     ==> s2n_hsl_blind
          (\s'. s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                  cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                  live h g s')
          [word_sub stackpointer (word(sk + n)),sk + n;
           tlsb,libs2n_tls_size;
           read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__handshake__io__blob__data))) s,4;
           word_add conn (word s2n_connection__handshake__io__write_cursor),8]
          s`;;


let () = if frees S2N_IWH_BLIND_STMT <> []
         then failwith "S2N_IWH_BLIND_STMT: free variables";;

let S2N_IWH_BLIND = assume_spec S2N_IWH_BLIND_STMT;;
