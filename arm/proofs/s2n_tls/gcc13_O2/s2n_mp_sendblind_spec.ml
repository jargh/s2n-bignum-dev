(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The invariant inside a call of a receive handler that has returned        *)
(* (s2n_srv_inv_send_in: the message m of the handler in flight) is blind to *)
(* the stack window of the caller and to the thread-local block              *)
(* (S2N_MP_SENDBLIND, assumed).                                              *)
(*                                                                           *)
(* WHY. After the handler s2n_handshake_message_process calls, between the   *)
(* return of the handler and the call of s2n_finish_read, only its own stack *)
(* frame and the stack frames of its callees change (the error blinding with *)
(* a NULL guard, the event checkpoint without a callback): the invariant of  *)
(* the contract of s2n_finish_read (S2N_HSL_FINISH_READ_CONTRACT) is the     *)
(* one that the contract of the handler gives at its return, and it must     *)
(* hold at the call of s2n_finish_read. It reads no byte of the stack window *)
(* (the stack window is apart from the regions of the allocator, which       *)
(* contain the connection and everything that the invariant reads through    *)
(* its pointers: s2n_srv_env_hyp) and none of the thread-local block. This   *)
(* is the lemma that the foots of the handlers (s2n_hsl_blind of             *)
(* s2n_hsl_defs.ml, F3) ask for, for the footprint made of these two         *)
(* regions only.                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let S2N_MP_SENDBLIND_STMT =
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
    s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
      P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
    ==> s2n_hsl_blind
          (\s'. s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                  aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                  outpf live h g s')
          [word_sub stackpointer (word(sk + w)),sk + w;
           tlsb,libs2n_tls_size] s`;;

let S2N_MP_SENDBLIND = assume_spec S2N_MP_SENDBLIND_STMT;;
