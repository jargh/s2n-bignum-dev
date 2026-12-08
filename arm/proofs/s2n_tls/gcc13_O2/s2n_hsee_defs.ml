(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness hypotheses (the parameter foot of s2n_hs_send_contract_rep, *)
(* s2n_hsl_defs.ml) of the handlers of EncryptedExtensions, Certificate and  *)
(* CertificateVerify, and the facts about the state that their committed     *)
(* theorems need and the invariant of the top-level statement does not give  *)
(* (the "gaps", listed per handler).                                         *)
(*                                                                           *)
(* The foot of a handler is the conjunction of                               *)
(*  - s2n_hsl_blind J W s, with J the part s2n_hsl_rest of the invariant     *)
(*    that the handler does not write (what it writes is read by the         *)
(*    predicates s2n_srv_io_msg and s2n_srv_int_core, which the              *)
(*    postcondition of the contract restates) and W the regions of the       *)
(*    footprint of the handler: J holds at every state that agrees with s on *)
(*    every byte outside W (it will be replaced by a lemma of the heap part  *)
(*    of the invariant, whose predicates read memory only at the pointers of *)
(*    the state: the connection, the blocks of the heap, the key objects);   *)
(*  - the gap of the handler: facts about the entry state s that the theorem *)
(*    of the handler asks and that the invariant does not give.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_encrypted_extensions_send_spec.ml";;

let () = ignore(map layout
  ["s2n_config_size"; "s2n_connection__config";
   "s2n_connection__extension_requests_sent"]);;

(* ------------------------------------------------------------------------- *)
(* EncryptedExtensions (s2n_encrypted_extensions_send).                      *)
(*                                                                           *)
(* The facts that the committed theorem asks and the invariant gives, so     *)
(* that they are not in the gap: the application protocol of the connection  *)
(* (the 256 bytes of the field) has a 0 byte, the size of the QUIC           *)
(* transport parameters is 0 and no maximum fragment length is negotiated    *)
(* (s2n_cfg_ok); the count of the extension list of EncryptedExtensions (5   *)
(* entries), the fields (iana, response required, minimum version) of the    *)
(* five extension types and the table that maps the iana value to the        *)
(* extension id (s2n_lib_static of the environment); the bits of the         *)
(* requests received (server_name, ALPN) come from extensions of the last    *)
(* ClientHello (s2n_int_ch); the slot of strlen in the GOT (the environment  *)
(* has it, and the callback of ALPN takes it from the data segment of the    *)
(* library: s2n_hsee_ee_sx_spec.ml).                                         *)
(*                                                                           *)
(* The gap, in words (c is the connection, cc its 4280 bytes at s):          *)
(*  1. the configuration of the connection (the s2n_config_size bytes at     *)
(*     the pointer in the connection, which the should-send callback of the  *)
(*     QUIC extension reads) is apart from the stack window of the handler,  *)
(*     the thread-local block, the connection and the blob of handshake.io   *)
(*     (the invariant has the configuration in a block of the allocator      *)
(*     that is apart from the blocks that the connection owns: s2n_int_heap; *)
(*     the rest follows from the environment, by a lemma of the heap part).  *)
(* The room of the message in handshake.io (the write cursor is 4 after the  *)
(* header and the blob has at least 17413 bytes: s2n_int_hio, with the       *)
(* message not after the Finished of the client) is not in the gap.          *)
(*                                                                           *)
(* The footprint W: the stack window of the handler, the thread-local block, *)
(* the blob of handshake.io from the write cursor to its end, the 9 bytes of *)
(* the write cursor, the high water mark and the flags of handshake.io, the  *)
(* 3 bytes of the requests sent.                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_hsee_ee_gap = new_definition
 `s2n_hsee_ee_gap (conn:int64) (tlsb:int64) (sk:num) (n:num) (sp:int64)
    (s:armstate) <=>
    ALL (nonoverlapping (read (memory :> bytes64 (word_add conn
                          (word s2n_connection__config))) s,
                         s2n_config_size))
        [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size;
         conn,s2n_connection_size;
         read (memory :> bytes64 (word_add conn
           (word s2n_connection__handshake__io__blob__data))) s,
         val(read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__io__blob__size))) s)]`;;

let s2n_hsee_ee_foot = new_definition
 `s2n_hsee_ee_foot (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (tlsb:int64) (sk:num) (n:num)
    (sp:int64) (h:H) (g:tls_ghost) (s:armstate) <=>
    s2n_hsl_blind
      (\s'. s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
              kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live
              h g s')
      [word_sub sp (word(sk + n)),sk + n;
       tlsb,libs2n_tls_size;
       word_add (read (memory :> bytes64
           (word_add conn
             (word s2n_connection__handshake__io__blob__data))) s)
         (word(val(read (memory :> bytes32
           (word_add conn
             (word s2n_connection__handshake__io__write_cursor))) s))),
       val(read (memory :> bytes32
           (word_add conn
             (word s2n_connection__handshake__io__blob__size))) s) -
       val(read (memory :> bytes32
           (word_add conn
             (word s2n_connection__handshake__io__write_cursor))) s);
       word_add conn (word s2n_connection__handshake__io__write_cursor),9;
       word_add conn (word s2n_connection__extension_requests_sent),3] s /\
    s2n_hsee_ee_gap conn tlsb sk n sp s`;;
