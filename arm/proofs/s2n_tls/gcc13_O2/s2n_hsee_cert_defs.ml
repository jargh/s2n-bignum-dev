(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness hypothesis (the parameter foot of s2n_hs_send_contract_rep, *)
(* s2n_hsl_defs.ml) of the handler of the Certificate message of the server  *)
(* (s2n_server_cert_send), and the facts about the entry state that its      *)
(* committed theorem needs and the invariant of the top-level statement does *)
(* not give (the gap). The foot is the conjunction of                        *)
(*  - s2n_hsl_blind J W s: the part s2n_hsl_rest of the invariant that the   *)
(*    handler does not write is blind to its footprint W (the stack window,  *)
(*    the thread-local block, the blob of handshake.io from the write        *)
(*    cursor, the 9 bytes of the write cursor, the high water mark and the   *)
(*    flags, the 3 bytes of the requests sent): it holds at every state that *)
(*    agrees with s on every byte outside W;                                 *)
(*  - the gap s2n_hsee_cert_gap.                                             *)
(*                                                                           *)
(* The gap, in words (chk is the pointer to the struct                       *)
(* s2n_cert_chain_and_key of the connection, cch the pointer to its chain,   *)
(* "the chain" the list of the structs s2n_cert that cch heads):             *)
(*  1. for the chain (as the list of pointers and the bytes of the           *)
(*     certificates that memory has, whatever the chain is): the struct and  *)
(*     the data of each certificate are apart from the memory that the       *)
(*     handler writes (the stack window, the thread-local block, the         *)
(*     connection and the blob of handshake.io);                             *)
(*  2. the struct s2n_cert_chain_and_key (88 bytes) and the head pointer of  *)
(*     the chain (8 bytes) are apart from that memory.                       *)
(* The invariant gives the rest, so that it is not in the gap: the data      *)
(* pointer of every certificate of the chain is not NULL (s2n_chain_rel),    *)
(* the struct s2n_cert_chain_and_key is a block of the allocator, which does *)
(* not wrap around the address space (s2n_int_heap), the room in             *)
(* handshake.io for the whole message (the blob has at least 17413 bytes     *)
(* and the write cursor is 4 after the header: s2n_int_hio; the chain room   *)
(* of each certificate of the configuration is at most 17393: s2n_cfg_rel),  *)
(* the message fits the 3 bytes of the length of a handshake message, the    *)
(* chain and key has no OCSP response and no list of certificate timestamps  *)
(* (the sizes are 0: s2n_cfg_ok, for the default certificate that the        *)
(* stored choice selects), the certificates of the configuration are well    *)
(* formed (between 1 and 2 EXP 24 - 1 bytes: s2n_cfg_rel), and the static    *)
(* data of the image (s2n_lib_static of the environment): the counts of the  *)
(* extension lists CERTIFICATE (2) and EMPTY (0) and the fields (iana,       *)
(* response required, minimum version) of their two types.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_cert_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cert_status_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_sct_list_should_send_spec.ml";;

let () = ignore(map layout
  ["s2n_connection__handshake_params__our_chain_and_key";
   "s2n_cert_chain__head"; "s2n_cert_size"; "s2n_cert_chain_and_key_size";
   "s2n_cert_chain_and_key__ocsp_status__size";
   "s2n_cert_chain_and_key__sct_list__size";
   "data_extension_lists"; "data_s2n_extension_ianas_to_ids";
   "data_s2n_cert_status_extension"; "data_s2n_server_sct_list_extension";
   "S2N_EXTENSION_LIST_CERTIFICATE"; "S2N_EXTENSION_LIST_EMPTY";
   "s2n_extension_type_list_size"; "s2n_extension_type_list__count"]);;

(* the pointer to the chain and key of the connection, the link of the head  *)
(* of its chain                                                              *)

let s2n_hsee_chk = new_definition
 `s2n_hsee_chk (conn:int64) (s:armstate) : int64 =
    read (memory :> bytes64 (word_add conn
      (word s2n_connection__handshake_params__our_chain_and_key))) s`;;

let s2n_hsee_cert_head = new_definition
 `s2n_hsee_cert_head (conn:int64) (s:armstate) : int64 =
    word_add (read (memory :> bytes64 (s2n_hsee_chk conn s)) s)
             (word s2n_cert_chain__head)`;;

let s2n_hsee_cert_gap = new_definition
 `s2n_hsee_cert_gap (tlsb:int64) (sk:num) (n:num) (sp:int64)
    (conn:int64) (s:armstate) <=>
    (!(chain:(int64#byte list)list) (cdata:int64->int64).
       s2n_scc_chain_gcc13_O2 cdata (s2n_hsee_cert_head conn s) chain s
       ==> ALL (\(p,c).
                  ALL (nonoverlapping (p,s2n_cert_size))
                   [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size;
                    conn,s2n_connection_size;
                    read (memory :> bytes64 (word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s,
                    val(read (memory :> bytes32 (word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s)] /\
                  ALL (nonoverlapping (cdata p,LENGTH c))
                   [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size;
                    conn,s2n_connection_size;
                    read (memory :> bytes64 (word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s,
                    val(read (memory :> bytes32 (word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s)])
               chain) /\
    ALL (\r. ALL (nonoverlapping r)
           [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size;
            conn,s2n_connection_size;
            read (memory :> bytes64 (word_add conn
              (word s2n_connection__handshake__io__blob__data))) s,
            val(read (memory :> bytes32 (word_add conn
              (word s2n_connection__handshake__io__blob__size))) s)])
        [s2n_hsee_chk conn s,s2n_cert_chain_and_key_size;
         s2n_hsee_cert_head conn s,8]`;;

let s2n_hsee_cert_foot = new_definition
 `s2n_hsee_cert_foot (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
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
    s2n_hsee_cert_gap tlsb sk n sp conn s`;;
