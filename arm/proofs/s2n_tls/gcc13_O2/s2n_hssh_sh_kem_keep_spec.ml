(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE KEM PARAMETERS THAT THE CALLBACKS OF THE SERVERHELLO KEEP (D1b-xv,    *)
(* item 4): the lemma of the callbacks of the list of the TLS 1.3            *)
(* ServerHello with the key-carrying contracts                               *)
(* (S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2 of                                   *)
(* s2n_hssh_server_hello_send_kx_callbacks_spec.ml) with the relation of     *)
(* the callbacks strengthened by one clause: the kex_params after the        *)
(* callback are those before in the regions of the KEM parameters that the   *)
(* last conjunct of s2n_int_fresh reads (toplevel_internal.ml):              *)
(*                                                                           *)
(*  - the 72 bytes of the three blobs of the server's KEM parameters, at     *)
(*    conn + 680 (server_kem_group_params + 16);                             *)
(*  - the key slot of the curve of the server's KEM group (conn + 760);      *)
(*  - the 72 bytes of the three blobs of the client's KEM parameters, at     *)
(*    conn + 784 (client_kem_group_params + 16);                             *)
(*  - the key slot of the curve of the client's KEM group (conn + 864).      *)
(*                                                                           *)
(* s2n_hssh_kem_kept kx kx' says it for the kex_params kx before and kx'     *)
(* after (the 440 bytes at conn + 592, the numbers of s2n_hssh_slot and      *)
(* s2n_hssh_range). The relation of the three callbacks is the committed     *)
(* one (s2n_shkx_J_gcc13_O2: supported_versions and pre_shared_key change    *)
(* nothing, key_share has the key pair of s2n_hssh_jks) and the clause       *)
(* (s2n_shkx_JK_gcc13_O2): trivial for the first and the third callback,    *)
(* which leave the kex_params as they are.                                   *)
(*                                                                           *)
(* WHY THE LEMMA IS NEEDED: the last conjunct of s2n_int_fresh says that     *)
(* these regions are zero while no ServerHello is in the trace without its   *)
(* last message (the premise ~tls_sent_sh (BUTLAST ms)); the state after     *)
(* the handler of the ServerHello has the message in flight (the premise is  *)
(* true there) and the regions are those of the entry, which the invariant   *)
(* has zero. The callbacks of the extension list are the only part of the    *)
(* handler that writes the kex_params; their theorem (the contracts of       *)
(* s2n_extension_send_gen_spec.ml and the key-carrying ones) leaves the      *)
(* kex_params unconstrained afterwards but for the 13 slots of s2n_hssh_jks, *)
(* and the theorem of the key share callback (s2n_server_key_share_send_     *)
(* spec.ml) has the key at 608, the hybrid key at 760 and 24 bytes at 832    *)
(* in its frame without saying that the ECDHE branch (which the lemma        *)
(* covers: the curve is not NULL, the KEM of the client is NULL) leaves them *)
(* alone. The other regions are outside its frame, so that its frame gives   *)
(* them.                                                                     *)
(*                                                                           *)
(* STATUS: AN ASSUMED SPEC, TO BE PROVED. The statement is that of the       *)
(* committed lemma with s2n_shkx_JK_gcc13_O2 for s2n_shkx_J_gcc13_O2         *)
(* (built from it by substituting the constant); the committed lemma         *)
(* follows from it (the relation JK implies J, in the positive position of   *)
(* the contract). The proof is that of the committed lemma                   *)
(* (s2n_hssh_server_hello_send_kx_callbacks_proof.ml) with the clause for    *)
(* the key share callback, which needs the ECDHE branch of                   *)
(* s2n_server_key_share_send to say that conn + 760 and the 24 bytes at      *)
(* conn + 832 are unchanged (its other regions are outside its frame) and    *)
(* that statement carried through the generalised contract, the extension    *)
(* list and the live-block variant.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_kx_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_server_hello_send_kx_callbacks_spec.ml";;

let () = assert (layout "s2n_kem_srv_pkey" = 760 &&
                 layout "s2n_connection__kex_params__server_kem_group_params"
                  + 16 = 680 &&
                 layout "s2n_connection__kex_params__client_kem_group_params"
                  + 16 = 784 &&
                 layout "s2n_connection__kex_params__client_kem_group_params"
                  + 96 = 864 &&
                 layout "s2n_connection__kex_params" = 592);;

(* the n bytes of the kex_params kx at the connection offset off, as a      *)
(* number                                                                   *)

let s2n_hssh_range = new_definition
 `s2n_hssh_range (kx:num) (off:num) (n:num):num =
    (kx DIV 2 EXP (8 * (off - s2n_connection__kex_params))) MOD
    2 EXP (8 * n)`;;

(* the regions of the KEM parameters that the last conjunct of s2n_int_fresh *)
(* reads are the same in the kex_params kx' as in kx                         *)

let s2n_hssh_kem_kept = new_definition
 `s2n_hssh_kem_kept (kx:num) (kx':num) <=>
    s2n_hssh_range kx' 680 72 = s2n_hssh_range kx 680 72 /\
    s2n_hssh_slot kx' 760 = s2n_hssh_slot kx 760 /\
    s2n_hssh_range kx' 784 72 = s2n_hssh_range kx 784 72 /\
    s2n_hssh_slot kx' 864 = s2n_hssh_slot kx 864`;;

(* the relation of the callbacks of the ServerHello with the clause *)

let s2n_shkx_JK_gcc13_O2 = new_definition
 `s2n_shkx_JK_gcc13_O2 (kv:num->int64->kex_obj option)
    (pkv:num->int64->num option) (pub:num->num->byte list) (ciana:int16)
    (cnid:int32) (ccs:byte) (j:num) (d:byte list) (kx:num) (kx':num)
    (m:num) (m':num) <=>
    s2n_shkx_J_gcc13_O2 kv pkv pub ciana cnid ccs j d kx kx' m m' /\
    s2n_hssh_kem_kept kx kx'`;;

(* the statement: the committed lemma for the strengthened relation *)

let S2N_HSSH_SH_KEM_KEEP_STMT =
  let stmt = subst [`s2n_shkx_JK_gcc13_O2`, `s2n_shkx_J_gcc13_O2`]
               S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2_STMT in
  if frees stmt <> [] || stmt = S2N_SHKX_TLS13_KXCALLBACKS_GCC13_O2_STMT
  then failwith "S2N_HSSH_SH_KEM_KEEP_STMT" else stmt;;

let S2N_HSSH_SH_KEM_KEEP = assume_spec S2N_HSSH_SH_KEM_KEEP_STMT;;
