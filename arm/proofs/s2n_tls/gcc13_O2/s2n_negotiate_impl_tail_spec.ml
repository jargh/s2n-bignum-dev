(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAIL OF s2n_negotiate_impl: what its proof assumes, and the           *)
(* statement that it proves (the proof is in                                 *)
(* s2n_negotiate_impl_tail_proof.ml).                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_clean_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_send_callees_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_secrets_clean"; "s2n_post_handshake_send"; "s2n_stuffer_resize";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__alloced";
   "s2n_connection_size"; "APPLICATION_DATA"];;

(* ------------------------------------------------------------------------- *)
(* The invariant of the end of the call: the parts of the postcondition of   *)
(* the done outcome of s2n_drv_post (s2n_negotiate_impl_spec.ml) that are    *)
(* about the state: the abstract invariant and its head, the callbacks'      *)
(* region, the memory part, the internal part of a boundary (the secrets     *)
(* wiped), the heap and the application keys.                                *)
(* ------------------------------------------------------------------------- *)

let s2n_imt_done = new_definition
 `s2n_imt_done (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g s /\
    s2n_srv_heap conn live h s /\
    s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s`;;

(* ------------------------------------------------------------------------- *)
(* The tail with the premise that the bytes sent are all the bytes written.  *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_TAIL_STMT =
  s2n_imr_add_pre
    (s2n_imr_add_pre S2N_NEGOTIATE_IMPL_TAIL_GCC13_O2_STMT
       `tls_g_S g = tls_g_wire P g`)
    `~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)`;;

let () = s2n_imr_check_stmt "S2N_IMR_TAIL_STMT" S2N_IMR_TAIL_STMT;;

(* ------------------------------------------------------------------------- *)
(* The lifts of the three callees of the tail to the invariant (assumed).    *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_CLEAN_STMT = s2n_imr_mk_lift `240 <= n`
 `\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
      read PC s = word(pc + s2n_tls13_secrets_clean) /\
      read X30 s = returnaddress /\
      read SP s = stackpointer /\
      read X0 s = conn /\
      read (memory :> bytes(ea,el)) s = ev /\
      heap_repr h s /\
      s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
      tls_in_done P cfg g /\ tls_g_hb g = []`
 `\s. read PC s = returnaddress /\
      heap_repr h s /\ MEM (conn,s2n_connection_size) (live h) /\
      read (memory :> bytes(ea,el)) s = ev /\
      read X0 s = word 0 /\
      s2n_imt_done pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`;;

let S2N_IMR_PSEND_STMT = s2n_imr_mk_lift `240 <= n`
 `\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
      read PC s = word(pc + s2n_post_handshake_send) /\
      read X30 s = returnaddress /\
      read SP s = stackpointer /\
      read X0 s = conn /\ read X1 s = blocked /\
      read (memory :> bytes(ea,el)) s = ev /\
      heap_repr h s /\ tls_g_hb g = [] /\
      tls_g_fl g = [] /\ tls_in_done P cfg g /\
      s2n_imt_done pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`
 `\s. read PC s = returnaddress /\
      read (memory :> bytes(ea,el)) s = ev /\
      read X0 s = word 0 /\
      (?h'. heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
            read (memory :> bytes32 (word_add conn
              (word s2n_connection__handshake__io__blob__size))) s = word 0 /\
            ~bit 2 (read (memory :> bytes8 (word_add conn
              (word s2n_connection__handshake__io__alloced))) s) /\
            s2n_imt_done pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
              kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h'
              g s)`;;

let S2N_IMR_RESIZE_STMT = s2n_imr_mk_lift `240 <= n`
 `\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
      read PC s = word(pc + s2n_stuffer_resize) /\
      read X30 s = returnaddress /\
      read SP s = stackpointer /\
      read X0 s = word_add conn (word s2n_connection__handshake__io) /\
      read X1 s = word 0 /\
      read (memory :> bytes(ea,el)) s = ev /\
      heap_repr h s /\
      read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__blob__size))) s = word 0 /\
      ~bit 2 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s) /\
      s2n_imt_done pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`
 `\s. read PC s = returnaddress /\
      heap_repr h s /\ MEM (conn,s2n_connection_size) (live h) /\
      read (memory :> bytes(ea,el)) s = ev /\
      read X0 s = word 0 /\
      s2n_imt_done pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
        cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`;;

let () = List.iter (fun (n,t) -> s2n_imr_check_stmt n t)
  ["S2N_IMR_CLEAN_STMT",S2N_IMR_CLEAN_STMT;
   "S2N_IMR_PSEND_STMT",S2N_IMR_PSEND_STMT;
   "S2N_IMR_RESIZE_STMT",S2N_IMR_RESIZE_STMT];;

let S2N_IMR_CLEAN = assume_spec S2N_IMR_CLEAN_STMT;;
let S2N_IMR_PSEND = assume_spec S2N_IMR_PSEND_STMT;;
let S2N_IMR_RESIZE = assume_spec S2N_IMR_RESIZE_STMT;;

(* ------------------------------------------------------------------------- *)
(* The invariant of the end of the call is blind to what the code between    *)
(* the lifts writes: the stack window, the thread-local block, *blocked and  *)
(* errno (the statement of S2N_IMW_ENV_BLIND_INV with s2n_imt_done in place  *)
(* of s2n_drv_inv; assumed).                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_ENV_BLIND_DONE_STMT =
  let c = find_term (fun t -> is_const t &&
                      fst(dest_const t) = "s2n_drv_inv")
            S2N_IMW_ENV_BLIND_INV_STMT in
  let tyi = type_match (get_const_type "s2n_imt_done") (type_of c) [] in
  s2n_imr_replace c (mk_const("s2n_imt_done",tyi)) S2N_IMW_ENV_BLIND_INV_STMT;;

let () = s2n_imr_check_stmt "S2N_IMR_ENV_BLIND_DONE_STMT"
           S2N_IMR_ENV_BLIND_DONE_STMT;;

let S2N_IMR_ENV_BLIND_DONE = assume_spec S2N_IMR_ENV_BLIND_DONE_STMT;;
