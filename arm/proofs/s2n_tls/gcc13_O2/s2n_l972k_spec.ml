(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The repaired statement of the blindness of the kept parts of the          *)
(* invariant of the drivers to the regions that the tail L972 of the write   *)
(* pass writes (S2N_L972K_BLIND0): s2n_l972_kept_spec.ml has two defects,    *)
(* which this file repairs:                                                  *)
(*                                                                           *)
(*  - s2n_l972_kept0 has the parts s2n_drv_in_rec conn (tls_g_ri g) [] and   *)
(*    s2n_drv_buf_in, which the invariant of the drivers (s2n_drv_inv) does  *)
(*    not give: they are hypotheses of the statements of the handlers (true  *)
(*    inside a call of a handler: the header of the record is complete and   *)
(*    the record is in the stuffer in), not parts of the invariant of the    *)
(*    write pass (the record is wiped there, and no record has been read at  *)
(*    the start). s2n_l972k_kept1 is s2n_l972_kept0 without them, and with   *)
(*    the three input-side parts of s2n_drv_mem that the tail does not       *)
(*    touch (the pending input, s2n_srv_in_rel and s2n_srv_in_status), at    *)
(*    the request of the lifts: they read the cursors and the bytes of the   *)
(*    input stuffers, outside s2n_l972_W.                                    *)
(*  - s2n_int_heap (through s2n_int_shape, s2n_int_blobs and s2n_owned)      *)
(*    reads the flags byte of the stuffer out (the byte at conn + 1788: the  *)
(*    bits alloced, growable and tainted), which is in the region            *)
(*    (conn + out + 24, 13) of s2n_l972_W: a state that agrees with the      *)
(*    entry outside s2n_l972_W may have that byte cleared, and then          *)
(*    s2n_int_heap fails. The wipe of out keeps the bits alloced and         *)
(*    growable and clears the bit tainted (which s2n_stuffer_raw_write sets  *)
(*    when a record is written); s2n_l972k_oflags is what the parts need of  *)
(*    the byte in the final state: the two bits as in the entry state, and   *)
(*    the bit tainted clear when the data pointer is NULL (s2n_int_blobs).   *)
(*                                                                           *)
(* The configuration relation (S2N_L972_KBLIND0_CFG) is true as committed.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_kept_spec.ml";;

let s2n_l972k_oflags = new_definition
 `s2n_l972k_oflags (conn:int64) (s:armstate) (s':armstate) <=>
    let fl = read (memory :> bytes8
                (word_add conn (word (s2n_connection__out + 36)))) s
    and fl' = read (memory :> bytes8
                (word_add conn (word (s2n_connection__out + 36)))) s' in
    (bit 0 fl' <=> bit 0 fl) /\ (bit 1 fl' <=> bit 1 fl) /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__out))) s = word 0
     ==> ~bit 2 fl')`;;

let s2n_l972k_kept1 = new_definition
 `s2n_l972k_kept1 (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (P:tls_prims) (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64)
    (rctx:int64) (sctx:int64) (io:int64) (iol:num) (inpf:num->byte list)
    (outpf:num->byte list) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_ok pc conn s /\
    s2n_srv_pending_in conn s = tls_g_rest g /\
    s2n_srv_in_rel conn s /\
    s2n_srv_in_status conn s /\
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

(* the committed statement with the flags of out in the antecedent and the   *)
(* repaired conclusion                                                       *)
let S2N_L972K_BLIND0_STMT =
  let vs,body = strip_forall S2N_L972_KBLIND0_STMT in
  let ant,_ = dest_imp body in
  let fl = `s2n_l972k_oflags (conn:int64) (s:armstate) (s':armstate)` in
  list_mk_forall(vs,mk_imp(list_mk_conj(conjuncts ant @ [fl]),
    `s2n_l972k_kept1 (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
       (P:tls_prims) (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64)
       (rctx:int64) (sctx:int64) (io:int64) (iol:num) (inpf:num->byte list)
       (outpf:num->byte list) (live:H->(int64#num)list) (h:H)
       (g:tls_ghost) (s':armstate)`));;

let () = if frees S2N_L972K_BLIND0_STMT <> []
         then failwith "S2N_L972K_BLIND0_STMT: free variables";;

let S2N_L972K_BLIND0 = assume_spec S2N_L972K_BLIND0_STMT;;
