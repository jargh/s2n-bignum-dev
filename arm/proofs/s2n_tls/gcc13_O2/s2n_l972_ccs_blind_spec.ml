(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness of the invariant of the drivers to the regions that the     *)
(* tail L972 of the write pass writes for a change_cipher_spec record (the   *)
(* case B of s2n_l972_cases.ml, the glue of s2n_l972_ccs_glue_spec.ml).      *)
(*                                                                           *)
(* The tail writes, for a change_cipher_spec record, only: the stack window, *)
(* the thread-local block, errno, the cursors and the flags byte of out and  *)
(* of handshake.io (the 13 bytes from the read cursor), the bytes of their   *)
(* blobs up to the high water marks, and the message number                  *)
(* (s2n_l972cc_W, 8 regions: the secrets update of the type 0 and the key    *)
(* schedule without keys change nothing but their stack frames). It writes   *)
(* neither AWS-LC's region, nor the handshake hashes, nor the secrets, nor   *)
(* the crypto parameters: the parts of the invariant that read those and not *)
(* the written regions hold at the final state as they did at the entry,     *)
(* for the same ghost state: the parts of s2n_l972k_kept1 (which          *)
(* s2n_l972k_spec.ml has blind to the larger set s2n_l972_W of all the       *)
(* cases) and the six parts of the record layer, the hashes, the secrets,    *)
(* the AEAD contexts and the key exchange (s2n_l972cc_kept2). The parts that *)
(* read the written fields (out, handshake.io, the position) are not here:   *)
(* the lift of the tail proves them from the postcondition of the glue.     *)
(* The statement is that of S2N_L972K_BLIND0 (the antecedent has the flags   *)
(* byte of out, s2n_l972k_oflags) with the narrower agreement premise.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972k_spec.ml";;

let s2n_l972cc_W = new_definition
 `s2n_l972cc_W (stackpointer:int64) (sk:num) (n:num) (tlsb:int64)
    (eloc:int64) (conn:int64) (iodata:int64) (hwm:num) (obdata:int64)
    (ohwm:num) : (int64#num)list =
    [word_sub stackpointer (word (sk + n)),sk + n; tlsb,libs2n_tls_size;
     eloc,4; word_add conn (word (s2n_connection__out + 24)),13;
     obdata,ohwm; word_add conn (word (s2n_connection__handshake__io + 24)),13;
     iodata,hwm;
     word_add conn (word s2n_connection__handshake__message_number),4]`;;

let s2n_l972cc_kept2 = new_definition
 `s2n_l972cc_kept2 (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (ka:int64) (kl:num)
    (P:tls_prims) (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64)
    (rctx:int64) (sctx:int64) (io:int64) (iol:num) (inpf:num->byte list)
    (outpf:num->byte list) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_l972k_kept1 pc imp hs12 sm12 P cfg conn recvf sendf rctx sctx io iol
      inpf outpf live h g s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_int_misc conn g s /\
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_fl g) s /\
    s2n_drv_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s`;;

(* the statement of S2N_L972K_BLIND0 with the narrower agreement premise     *)
(* (the premise of S2N_L972_KBLIND0 is that of s2n_l972_W, of the 25         *)
(* regions of all the cases) and the larger conclusion                       *)
let S2N_L972CC_BLIND_STMT =
  let vs,body = strip_forall S2N_L972K_BLIND0_STMT in
  let ant,_ = dest_imp body in
  let agree = `!a:int64. ALL (nonoverlapping (a,1))
      (s2n_l972cc_W stackpointer sk n tlsb eloc conn
         (read (memory :> bytes64 (word_add conn
           (word s2n_connection__handshake__io__blob__data))) s)
         (val(read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__io__high_water_mark))) s))
         (read (memory :> bytes64 (word_add conn
           (word s2n_connection__out__blob__data))) s)
         (val(read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__high_water_mark))) s)))
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s` in
  let isagree c =
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "s2n_l972_W")) c in
  let ant' = map (fun c -> if isagree c then agree else c) (conjuncts ant) in
  if length (filter isagree (conjuncts ant)) <> 1
  then failwith "S2N_L972CC_BLIND_STMT: the agreement premise" else
  list_mk_forall(vs,mk_imp(list_mk_conj ant',
    `s2n_l972cc_kept2 (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
       (mds:num->int64) (mdr:num->int64->num->byte list->bool)
       (blkv:num->int64->num option)
       (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
       (kv:num->int64->kex_obj option) (ka:int64) (kl:num)
       (P:tls_prims) (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64)
       (rctx:int64) (sctx:int64) (io:int64) (iol:num) (inpf:num->byte list)
       (outpf:num->byte list) (live:H->(int64#num)list) (h:H)
       (g:tls_ghost) (s':armstate)`));;

let () = if frees S2N_L972CC_BLIND_STMT <> []
         then failwith "S2N_L972CC_BLIND_STMT: free variables";;

let S2N_L972CC_BLIND = assume_spec S2N_L972CC_BLIND_STMT;;
