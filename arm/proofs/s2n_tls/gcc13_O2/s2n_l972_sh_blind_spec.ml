(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness of the kept parts of the invariant to the regions that the  *)
(* tail L972 of the write pass writes when the message in flight is the      *)
(* ServerHello (S2N_L972SH_BLIND2 and S2N_L972SH_BLIND2_CFG).                *)
(*                                                                           *)
(* S2N_L972K_BLIND1 and S2N_L972_KBLIND1_CFG (s2n_l972k_blind1_spec.ml) are  *)
(* for the regions s2n_l972_W that the tail writes in all its cases. The     *)
(* secrets update of the ServerHello (the secrets of the type 2) frees the   *)
(* keys of the key exchange and wipes its KEM blobs, so that it writes ten   *)
(* more regions of the connection: the pointers to the keys of the ECDHE     *)
(* parameters of the server and of the client, the pointers to the keys of   *)
(* the curves of their KEM group parameters, and the six blobs of the KEM    *)
(* parameters (public key, private key and shared secret, of the server and  *)
(* of the client). The parts of the invariant that read those regions are    *)
(* some clauses of the freshness part of the connection (s2n_int_fresh).     *)
(* The statements here are those of the case of the regions s2n_l972_W with  *)
(* two changes: the regions are s2n_l972sh_W2 (the regions s2n_l972_W and    *)
(* the ten regions) and the freshness part is s2n_l972sh_fresh_core, which   *)
(* is s2n_int_fresh without the clauses that read the ten regions (the lift  *)
(* of the ServerHello proves them from the postcondition of the secrets      *)
(* update). All the other parts of the invariant are as in S2N_L972K_BLIND1. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972k_blind1_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_all_keyshares_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_wak_sekey"; "s2n_wak_cekey"; "s2n_wak_skkey"; "s2n_wak_ckkey";
   "s2n_wak_spub"; "s2n_wak_spriv"; "s2n_wak_sss"; "s2n_wak_cpub";
   "s2n_wak_cpriv"; "s2n_wak_css"];;

(* the regions of the key exchange that the secrets update of the           *)
(* ServerHello writes besides those of s2n_l972_W: the four key slots and   *)
(* the six blobs                                                            *)
let s2n_l972sh_W2 = new_definition
 `s2n_l972sh_W2 (stackpointer:int64) (sk:num) (n:num) (tlsb:int64)
    (ka:int64) (kl:num) (eloc:int64) (conn:int64) (hs:int64) (sec:int64)
    (iodata:int64) (hwm:num) (obdata:int64) (ohwm:num) : (int64#num)list =
    APPEND
     (s2n_l972_W stackpointer sk n tlsb ka kl eloc conn hs sec iodata hwm
        obdata ohwm)
     [word_add conn (word s2n_wak_sekey),8;
      word_add conn (word s2n_wak_cekey),8;
      word_add conn (word s2n_wak_skkey),8;
      word_add conn (word s2n_wak_ckkey),8;
      word_add conn (word s2n_wak_spub),24;
      word_add conn (word s2n_wak_spriv),24;
      word_add conn (word s2n_wak_sss),24;
      word_add conn (word s2n_wak_cpub),24;
      word_add conn (word s2n_wak_cpriv),24;
      word_add conn (word s2n_wak_css),24]`;;

(* the freshness part without the clauses that read the slot of the key of   *)
(* the client (conn + 656) and the key slots and blobs of the KEM groups,    *)
(* which the secrets update of the ServerHello writes: the third and the     *)
(* fourth clause and the last one of s2n_int_fresh, and the key slot of the  *)
(* client in the list of the first clause                                    *)
let s2n_l972sh_fresh_core = new_definition
 `s2n_l972sh_fresh_core (conn:int64) (ms:(byte list)list) (s:armstate) <=>
    let chs = FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms in
    let fl = read (memory :> bytes8
          (word_add conn
            (word s2n_connection__client_hello__callback_invoked))) s in
    let config = read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s in
    (chs = []
     ==> ~bit 1 fl /\ ~bit 2 fl /\ ~bit 4 fl /\ ~bit 5 fl /\
         read (memory :> bytes
           (word_add conn
             (word s2n_connection__handshake_params__exact_sni_matches),64))
           s = 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__exact_sni_match_exists)))
           s = word 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__wc_sni_match_exists)))
           s = word 0 /\
         read (memory :> bytes8
           (word_add conn (word s2n_connection__server_name))) s = word 0 /\
         read (memory :> bytes
           (word_add conn
             (word s2n_connection__extension_requests_received),3)) s = 0 /\
         ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s =
                    word 0)
             [s2n_connection__kex_params__server_ecc_evp_params;
              s2n_connection__kex_params__mutually_supported_curves;
              s2n_connection__kex_params__mutually_supported_curves + 8;
              s2n_connection__kex_params__mutually_supported_curves + 16;
              s2n_connection__kex_params__mutually_supported_curves + 24;
              s2n_connection__kex_params__client_ecc_evp_params] /\
         read (memory :> bytes
           (word_add conn (word s2n_connection__client_hello),832)) s = 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__actual_protocol_version))) s = word 0) /\
    (~(chs = []) ==> ~bit 2 fl /\ ~bit 5 fl) /\
    (~(chs = [])
     ==> (let msc = s2n_connection__kex_params__mutually_supported_curves in
          ALL (\j. let p = read (memory :> bytes64
                             (word_add conn (word(msc + 8 * j)))) s in
                   p = word 0 \/
                   (j < LENGTH (s2n_pol_curve_list conn s) /\
                    p = EL j (s2n_pol_curve_list conn s) /\
                    tls_opt_all
                     (\ch. tls_opt_all
                           (\gs. MEM (read (memory :> bytes16 p) s) gs)
                           (tls_ch_groups ch))
                     (tls_msg_ch (LAST chs))))
              [0;1;2;3])) /\
    (~(chs = [])
     ==> read (memory :> bytes8
           (word_add conn (word s2n_connection__actual_protocol_version))) s =
         word 34) /\
    read (memory :> bytes8
      (word_add conn (word s2n_connection__server_protocol_version))) s =
    word 34 /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__psk_params__chosen_psk))) s =
    word 0 /\
    MEM (word 0:byte)
        (read (memory :> bytelist
          (word_add conn (word s2n_connection__server_name),
           s2n_connection__server_name_size)) s) /\
    read (memory :> bytes64
      (word_add conn
        (word s2n_connection__handshake__early_data_async_state__conn))) s =
    word 0 /\
    ALL (\k. s2n_sni_ptr conn k s = word 0 \/
             s2n_sni_ptr conn k s =
             read (memory :> bytes64
               (word_add config
                 (word(s2n_config__default_certs_by_type + 8 * (k MOD 4))))) s)
        [0;1;2;3;4;5;6;7] /\
    (read (memory :> bytes8
       (word_add conn (word s2n_connection__server_name))) s = word 0
     ==> read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__exact_sni_match_exists)))
           s = word 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__wc_sni_match_exists)))
           s = word 0) /\
    (~(chs = [])
     ==> ~(read (memory :> bytes8
             (word_add conn (word s2n_connection__server_name))) s = word 0)
         ==> tls_opt_all
              (\ch. ?d h r. tls_ch_ext ch (word 0) = SOME d /\
                            s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\
                            ~(h = []) /\ LENGTH h < 256 /\
                            read (memory :> bytes8
                              (word_add conn
                                (word s2n_connection__server_name))) s =
                            HD h)
              (tls_ms_ch ms)) /\
    val(read (memory :> bytes8
      (word_add conn
        (word s2n_connection__handshake_params__peer_sig_scheme_list__len)))
      s) <= 128 /\
    read (memory :> bytes8
      (word_add conn (word(s2n_connection__server_name + 255)))) s =
    word 0`;;

(* s2n_l972k_kept1 with the freshness part without the clauses that read   *)
(* the key slots and the blobs that the secrets update of the ServerHello   *)
(* writes                                                                   *)
let s2n_l972sh_kept2 = new_definition
 `s2n_l972sh_kept2 (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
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
    s2n_l972sh_fresh_core conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_map P conn s /\
    s2n_srv_heap conn live h s`;;

let l972sh_w2_subst (tm:term) : term =
  subst [`s2n_l972sh_W2`,`s2n_l972_W`] tm;;

let S2N_L972SH_BLIND2_STMT =
  let tm = l972sh_w2_subst S2N_L972K_BLIND1_STMT in
  let k1 = find_term (fun t -> is_const t &&
             fst(dest_const t) = "s2n_l972k_kept1") tm in
  let k2 = mk_mconst("s2n_l972sh_kept2",type_of k1) in
  subst [k2,k1] tm;;

let S2N_L972SH_BLIND2_CFG_STMT = l972sh_w2_subst S2N_L972_KBLIND1_CFG_STMT;;

let () = if frees S2N_L972SH_BLIND2_STMT <> [] ||
            frees S2N_L972SH_BLIND2_CFG_STMT <> []
         then failwith "S2N_L972SH_BLIND2_STMT: free variables";;

let S2N_L972SH_BLIND2 = assume_spec S2N_L972SH_BLIND2_STMT;;
let S2N_L972SH_BLIND2_CFG = assume_spec S2N_L972SH_BLIND2_CFG_STMT;;
