(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The key exchange of the ClientHello (P-23 of the lift of                  *)
(* s2n_establish_session, package D3b): the client key stored and the group  *)
(* chosen are those that the abstract machine can choose, as the part        *)
(* s2n_int_kex of the invariant says (peer = 0 exactly when the hello has no *)
(* share for the group chosen, and a peer that is not NULL is the public key *)
(* of that share).                                                           *)
(*                                                                           *)
(* The lemma is the conjunction of the three conjuncts of the block of       *)
(* S2N_HCP_INT_KEX of s2n_hsl_ch_parts_spec.ml about the client key (the     *)
(* fourth, the hybrid slot, is the entry fact that S2N_HCP_INT_KEX takes as  *)
(* its own hypothesis), or the exit class of the machine (tls_exit_ch).      *)
(*                                                                           *)
(* The hypotheses are, in this order: (1) the shares of the hello are ks;    *)
(* (2) the keys of the callbacks (S2N_KT_KEYS of s2n_chv2_kt_spec.ml at the  *)
(* end of the chain, for the final contents of AWS-LC): the key of the       *)
(* client is NULL if its curve is, and otherwise it is not NULL, the curve   *)
(* is the curve j of the policy and the key is the public key of a share of  *)
(* the hello for its group (with the points that tls_p_pt gives); (3) the    *)
(* curves of the policy have their codes and NIDs; (4) the curve chosen is   *)
(* the client curve when that is not NULL (the key share kind 3 of the post  *)
(* of s2n_process_client_hello; with no strongly preferred groups the other  *)
(* kind is 5, the curve of the server); (5) the curve chosen is legal for    *)
(* the hello (S2N_HCC_GROUP); (6) H_ACC, an environment hypothesis on the    *)
(* library: if the client curve is NULL then the hello has no share that is  *)
(* legal and valid (tls_p_ptv: the point is valid and of the size of the     *)
(* group). It follows from the fold of s2n_client_key_share_recv             *)
(* (s2n_key_share_curve_gcc13_O2, with the recorded curves distinct and at   *)
(* most four), when AWS-LC accepts exactly the valid points                  *)
(* (s2n_ptv_contract, H-NOFAIL), and is false if the library rejects a valid *)
(* point; (7) H_RETRY: after a HelloRetryRequest the client curve is not     *)
(* NULL (a second hello without a usable share would make the image send a   *)
(* second HelloRetryRequest; the exit class X4 is for the first hello only,  *)
(* and X5 is for no share or a share of another group: a second hello with a *)
(* share of the right group whose point is not valid has no exit class, so   *)
(* that H_RETRY is a hypothesis that the statement of the contract may have  *)
(* to change for; reported to the main session).                             *)
(*                                                                           *)
(* The two named hypotheses H_ACC and H_RETRY go to the list of the          *)
(* environment hypotheses.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__kex_params__client_ecc_evp_params";
   "s2n_connection__kex_params__server_ecc_evp_params";
   "s2n_ecc_evp_params__negotiated_curve"; "s2n_ecc_evp_params__evp_pkey"];;

(* ------------------------------------------------------------------------- *)
(* The client key and the group chosen.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_KEX_STMT =
 `!(P:tls_prims) cfg (ms:(byte list)list) (ch:tls_client_hello)
   (ks:(int16#byte list)list) (ka:int64) (kl:num)
   (kv:num->int64->kex_obj option) (conn:int64) (s:armstate) (nc:num)
   (ecv:num->int64) (eids:num->int16) (cnid:num->int32).
    tls_ch_shares ch = SOME ks /\
    (read (memory :> bytes64
       (word_add conn (word (s2n_connection__kex_params__client_ecc_evp_params
         +
                             s2n_ecc_evp_params__negotiated_curve)))) s =
     word 0
     ==> read (memory :> bytes64
           (word_add conn
             (word (s2n_connection__kex_params__client_ecc_evp_params +
                    s2n_ecc_evp_params__evp_pkey)))) s = word 0) /\
    (~(read (memory :> bytes64
         (word_add conn (word
           (s2n_connection__kex_params__client_ecc_evp_params +
                               s2n_ecc_evp_params__negotiated_curve)))) s =
       word 0)
     ==> ~(read (memory :> bytes64
             (word_add conn
               (word (s2n_connection__kex_params__client_ecc_evp_params +
                      s2n_ecc_evp_params__evp_pkey)))) s = word 0) /\
         ?j k. j < nc /\
               read (memory :> bytes64
                 (word_add conn
                   (word (s2n_connection__kex_params__client_ecc_evp_params +
                          s2n_ecc_evp_params__negotiated_curve)))) s =
               ecv j /\
               MEM (eids j,k) ks /\
               kv (read (memory :> bytes(ka,kl)) s)
                  (read (memory :> bytes64
                    (word_add conn
                      (word (s2n_connection__kex_params__client_ecc_evp_params
                        +
                             s2n_ecc_evp_params__evp_pkey)))) s) =
               SOME(Kex_pkey(Evp_pkey_public (val(cnid j))
                              (tls_p_pt P (val(cnid j)) k)))) /\
    (!j. j < nc
         ==> read (memory :> bytes16 (ecv j)) s = eids j /\
             val(cnid j) = tls_group_nid (eids j)) /\
    (~(read (memory :> bytes64
         (word_add conn (word
           (s2n_connection__kex_params__client_ecc_evp_params +
                               s2n_ecc_evp_params__negotiated_curve)))) s =
       word 0)
     ==> read (memory :> bytes64
           (word_add conn
             (word (s2n_connection__kex_params__server_ecc_evp_params +
                    s2n_ecc_evp_params__negotiated_curve)))) s =
         read (memory :> bytes64
           (word_add conn (word
             (s2n_connection__kex_params__client_ecc_evp_params +
                                 s2n_ecc_evp_params__negotiated_curve)))) s) /\
    tls_group_legal cfg ch
      (read (memory :> bytes16
        (read (memory :> bytes64
          (word_add conn
            (word (s2n_connection__kex_params__server_ecc_evp_params +
                   s2n_ecc_evp_params__negotiated_curve)))) s)) s) /\
    (read (memory :> bytes64
       (word_add conn (word (s2n_connection__kex_params__client_ecc_evp_params
         +
                             s2n_ecc_evp_params__negotiated_curve)))) s =
     word 0
     ==> ~tls_opt_ex
            (\g k. tls_group_legal cfg ch g /\
                   tls_p_ptv P (tls_group_nid g) k)
            (tls_ch_shares ch)) /\
    (~(ms = [])
     ==> ~(read (memory :> bytes64
             (word_add conn
               (word (s2n_connection__kex_params__client_ecc_evp_params +
                      s2n_ecc_evp_params__negotiated_curve)))) s =
           word 0))
    ==> tls_exit_ch P cfg ms ch \/
        (let peer = read (memory :> bytes64
                      (word_add conn
                        (word
                          (s2n_connection__kex_params__client_ecc_evp_params +
                               s2n_ecc_evp_params__evp_pkey)))) s
         and grp = read (memory :> bytes16
                     (read (memory :> bytes64
                       (word_add conn
                         (word
                           (s2n_connection__kex_params__server_ecc_evp_params +
                                s2n_ecc_evp_params__negotiated_curve)))) s)) s
                                  in
         let kp = kv (read (memory :> bytes(ka,kl)) s) peer in
         let pp = s2n_kex_pub kp in
         (peer = word 0
          ==> read (memory :> bytes64
                (word_add conn
                  (word (s2n_connection__kex_params__client_ecc_evp_params +
                         s2n_ecc_evp_params__negotiated_curve)))) s =
              word 0) /\
         (peer = word 0 <=> ~tls_has_share ch grp) /\
         (~(peer = word 0)
          ==> tls_opt_all
               (\ks. EX (\(h,cx).
                           h = grp /\
                           kp = SOME(Kex_pkey(Evp_pkey_public (tls_group_nid h)
                                                              pp)) /\
                           pp = tls_p_pt P (tls_group_nid h) cx) ks)
               (tls_ch_shares ch)))`;;

let S2N_HCC_KEX = assume_spec S2N_HCC_KEX_STMT;;
