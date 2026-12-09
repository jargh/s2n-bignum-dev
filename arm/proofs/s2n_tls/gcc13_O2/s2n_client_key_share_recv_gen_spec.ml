(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv(conn, extension) (s2n_client_key_share_recv_    *)
(* spec.ml) meets the generalized contract of the recv callbacks of          *)
(* s2n_extension_recv_gen_spec.ml: it allocates (the KEM public key of a     *)
(* hybrid group), calls AWS-LC, and uses 304 + 3296 bytes of stack, which    *)
(* the contract of s2n_extension_recv_spec.ml (512 bytes, one region, no     *)
(* heap) did not allow.                                                      *)
(*                                                                           *)
(* The statement is for a connection whose client key share is empty, as it  *)
(* is when a ClientHello is processed: the pointers to the client's keys     *)
(* (those of its ECC parameters and of its KEM group parameters) are NULL    *)
(* and its three KEM blobs are zero (which s2n_kem_group_free frees without  *)
(* failing, whatever the allocator holds). The bytes cc of the connection    *)
(* give its fields (the configuration, the policy override, the versions,    *)
(* the mode, the handshake type, the state machine, the early data state,    *)
(* the curve and KEM group kept so far, and the slots of the mutually        *)
(* supported curves and hybrid groups); the structures reached through the   *)
(* configuration (its security policy, the ECC and KEM preferences with the  *)
(* curves and the groups) lie in the image, in the library's data or in the  *)
(* second region (xa,xl) of the contract and have the contents that the      *)
(* environment hypothesis gives in every state in which the image, the       *)
(* library's data, (xa,xl) and the region (ea,el) have their contents, as    *)
(* for the send callback of key_share                                        *)
(* (s2n_server_key_share_send_gen_spec.ml). The contracts of AWS-LC, malloc  *)
(* and free are those of the theorem of the function, with 3072 bytes of     *)
(* stack of the library.                                                     *)
(*                                                                           *)
(* The outcomes the contract allows are those of the theorem of the          *)
(* function, with the library's verdict on each share left free:             *)
(*  - the error that the data and the configuration determine, if there is   *)
(*    one (s2n_cksg_det_gcc13_O2: S2N_ERR_STUFFER_OUT_OF_DATA or             *)
(*    S2N_ERR_BAD_MESSAGE for a malformed vector of shares, S2N_ERR_NULL or  *)
(*    S2N_ERR_INVALID_ECC_PREFERENCES for a missing configuration or         *)
(*    policy): the call fails with that error;                               *)
(*  - otherwise the call succeeds, and the connection afterwards has the     *)
(*    bytes of cc outside the regions that the function writes (the client's *)
(*    curve and keys, its KEM group parameters, the handshake type, the      *)
(*    state machine and the early data state: s2n_cksg_kept_gcc13_O2 lists   *)
(*    the six pieces around them), the curve and the KEM group kept as the   *)
(*    functions of the shares and of the library's verdicts that the         *)
(*    theorem of the function gives (s2n_cksg_fields_gcc13_O2), the          *)
(*    HelloRetryRequest fields when no share was kept (s2n_cksg_hrr_         *)
(*    gcc13_O2), and the keys of the client NULL or distinct keys of         *)
(*    AWS-LC's region, with the new ones not objects before and all the      *)
(*    other objects as they were (s2n_cksg_keys_gcc13_O2, the relation       *)
(*    s2n_ks_recv_kex_gcc13_O2 of the theorem of the function, which says    *)
(*    of a key only that it is a key: the theorem of the function does not   *)
(*    say that it is the public key of the share kept);                      *)
(*    or the call fails with S2N_ERR_BAD_MESSAGE (a HelloRetryRequest and    *)
(*    not exactly one share), S2N_ERR_INVALID_HELLO_RETRY (no share kept, a  *)
(*    TLS 1.2 or lower version) or S2N_ERR_SAFETY, with the same relation    *)
(*    of AWS-LC's objects.                                                   *)
(* The allocator keeps the blocks of the caller (with their contents) and    *)
(* AWS-LC's region keeps the value of the decoder ko.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_key_share_recv"; "s2n_ks_client_curve"; "s2n_ks_client_key";
   "s2n_ks_client_kem_group"; "s2n_ks_client_kem"; "s2n_ks_client_kem_pub";
   "s2n_ks_client_kem_priv"; "s2n_ks_client_kem_ss";
   "s2n_ks_client_kem_curve"; "s2n_ks_client_kem_key"; "s2n_ks_curves";
   "s2n_ks_kem_groups"; "s2n_connection__config";
   "s2n_connection__security_policy_override"; "s2n_connection__mode";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__early_data_state"; "S2N_ERR_INVALID_HELLO_RETRY";
   "S2N_ERR_SAFETY"; "S2N_ERR_INVALID_ECC_PREFERENCES"];;

(* The regions that the function writes in the connection and the pieces     *)
(* around them                                                               *)

let () = assert (layout "s2n_ks_client_curve" = 648 &&
                 layout "s2n_ks_client_key" = 656 &&
                 layout "s2n_ks_client_kem_group" = 768 &&
                 layout "s2n_connection__handshake__handshake_type" = 2028 &&
                 layout "s2n_connection__handshake__state_machine" = 2060 &&
                 layout "s2n_connection__early_data_state" = 4120 &&
                 layout "s2n_connection_size" = 4280);;

let s2n_cksg_kept_gcc13_O2 = new_definition
 `s2n_cksg_kept_gcc13_O2 =
    [(0,648); (664,104); (872,1156); (2032,28); (2064,2056); (4124,156)]`;;

(* The error that the data l and the configuration (config, the override and *)
(* the policy cpolicy, the ECC preferences ep) determine                     *)

let s2n_cksg_det_gcc13_O2 = new_definition
 `s2n_cksg_det_gcc13_O2 (l:byte list) (config:int64) (override:int64)
    (cpolicy:int64) (ep:int64) =
    if LENGTH l < 2 then SOME S2N_ERR_STUFFER_OUT_OF_DATA
    else if ~(tls_num(SUB_LIST(0,2) l) = LENGTH l - 2)
    then SOME S2N_ERR_BAD_MESSAGE
    else if s2n_key_shares_first_gcc13_O2 l /\
            (config = word 0 \/
             ~(override = word 0 /\ cpolicy = word 0) /\ ep = word 0)
    then SOME S2N_ERR_NULL
    else if s2n_key_shares_first_gcc13_O2 l /\
            override = word 0 /\ cpolicy = word 0
    then SOME S2N_ERR_INVALID_ECC_PREFERENCES
    else if s2n_get_key_shares_gcc13_O2 l = NONE
    then SOME(if s2n_key_shares_out_of_data_gcc13_O2 l
              then S2N_ERR_STUFFER_OUT_OF_DATA else S2N_ERR_BAD_MESSAGE)
    else NONE`;;

(* A structure lies in the image (the static objects of the library in its   *)
(* read-only data, such as the null KEM and ECC preferences), in the         *)
(* library's data or in the second region                                    *)

let s2n_cksg_env_gcc13_O2 = new_definition
 `s2n_cksg_env_gcc13_O2 (pc:num) (xa:int64) (xl:num) (r:int64#num) <=>
    contained r (word pc,libs2n_size) \/
    contained r (word(pc + libs2n_data),libs2n_data_size) \/
    contained r (xa,xl)`;;

(* ------------------------------------------------------------------------- *)
(* What the function leaves, in the form of the relations R and E of the     *)
(* contract. The fields of the connection that it writes: the curve kept     *)
(* for the client and the KEM group parameters kept (the group, the KEM and  *)
(* the curve); when no share was kept (the server asks for a                 *)
(* HelloRetryRequest), the handshake type with the HelloRetryRequest bit     *)
(* (16) set, the state machine 2 and the early data state that follows from  *)
(* the one before. The keys of the client (those of its ECC parameters and   *)
(* of its KEM group parameters, at s2n_ks_client_key and s2n_ks_client_kem_  *)
(* key) are NULL or distinct keys of AWS-LC, the new ones were no object of  *)
(* AWS-LC, and all the other objects have their values (s2n_ks_recv_kex of   *)
(* s2n_client_key_share_recv_spec.ml: for the client's keys NULL before).    *)
(* ------------------------------------------------------------------------- *)

let s2n_cksg_fields_gcc13_O2 = new_definition
 `s2n_cksg_fields_gcc13_O2 (c':num) (cur:int64) (kst:int64#int64#int64) <=>
    s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_curve 8 = val cur /\
    s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_kem_group 8 = val(FST kst) /\
    s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_kem 8 = val(FST(SND kst)) /\
    s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_kem_curve 8 = val(SND(SND kst))`;;

let s2n_cksg_hrr_gcc13_O2 = new_definition
 `s2n_cksg_hrr_gcc13_O2 (c':num) (htype:int32) (eds:int32) <=>
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__handshake__handshake_type 4 =
    val(word_or htype (word 16):int32) /\
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__handshake__state_machine 4 =
    2 /\
    s2n_elp_bytes_gcc13_O2 c' s2n_connection__early_data_state 4 =
    val(if eds = word 1 then word 4 else eds:int32)`;;

let s2n_cksg_keys_gcc13_O2 = new_definition
 `s2n_cksg_keys_gcc13_O2 (kv:num->int64->kex_obj option) (ko:num->K)
    (m:num) (c':num) (m':num) <=>
    ?ce kce. s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_key 8 = val(ce:int64) /\
             s2n_elp_bytes_gcc13_O2 c' s2n_ks_client_kem_key 8 =
             val(kce:int64) /\
             s2n_ks_recv_kex_gcc13_O2 kv ko m (word 0) (word 0) m' ce kce`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_GEN_GCC13_O2_STMT =
 `!pc (tga:int64) (mmf:int64) (msf:int64) (tlsb:int64) (ea:int64) el ev
   (xa:int64) xl xv dv (ka:int64) kl (regions:(int64#num)list) align
   (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
   (alloc:H->num->int64#H) (free:H->int64->H) (conn:int64) cc (l:byte list)
   (ko:num->K) (config:int64) (override:int64) (cpolicy:int64) (ep:int64)
   (kp:int64) (nc:num) (carr:int64)
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (cslot:num->int64) (nk:num) (garr:int64) (kg:num->int64) (kid:num->int16)
   (kcv:num->int64) (kkm:num->int64) (knid:num->int32) (kfirst:num->byte)
   (kcs:num->byte) (kcnid:num->int32) (kpk:num->int16) (kslot:num->int64)
   (cc0:int64) (ck0:int64) (ckm0:int64) (ckc0:int64) (actual:byte)
   (mode:int32) (cv:byte) (sv:byte) (htype:int32) (sm:int32) (eds:int32)
   (fm:int64) (ff:int64) (pnf:int64) (stf:int64) (s1f:int64) (cnf:int64)
   (pif:int64) (scf:int64) (pgf:int64) (cff:int64) (pff:int64)
   (kv:num->int64->kex_obj option)
   (pt:num->byte list->byte list).
     allocator_model regions align heap_repr live alloc free /\
     evp_pkey_new_contract pnf ea el ev 3072 ka kl kv ko /\
     evp_pkey_set_type_contract stf ea el ev 3072 ka kl kv ko /\
     evp_pkey_set1_tls_encodedpoint_contract s1f ea el ev 3072 ka kl kv ko
      pt /\
     evp_pkey_ctx_new_id_contract cnf ea el ev 3072 ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev 3072 ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev 3072 ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev 3072 ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev 3072 ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev 3072 ka kl kv ko /\
     malloc_contract fm ea el ev 3072 regions heap_repr live alloc /\
     free_contract ff ea el ev 3072 regions heap_repr live free /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__config 8 = val config /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__security_policy_override 8 =
     val override /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__actual_protocol_version 1 =
     val actual /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__mode 4 = val mode /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__client_protocol_version 1 =
     val cv /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__server_protocol_version 1 =
     val sv /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__handshake__handshake_type 4 =
     val htype /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__handshake__state_machine 4 =
     val sm /\
     s2n_elp_bytes_gcc13_O2 cc s2n_connection__early_data_state 4 = val eds /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_curve 8 = val cc0 /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_key 8 = 0 /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_kem_group 8 = val ck0 /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_kem 8 = val ckm0 /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_kem_pub 24 = 0 /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_kem_priv 24 = 0 /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_kem_ss 24 = 0 /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_kem_curve 8 = val ckc0 /\
     s2n_elp_bytes_gcc13_O2 cc s2n_ks_client_kem_key 8 = 0 /\
     (!j. j < 4
          ==> s2n_elp_bytes_gcc13_O2 cc (s2n_ks_curves + 8 * j) 8 =
              val(cslot j)) /\
     (!j. j < 4
          ==> s2n_elp_bytes_gcc13_O2 cc (s2n_ks_kem_groups + 8 * j) 8 =
              val(kslot j)) /\
     (~(config = word 0)
      ==> s2n_cksg_env_gcc13_O2 pc xa xl (config,s2n_config_size) /\
          (~(override = word 0 /\ cpolicy = word 0)
           ==> ~(kp = word 0) /\
               s2n_cksg_env_gcc13_O2 pc xa xl
                ((if override = word 0 then cpolicy else override),
                 s2n_security_policy_size) /\
               s2n_cksg_env_gcc13_O2 pc xa xl (kp,s2n_kem_preferences_size) /\
               nk <= 4 /\
               (!j. j < nk
                    ==> ~(kg j = word 0) /\
                        s2n_cksg_env_gcc13_O2 pc xa xl
                         (word_add garr (word(8 * j)),8) /\
                        s2n_cksg_env_gcc13_O2 pc xa xl
                         (kg j,s2n_kem_group_size) /\
                        (~(kcv j = word 0) /\ ~(kkm j = word 0)
                         ==> val(kcs j) + val(kpk j) < 2 EXP 16 /\
                             s2n_cksg_env_gcc13_O2 pc xa xl
                              (word_add (kkm j) (word s2n_kem__kem_nid),8) /\
                             s2n_cksg_env_gcc13_O2 pc xa xl (kcv j,32))) /\
               (~(ep = word 0)
                ==> s2n_cksg_env_gcc13_O2 pc xa xl
                     (ep,s2n_ecc_preferences_size) /\
                    nc <= 4 /\
                    (!j. j < nc
                         ==> ~(cp j = word 0) /\
                             s2n_cksg_env_gcc13_O2 pc xa xl
                              (word_add carr (word(8 * j)),8) /\
                             s2n_cksg_env_gcc13_O2 pc xa xl (cp j,32)) /\
                    (!j j'. j < nc /\ j' < nk ==> ~(cid j = kid j'))))) /\
     (!s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
          read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
          dv /\
          read (memory :> bytes(xa,xl)) s = xv /\
          read (memory :> bytes(ea,el)) s = ev
          ==> s2n_ks_recv_gots_gcc13_O2 pc tga mmf msf fm ff pnf stf s1f cnf
               pif scf pgf cff pff s /\
              (~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__security_policy))) s = cpolicy /\
                   (~(override = word 0 /\ cpolicy = word 0)
                    ==> read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__ecc_preferences)))
                              s = ep /\
                        read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__kem_preferences)))
                              s = kp)) /\
              (~(ep = word 0)
               ==> read (memory :> bytes8
                          (word_add ep (word s2n_ecc_preferences__count))) s =
                   word nc /\
                   read (memory :> bytes64(word_add ep
                          (word s2n_ecc_preferences__ecc_curves))) s =
                   carr /\
                   (!j. j < nc
                        ==> read (memory :> bytes64
                                   (word_add carr (word(8 * j)))) s = cp j /\
                            read (memory :> bytes16(cp j)) s = cid j /\
                            read (memory :> bytes32(word_add (cp j) (word 4)))
                                 s = cnid j /\
                            read (memory :> bytes8(word_add (cp j) (word 16)))
                                 s = csz j)) /\
              (~(kp = word 0)
               ==> read (memory :> bytes8(word_add kp
                          (word s2n_kem_preferences__tls13_kem_group_count)))
                        s = word nk /\
                   read (memory :> bytes64(word_add kp
                          (word s2n_kem_preferences__tls13_kem_groups))) s =
                   garr /\
                   (!j. j < nk
                        ==> read (memory :> bytes64
                                   (word_add garr (word(8 * j)))) s = kg j /\
                            read (memory :> bytes16(word_add (kg j)
                                   (word s2n_kem_group__iana_id))) s =
                            kid j /\
                            read (memory :> bytes64(word_add (kg j)
                                   (word s2n_kem_group__curve))) s = kcv j /\
                            read (memory :> bytes64(word_add (kg j)
                                   (word s2n_kem_group__kem))) s = kkm j /\
                            read (memory :> bytes8(word_add (kg j)
                                   (word s2n_kem_group__send_kem_first))) s =
                            kfirst j /\
                            (~(kcv j = word 0) /\ ~(kkm j = word 0)
                             ==> read (memory :> bytes32(word_add (kkm j)
                                        (word s2n_kem__kem_nid))) s =
                                 knid j /\
                                 read (memory :> bytes16(word_add (kkm j)
                                        (word s2n_kem__public_key_length)))
                                      s = kpk j /\
                                 read (memory :> bytes32(word_add (kcv j)
                                        (word 4))) s = kcnid j /\
                                 read (memory :> bytes8(word_add (kcv j)
                                        (word 16))) s = kcs j))))
     ==> s2n_extension_recv_recv_gcontract_gcc13_O2
          (word(pc + s2n_client_key_share_recv)) 65536 pc tga mmf msf tlsb
          ea el ev xa xl xv dv ka kl ko regions heap_repr live conn cc l
          (\m c' m'.
             s2n_cksg_det_gcc13_O2 l config override cpolicy ep = NONE /\
             s2n_erg_keeps_gcc13_O2 s2n_cksg_kept_gcc13_O2 cc c' /\
             s2n_cksg_keys_gcc13_O2 kv ko m c' m' /\
             (?ks vc vk.
                s2n_get_key_shares_gcc13_O2 l = SOME(ks,[]) /\
                LENGTH vc = LENGTH ks /\ LENGTH vk = LENGTH ks /\
                (let kav = \j. ~(kg j = word 0) /\ ~(kcv j = word 0) /\
                              ~(kkm j = word 0) /\ ~(knid j = word 0) in
                 let cur = s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot
                            cc0 (s2n_key_share_zip_gcc13_O2 ks vc)
                 and kst = s2n_key_share_kem_gcc13_O2
                            (word(pc + data_s2n_ecc_curve_none)) nk kg kav
                            kid kcv kkm kcs kpk kslot (ck0,ckm0,ckc0)
                            (s2n_key_share_zip_gcc13_O2 ks vk) in
                 s2n_cksg_fields_gcc13_O2 c' cur kst /\
                 (FST kst = word 0 /\ cur = word 0
                  ==> s2n_cksg_hrr_gcc13_O2 c' htype eds))))
          (\m e m'.
             (s2n_cksg_det_gcc13_O2 l config override cpolicy ep = SOME e \/
              s2n_cksg_det_gcc13_O2 l config override cpolicy ep = NONE /\
              (e = S2N_ERR_BAD_MESSAGE \/ e = S2N_ERR_INVALID_HELLO_RETRY \/
               e = S2N_ERR_SAFETY)) /\
             (?ce kce. s2n_ks_recv_kex_gcc13_O2 kv ko m (word 0) (word 0) m'
                        ce kce))`;;

let S2N_CLIENT_KEY_SHARE_RECV_GEN_GCC13_O2 =
  assume_spec S2N_CLIENT_KEY_SHARE_RECV_GEN_GCC13_O2_STMT;;
