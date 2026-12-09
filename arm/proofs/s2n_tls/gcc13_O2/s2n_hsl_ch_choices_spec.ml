(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The choices that s2n_establish_session leaves in the connection for a     *)
(* ClientHello (the handler of the message type 1) are choices that the      *)
(* abstract machine can make, and the facts of the post of the chain that    *)
(* the rest of the lift needs about them (package D3b of the lift of the     *)
(* handler to the contract S2N_HSL_CH_RECV_CONTRACT).                        *)
(*                                                                           *)
(* The suite, the group, the signature scheme and the certificate are the    *)
(* values that the post of s2n_process_client_hello                          *)
(* (s2n_process_client_hello_gen_spec.ml) gives through its ghosts: the      *)
(* selection of the suite (s2n_prch_res), the key share selection (kd), the  *)
(* schemes (sa_err, sa_stored, sc_post) and the bytes of the connection      *)
(* (S2N_CHV2_PIECES). The lemmas state the legality that the machine needs   *)
(* (tls_suite_legal, tls_group_legal, tls_cert_legal of                      *)
(* common/tls13_server_policy.ml) with the bridge lemmas of                  *)
(* s2n_ch_bridge_*.ml; the statements have the facts of the post as          *)
(* hypotheses, all the memory facts about the connection, the configuration, *)
(* the policy and the tables at the same state s, which is the state after   *)
(* the chain (the invariant at that state has the configuration and the      *)
(* policy: the chain writes none of them).                                   *)
(*                                                                           *)
(* - S2N_HCC_SUITE: the suite p of the secure parameters is legal, is in     *)
(*   the list of the suites of the policy, has the PRF algorithm of its      *)
(*   code, and has a record algorithm that is not NULL.                      *)
(*                                                                           *)
(* - S2N_HCC_CHOSEN: for the actual version TLS 1.3 the suite j that the     *)
(*   loop chose (the j of the post) is a TLS 1.3 suite of the tables of      *)
(*   the image: its authentication method is the sentinel (2), its key       *)
(*   exchange is not NULL and its first byte has bit 0 (the ephemeral        *)
(*   flag): the facts that S2N_HCC_CERT has as hypotheses.                   *)
(*                                                                           *)
(* - S2N_HCC_GROUP: the group at the pointer of the server curve is legal    *)
(*   and the pointer is not NULL; the curves of the server and the client    *)
(*   are NULL or in the list of the curves of the policy; and the four       *)
(*   curve slots are NULL or curves of the policy whose code is among the    *)
(*   groups of the hello.                                                    *)
(*                                                                           *)
(* - S2N_HCC_CERT: the scheme stored is allowed in a CertificateVerify, a    *)
(*   certificate of the configuration at the pointer stored is legal for     *)
(*   it, and the scheme is a static scheme of the image with a hash and a    *)
(*   signature algorithm that are not 0 and not 226.                         *)
(*                                                                           *)
(* - S2N_HCC_STATIC: the regions of the suite, the key exchange and the      *)
(*   choice (s2n_fp_suite, s2n_fp_kex, s2n_fp_choice) lie in the data        *)
(*   segment of the image.                                                   *)
(*                                                                           *)
(* - S2N_HCC_SAME: after a HelloRetryRequest the suite of the new hello is   *)
(*   that of the HelloRetryRequest (the check of the image on the two        *)
(*   bytes of the suite, which the entry invariant ties to the               *)
(*   HelloRetryRequest).                                                     *)
(*                                                                           *)
(* - S2N_HCC_RETRY: from the fields of the entry of a trace with a           *)
(*   HelloRetryRequest: the handshake type has the HelloRetryRequest bit     *)
(*   and the message number is not 0 (the facts that the check of            *)
(*   S2N_HCC_SAME needs).                                                    *)
(*                                                                           *)
(* - S2N_HCC_RECV: the legality facts together: the hello is a hello that    *)
(*   the machine can receive (tls_srv_ch_ok) and the choices are legal for   *)
(*   it (s2n_int_choice), or it is in an exit class (tls_exit_ch).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_groups_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["libs2n_data"; "libs2n_data_size"; "libs2n_size";
   "data_s2n_null_sig_scheme"; "s2n_connection__secure";
   "s2n_connection__config"; "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake_params__server_cert_sig_scheme";
   "s2n_connection__kex_params__server_ecc_evp_params";
   "s2n_connection__kex_params__client_ecc_evp_params";
   "s2n_connection__kex_params__mutually_supported_curves";
   "s2n_ecc_evp_params__negotiated_curve"; "s2n_cipher_suite__prf_alg";
   "s2n_cipher_suite__record_alg"; "s2n_crypto_parameters__cipher_suite"];;

(* ------------------------------------------------------------------------- *)
(* The suite.                                                                *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The selection of the suite of the post of s2n_process_client_hello        *)
(* (s2n_prch_res of the ghosts of the post: the suites of the policy against *)
(* the list of the client, the preferences of the server and the key         *)
(* exchange callbacks) returns (0,p) with p the pointer that is stored in    *)
(* the secure parameters (the first word of the block at conn + 176). The    *)
(* suite p is in the table of the suites of the image (the policy is closed: *)
(* s2n_pol_closed), its code is in the list of the client (e i = the i-th    *)
(* suite of the hello) and in the list of the configuration, and the bytes   *)
(* of the suite read as the table of the image give the PRF algorithm of the *)
(* code and a record algorithm.                                              *)
(* ========================================================================= *)

let S2N_HCC_SUITE_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (pkv:num->int64->num option) (ka:int64) (kl:num)
   (wire:int64) (ccnt:int16) (ncs:int16) (av:byte) (psk:int64) (hm:int32)
   (ex:byte) (wcf:byte) (em:num->int64) (wm:num->int64) (dc:num->int64)
   (cs:num->int64) (csv:num->num) (svv:num->num) (r:num->int32)
   (b:num->byte) (cr:num->int32) (fs:num->int64) (fc:num->int64)
   (ciph:num->int64) (boost:byte) (v:int16) (rafn:num->int64)
   (cifn:num->int64) (e:num->int16) (cfg:tls_cfg) (ch:tls_client_hello)
   (suites:int64) (s:armstate) (conn:int64) (sec:int64) (p:int64)
   (config:int64) (override:int64) (cpolicy:int64) (pol:int64) (cp:int64).
    s2n_prch_res_gcc13_O2 pc wire ccnt ncs av psk hm ex wcf em wm dc cs csv
      svv r b cr fs fc ciph boost v rafn cifn e = (0,p) /\
    val av = 34 /\
    LENGTH (tls_ch_suites ch) = val ccnt /\
    (!i. i < val ccnt ==> e i = EL i (tls_ch_suites ch)) /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_pol_closed pc conn s /\
    s2n_srv_env pc imp hs12 sm12 s /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
    read (memory :> bytes16 cp) s = ncs /\
    read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
    (!i. i < val ncs
         ==> read (memory :> bytes64 (word_add suites (word (8 * i)))) s =
             cs i /\
             read (memory :> bytes (cs i,104)) s = csv i) /\
    read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
    read (memory :> bytes64 sec) s = p
    ==> tls_suite_legal cfg ch (s2n_conn_suite conn s) /\
        MEM p (s2n_pol_suite_list conn s) /\
        read (memory :> bytes32 (word_add p (word 96))) s =
        word(tls_suite_prf (s2n_conn_suite conn s)) /\
        ~(read (memory :> bytes64 (word_add p (word 48))) s = word 0)`;;

let S2N_HCC_SUITE = assume_spec S2N_HCC_SUITE_STMT;;

(* ========================================================================= *)
(* The suite j that the loop chose (the post of the call gives j < val ncs   *)
(* and SND res_a = s2n_sca_eff av cs csv j) when the actual version av is    *)
(* TLS 1.3 (34): the loop only chooses a suite whose minimum version is      *)
(* above 33 just if av is, so the suite is one of the three TLS 1.3 suites   *)
(* of the table of the image (the policy is closed), whose authentication    *)
(* method is the sentinel 2 and whose key exchange is s2n_tls13_kex (a       *)
(* relocated slot): not NULL, with the ephemeral flag (the first byte of     *)
(* the struct, the ghost eph j that the precondition of the call reads at    *)
(* the entry of the call: the policy and the tables are not written, so      *)
(* the facts are about the same state s). The bound pc + libs2n_data +       *)
(* libs2n_data_size <= 2 EXP 64 shows that the pointer is not NULL.          *)
(* ========================================================================= *)

let S2N_HCC_CHOSEN_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (wire:int64)
   (ccnt:int16) (ncs:int16) (av:byte) (psk:int64) (hm:int32) (ex:byte)
   (wcf:byte) (em:num->int64) (wm:num->int64) (dc:num->int64)
   (cs:num->int64) (csv:num->num) (svv:num->num) (r:num->int32)
   (b:num->byte) (cr:num->int32) (fs:num->int64) (fc:num->int64)
   (ciph:num->int64) (boost:byte) (v:int16) (rafn:num->int64)
   (cifn:num->int64) (e:num->int16) (eph:num->byte) (suites:int64)
   (s:armstate) (conn:int64) (p:int64) (config:int64) (override:int64)
   (cpolicy:int64) (pol:int64) (cp:int64) (j:num).
    s2n_prch_res_gcc13_O2 pc wire ccnt ncs av psk hm ex wcf em wm dc cs csv
      svv r b cr fs fc ciph boost v rafn cifn e = (0,p) /\
    val av = 34 /\
    j < val ncs /\ p = s2n_sca_eff_gcc13_O2 av cs csv j /\
    pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
    s2n_pol_closed pc conn s /\
    s2n_srv_env pc imp hs12 sm12 s /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
    read (memory :> bytes16 cp) s = ncs /\
    read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
    (!i. i < val ncs
         ==> read (memory :> bytes64 (word_add suites (word (8 * i)))) s =
             cs i /\
             read (memory :> bytes (cs i,104)) s = csv i) /\
    (!i. i < val ncs /\
         ~(s2n_sca_kex_gcc13_O2
             (s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv i) = word 0)
         ==> read (memory :> bytes8
               (s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv i))) s =
             eph i)
    ==> s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv j) 40 4 =
        2 /\
        ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av csv svv j) =
          word 0) /\
        bit 0 (eph j)`;;

let S2N_HCC_CHOSEN = assume_spec S2N_HCC_CHOSEN_STMT;;

(* ------------------------------------------------------------------------- *)
(* The group.                                                                *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The pointer that the post leaves for the server curve is the one of the   *)
(* key share selection (kd: the curve cc of the key share of the client for  *)
(* the kind 3, the preferred curve x2 for the kind 4 and the curve sc chosen *)
(* from the groups of the client otherwise), from the slots p0 to p3 that    *)
(* the supported_groups callback recorded (the bytes 4 to 903 of the         *)
(* connection, the first piece of S2N_CHV2_PIECES, with the splices of the   *)
(* post: only that piece, as the exit state of the handler writes inside the *)
(* other pieces) and the closure facts of the callbacks as hypotheses:       *)
(* slots, sc, cc as functions of the groups gs and shares zs of the hello.   *)
(* The slots of the entry, oldc j for j < 4, are NULL for a first hello,     *)
(* and the curves of the first hello after a HelloRetryRequest; oldc is not  *)
(* given above 4 (the positions after the slots are other fields of the      *)
(* connection), and the list of the curves of the policy has at most four    *)
(* entries (the last hypothesis, val ecnt <= 4, of s2n_pol_ecc_le4).         *)
(* ========================================================================= *)

let S2N_HCC_GROUP_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (pkv:num->int64->num option) (ka:int64) (kl:num)
   (cfg:tls_cfg) (ch:tls_client_hello) (body:byte list) (gs:int16 list)
   (ecnt:byte) (ecv:num->int64) (eids:num->int16) (oldc:num->int64)
   (csz:num->byte) (zs:(int16#byte list#bool)list)
   (sc:int64) (skg:int64) (cc:int64) (ckg:int64) (ckm:int64) (x2:int64)
   (kd:num) (p0:int64) (p1:int64) (p2:int64) (p3:int64)
   (d0:int16) (d1:int16) (d2:int16) (d3:int16) (idv:num) (cnt:byte)
   (gp:int64) (cid:int16) (config:int64) (override:int64) (cpolicy:int64)
   (pol:int64) (eccp:int64) (ecurves:int64) (sm:int32) (conn:int64)
   (c1:num) (v2:num) (v3:num) (ccp:num) (s:armstate).
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    tls_ch_groups ch = SOME gs /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_pol_closed pc conn s /\
    s2n_srv_env pc imp hs12 sm12 s /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
    read (memory :> bytes8 eccp) s = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves /\
    (!i. i < val ecnt
         ==> read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s =
             ecv i /\
             read (memory :> bytes16 (ecv i)) s = eids i) /\
    (!j. j < 4
         ==> oldc j = word 0 \/
             (j < val ecnt /\ oldc j = ecv j /\ MEM (eids j) gs)) /\
    word (s2n_elp_bytes_gcc13_O2 ccp 616 8) = p0 /\
    word (s2n_elp_bytes_gcc13_O2 ccp (616 + 8) 8) = p1 /\
    word (s2n_elp_bytes_gcc13_O2 ccp (616 + 16) 8) = p2 /\
    word (s2n_elp_bytes_gcc13_O2 ccp (616 + 24) 8) = p3 /\
    word (s2n_elp_bytes_gcc13_O2 ccp 600 8) = sc /\
    word (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\
    s2n_elp_bytes_gcc13_O2 ccp 4 900 = c1 /\
    (!j. j < 4
         ==> word (s2n_elp_bytes_gcc13_O2 ccp (616 + 8 * j) 8) =
             s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc j) /\
    (sc = word 0 \/
     sc = s2n_sg_curve_choice_gcc13_O2 (val ecnt)
            (s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc)) /\
    skg = word 0 /\ ckg = word 0 /\
    cc = s2n_key_share_curve_gcc13_O2 (val ecnt) ecv eids csz
          (s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc)
          (word 0) zs /\
    x2 = s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
          (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) /\
    kd = s2n_sks_kind_gcc13_O2
          ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/
           override = word 0 /\ cpolicy = word 0)
          ckg ckm skg
          (~(gp = word 0) /\
           s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) <
           val cnt)
          cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv
                     (val cnt)) /\
    s2n_prch_sel_ok_gcc13_O2 sc skg kd sm /\
    ~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0) /\
    read (memory :> bytes(word_add conn (word 4),900)) s =
    s2n_prch_splice_gcc13_O2 c1 0 900
      [596,8,val(if kd = 1 \/ kd = 2 then word 0
                 else if kd = 3 then cc else if kd = 4 then x2 else sc);
       660,16,v2; 748,8,v3] /\
    val ecnt <= 4
    ==> tls_group_legal cfg ch
          (read (memory :> bytes16
            (read (memory :> bytes64 (word_add conn (word 600))) s)) s) /\
        ~(read (memory :> bytes64 (word_add conn (word 600))) s = word 0) /\
        ALL (\off. let p = read (memory :> bytes64
                             (word_add conn (word off))) s in
                   p = word 0 \/ MEM p (s2n_pol_curve_list conn s))
            [s2n_connection__kex_params__server_ecc_evp_params;
             s2n_connection__kex_params__client_ecc_evp_params] /\
        (let msc = s2n_connection__kex_params__mutually_supported_curves in
         ALL (\j. let p = read (memory :> bytes64
                            (word_add conn (word(msc + 8 * j)))) s in
                  p = word 0 \/
                  (j < LENGTH (s2n_pol_curve_list conn s) /\
                   p = EL j (s2n_pol_curve_list conn s) /\
                   tls_opt_all
                    (\ch. tls_opt_all
                          (\gs. MEM (read (memory :> bytes16 p) s) gs)
                          (tls_ch_groups ch))
                    (tls_msg_ch (tls_handshake (word 1:byte,body)))))
             [0;1;2;3])`;;

let S2N_HCC_GROUP = assume_spec S2N_HCC_GROUP_STMT;;

(* ------------------------------------------------------------------------- *)
(* The signature scheme and the certificate.                                 *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The scheme x stored at conn + 1416 is the one of the post of              *)
(* s2n_signature_algorithm_select (the facts sa_err = NONE and sa_stored     *)
(* with the validity ok of each scheme of the preferences of the policy, and *)
(* the selection of the certificate sc_post: its parts x <> NULL, the type   *)
(* of key of the scheme below 4, the pointer stored at conn + 1432 is the    *)
(* compatible certificate of that type and not NULL, X0 = 0). The            *)
(* preferences are policy objects of the image; the certificates are the     *)
(* default certificates of the configuration (the SNI matches are NULL or    *)
(* default certificates).                                                    *)
(* ========================================================================= *)

let S2N_HCC_CERT_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (pkv:num->int64->num option) (ka:int64) (kl:num)
   (cfg:tls_cfg) (ch:tls_client_hello) (body:byte list) (ss:int16 list)
   (conn:int64) (config:int64) (override:int64) (cpolicy:int64) (pol:int64)
   (mode:int32) (a_ptype:int32) (a_prefs:int64) (a_count:num)
   (a_sarr:int64) (a_sch:num->int64) (a_iana:num->int16)
   (a_hash:num->int32) (a_alg:num->int32) (a_minv:num->byte)
   (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
   (a_cnid:num->int32) (a_pk:num->int64) (a_ch:num->int64)
   (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32)
   (dc:num->int64) (fex6:byte) (fwc6:byte) (fem6:num->int64)
   (fwm6:num->int64) (flg1:int32) (fflags:byte) (a_ss:int16 list)
   (csv:num->num) (svv:num->num) (av0:byte) (j:num) (eph:num->byte)
   (x:int64) (s:armstate).
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    tls_ch_sigalgs ch = SOME ss /\
    a_ss = ss /\
    val av0 = 34 /\
    mode = word 0 /\
    s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j) 40 4 = 2 /\
    ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j) = word 0) /\
    bit 0 (eph j) /\
    pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_cfg_ok pc conn s /\
    s2n_pol_closed pc conn s /\
    s2n_srv_env pc imp hs12 sm12 s /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 24))) s = a_prefs /\
    read (memory :> bytes8 a_prefs) s = word a_count /\
    a_count < 256 /\
    read (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
    (!i. i < a_count
         ==> read (memory :> bytes64 (word_add a_sarr (word (8 * i)))) s =
             a_sch i) /\
    (!i. i < a_count
         ==> read (memory :> bytes16 (a_sch i)) s = a_iana i /\
             read (memory :> bytes32 (word_add (a_sch i) (word 16))) s =
             a_hash i /\
             read (memory :> bytes32 (word_add (a_sch i) (word 20))) s =
             a_alg i /\
             read (memory :> bytes8 (word_add (a_sch i) (word 24))) s =
             a_minv i /\
             read (memory :> bytes8 (word_add (a_sch i) (word 25))) s =
             a_maxv i /\
             read (memory :> bytes16 (word_add (a_sch i) (word 26))) s =
             a_lnid i /\
             read (memory :> bytes64 (word_add (a_sch i) (word 32))) s =
             a_curve i /\
             read (memory :> bytes32 (word_add (a_curve i) (word 4))) s =
             a_cnid i) /\
    (!t. t < 4
         ==> read (memory :> bytes64 (word_add config (word (24 + 8 * t)))) s =
             dc t) /\
    (!t. t < 4 /\ ~(dc t = word 0)
         ==> read (memory :> bytes64 (dc t)) s = a_ch t /\
             read (memory :> bytes64 (word_add (dc t) (word 8))) s = a_pk t) /\
    (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0)
         ==> read (memory :> bytes64 (word_add (a_ch t) (word 8))) s =
             a_hd t) /\
    (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0) /\
         ~(a_hd t = word 0)
         ==> read (memory :> bytes32 (a_hd t)) s = a_hpt t /\
             read (memory :> bytes32 (word_add (a_hd t) (word 64))) s =
             a_hnid t) /\
    (!t. t < 4
         ==> (fem6 t = word 0 \/ fem6 t = dc t) /\
             (fwm6 t = word 0 \/ fwm6 t = dc t)) /\
    (~(fex6 = word 0 /\ fwc6 = word 0)
     ==> ~(tls_ch_ext ch tls_ext_server_name = NONE)) /\
    s2n_prch_sa_err_gcc13_O2 pc av0 mode a_ptype config override cpolicy
      a_prefs a_count a_iana (\i. s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2
        ((word_subword flg1 (0, 8)):byte) \/ ~(config = word 0) /\ bit 1
        fflags) mode (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
        csv svv j) 40 4):int32) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
        av0 csv svv j)) (eph j)
          (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t))
          a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i)
          (a_hash i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss = NONE /\
    s2n_prch_sa_stored_gcc13_O2 pc av0 (word (s2n_sca_field_gcc13_O2
      (s2n_sca_effv_gcc13_O2 av0 csv svv j) 40 4):int32) mode a_ptype a_count
      a_sch
      a_iana (\i. s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1 (0,
        8)):byte) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
        (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j) 40
        4):int32) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j))
        (eph j)
          (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t))
          a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i)
          (a_hash i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss x /\
    read (memory :> bytes64 (word_add conn (word 1416))) s = x /\
    ~(x = word 0) /\
    s2n_scfsa_cert_type_gcc13_O2 pc x
      (read (memory :> bytes32 (word_add x (word 20))) s) < 4 /\
    read (memory :> bytes64 (word_add conn (word 1432))) s =
    s2n_compatible_cert_gcc13_O2 fex6 fwc6
      (fem6 (s2n_scfsa_cert_type_gcc13_O2 pc x
               (read (memory :> bytes32 (word_add x (word 20))) s)))
      (fwm6 (s2n_scfsa_cert_type_gcc13_O2 pc x
               (read (memory :> bytes32 (word_add x (word 20))) s)))
      (dc (s2n_scfsa_cert_type_gcc13_O2 pc x
             (read (memory :> bytes32 (word_add x (word 20))) s))) /\
    ~(s2n_compatible_cert_gcc13_O2 fex6 fwc6
        (fem6 (s2n_scfsa_cert_type_gcc13_O2 pc x
                 (read (memory :> bytes32 (word_add x (word 20))) s)))
        (fwm6 (s2n_scfsa_cert_type_gcc13_O2 pc x
                 (read (memory :> bytes32 (word_add x (word 20))) s)))
        (dc (s2n_scfsa_cert_type_gcc13_O2 pc x
               (read (memory :> bytes32 (word_add x (word 20))) s))) =
      word 0) /\
    read X0 s = word 0
    ==> tls_cv_scheme_ok (read (memory :> bytes16 x) s) /\
        EX (\cert. tls_cert_legal cfg ch cert (read (memory :> bytes16 x) s))
           (s2n_certs_at (s2n_default_certs config s) (tls_cfg_certs cfg)
              (read (memory :> bytes64 (word_add conn (word 1432))) s)) /\
        EX (\(a,iana,hash,sigalg,minv,maxv,nid).
              read (memory :> bytes64
                (word_add conn
                  (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                s = word(pc + a) /\ ~(a = data_s2n_null_sig_scheme) /\
              ~(hash = 0) /\ ~(sigalg = 226))
           s2n_static_schemes_gcc13_O2`;;

let S2N_HCC_CERT = assume_spec S2N_HCC_CERT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The static regions of the choice.                                         *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The regions that the internal part reads through the suite, the curve and *)
(* the scheme stored (s2n_fp_suite, s2n_fp_kex, s2n_fp_choice) are in the    *)
(* data segment of the image: the suite and its record algorithm are static  *)
(* objects of the tables, and so are the curve and the scheme; the           *)
(* conclusions of S2N_HCC_SUITE, S2N_HCC_GROUP and S2N_HCC_CERT are the      *)
(* hypotheses.                                                               *)
(* ========================================================================= *)

let S2N_HCC_STATIC_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (conn:int64)
   (ms:(byte list)list) (s:armstate) (sec:int64) (p:int64).
    pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
    s2n_pol_closed pc conn s /\ s2n_srv_env pc imp hs12 sm12 s /\
    ~(ms = []) /\
    read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
    read (memory :> bytes64 sec) s = p /\
    MEM p (s2n_pol_suite_list conn s) /\
    ~(read (memory :> bytes64 (word_add p (word 48))) s = word 0) /\
    ~(read (memory :> bytes64 (word_add conn (word 600))) s = word 0) /\
    ALL (\off. let p = read (memory :> bytes64
                         (word_add conn (word off))) s in
               p = word 0 \/ MEM p (s2n_pol_curve_list conn s))
        [s2n_connection__kex_params__server_ecc_evp_params;
         s2n_connection__kex_params__client_ecc_evp_params] /\
    EX (\(a,iana,hash,sigalg,minv,maxv,nid).
          read (memory :> bytes64
            (word_add conn
              (word s2n_connection__handshake_params__server_cert_sig_scheme)))
            s = word(pc + a) /\ ~(a = data_s2n_null_sig_scheme) /\
          ~(hash = 0) /\ ~(sigalg = 226))
       s2n_static_schemes_gcc13_O2
    ==> ALL (\r. EX (contained r) [word 0,4096; word pc,libs2n_size;
                                   word(pc + libs2n_data),libs2n_data_size])
          (APPEND (s2n_fp_suite conn s)
            (APPEND (s2n_fp_kex conn s) (s2n_fp_choice ms conn s)))`;;

let S2N_HCC_STATIC = assume_spec S2N_HCC_STATIC_STMT;;

(* ------------------------------------------------------------------------- *)
(* The suite of the second hello.                                            *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The check that the image makes after a HelloRetryRequest (the guard of    *)
(* the post of s2n_process_client_hello: with a protocol version above TLS   *)
(* 1.2, the HelloRetryRequest bit in the handshake type after the callbacks  *)
(* and a message number that is not 0, the two bytes of the suite of the     *)
(* connection before the call must be those of the new suite, else the call  *)
(* fails with an error) shows that the suite chosen is that of the           *)
(* HelloRetryRequest. The entry invariant (s2n_int_choice at the entry) says *)
(* that the suite stored is that of the ServerHello of the trace, which is   *)
(* the HelloRetryRequest.                                                    *)
(* ========================================================================= *)

let S2N_HCC_SAME_STMT =
 `!(conn:int64) (s0:armstate) (s:armstate) (ms:(byte list)list)
   (sec:int64) (ocs:int64) (la:byte list) (cs:num->int64) (csv:num->num)
   (svv:num->num) (j:num) (kd:num) (t0:int32) (htype2:int32) (mn:int32)
   (av0:byte) (mode:int32) (cv1:byte) (sv1:byte).
    read (memory :> bytes64 (word_add conn (word 176))) s0 = sec /\
    read (memory :> bytes64 sec) s0 = ocs /\
    read (memory :> bytelist (word_add ocs (word 24),2)) s0 = la /\
    (!sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = s2n_conn_suite conn s0)
      /\
    read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
    read (memory :> bytes64 sec) s = cs j /\
    read (memory :> bytes(cs j,104)) s = csv j /\
    val av0 = 34 /\
    (htype2 = t0 \/ htype2 = word_or t0 (word 16)) /\
    (~(ms = []) ==> bit 4 t0 /\ 0 < val mn /\ val mn < 2 EXP 31) /\
    ~(33 < val (s2n_connection_protocol_version_gcc13_O2 av0 mode cv1 sv1) /\
      bit 4 (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2 (word 16)
             else htype2) /\
      (0 < val mn /\ val mn < 2 EXP 31) /\
      ~(la = tls_u16 (s2n_sca_iana_gcc13_O2
                      (s2n_sca_effv_gcc13_O2 av0 csv svv j))))
    ==> (!sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = s2n_conn_suite conn
      s)`;;

let S2N_HCC_SAME = assume_spec S2N_HCC_SAME_STMT;;

(* ------------------------------------------------------------------------- *)
(* The entry of a retry.                                                     *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* For a trace of messages that is not empty, the handshake type at the      *)
(* entry has the HelloRetryRequest bit (4) and the message number is not 0:  *)
(* the position in the row of the table of the handshake type                *)
(* (s2n_rel_progress) has the events of the trace, and only the row 51 of    *)
(* the two rows of the scope has the HelloRetryRequest. A finite check over  *)
(* the rows 35 and 51 of the tables.                                         *)
(* ========================================================================= *)

let S2N_HCC_RETRY_STMT =
 `!(conn:int64) (tr:tls_ev list) (s0:armstate).
    s2n_srv_fields_in conn tr s0 /\ S2N_HCP_TR_SHAPE tr /\
    ~(tls_ev_msgs tr = [])
    ==> bit 4 (read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__handshake_type))) s0) /\
        0 < val (read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__message_number))) s0)`;;

let S2N_HCC_RETRY = assume_spec S2N_HCC_RETRY_STMT;;

(* ------------------------------------------------------------------------- *)
(* The messages and the choices together.                                    *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* With the legality of the suite, the group and the scheme, the suite of    *)
(* the ServerHello and the facts of the HelloRetryRequest of the trace (the  *)
(* abstract invariant at the entry: tls_srv_trace, the shape of the          *)
(* messages, no cookie), either the hello is in an exit class of the machine *)
(* (tls_exit_ch: not in scope, no signature algorithms or groups, a first    *)
(* hello without a usable key share, a second hello without the share of the *)
(* group), or the machine can receive it (tls_srv_ch_ok) and the choices are *)
(* those of the invariant (s2n_int_choice for the messages with the hello    *)
(* appended). The suite facts are read through the secure parameters p.      *)
(* ========================================================================= *)

let S2N_HCC_RECV_STMT =
 `!P cfg (ss:byte list) (tr:tls_ev list) (st:tls_server_state) (m:byte list)
   (ch:tls_client_hello) (conn:int64) (s:armstate) (config:int64) (sec:int64)
   (p:int64).
    tls_srv_trace P cfg ss tr st /\
    S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
    tls_hrr_nocookie (tls_ev_msgs tr) /\
    tls_msg_ch m = SOME ch /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
    read (memory :> bytes64 sec) s = p /\
    tls_suite_legal cfg ch (s2n_conn_suite conn s) /\
    read (memory :> bytes32 (word_add p (word 96))) s =
    word(tls_suite_prf (s2n_conn_suite conn s)) /\
    (!gs. tls_ch_groups ch = SOME gs
          ==> tls_group_legal cfg ch
                (read (memory :> bytes16
                  (read (memory :> bytes64
                    (word_add conn (word 600))) s)) s) /\
              ~(read (memory :> bytes64 (word_add conn (word 600))) s =
                word 0)) /\
    (!ss'. tls_ch_sigalgs ch = SOME ss'
           ==> EX (\cert. tls_cert_legal cfg ch cert
                    (read (memory :> bytes16
                      (read (memory :> bytes64
                        (word_add conn (word 1416))) s)) s))
                  (s2n_certs_at (s2n_default_certs config s)
                     (tls_cfg_certs cfg)
                     (read (memory :> bytes64
                       (word_add conn (word 1432))) s))) /\
    (!sh. tls_ms_sh (tls_ev_msgs tr) = SOME sh
          ==> tls_sh_suite sh = s2n_conn_suite conn s) /\
    (~(tls_ev_msgs tr = [])
     ==> tls_ch_ext ch tls_ext_key_share = NONE \/
         ?ks. tls_ch_shares ch = SOME ks /\ LENGTH ks = 1)
    ==> tls_exit_ch P cfg (tls_ev_msgs tr) ch \/
        (tls_srv_ch_ok cfg (tls_ev_msgs tr) ch /\
         s2n_int_choice cfg conn (APPEND (tls_ev_msgs tr) [m]) s)`;;

let S2N_HCC_RECV = assume_spec S2N_HCC_RECV_STMT;;
