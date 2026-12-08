(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send(conn, out) (s2n_server_key_share_send_spec.ml)  *)
(* meets the generalized contract of the send callbacks of                   *)
(* s2n_extension_send_gen_spec.ml when the current message is not a          *)
(* HelloRetryRequest, i.e. for the key_share of a TLS 1.3 ServerHello:       *)
(*                                                                           *)
(*  - for an ECDHE curve (the kem group of the server is NULL; the client    *)
(*    sent no KEM key share, its KEM parameters are NULL), the data are the  *)
(*    KeyShareEntry tls_key_share_server (ciana,pub (val cnid) k) of the     *)
(*    curve's identifier ciana and the public value of some new key pair of  *)
(*    private key k, of 4 + ccs bytes for the curve's share size ccs, or the *)
(*    callback fails. The kex_params of the connection before the call       *)
(*    satisfy s2n_kssg_kex_gcc13_O2 below (the fields that the function      *)
(*    reads: the curve, no key yet, no kem group, the client's curve, key    *)
(*    and KEM parameters, and the hybrid curve); afterwards they are not     *)
(*    constrained.                                                           *)
(*                                                                           *)
(*  - for a KEM group kg (the curve of the server is NULL) and a client's    *)
(*    KEM share (its KEM ckem is not NULL), whose public key pkb (pklen      *)
(*    bytes) is a block (cpkdata,val pklen) of the allocator, as             *)
(*    s2n_kem_recv_public_key leaves it, the data are the KeyShareEntry      *)
(*    tls_key_share_server (kgiana,ke) of the group's identifier kgiana and  *)
(*    the key_exchange ke (s2n_kss_ke_gcc13_O2 of                            *)
(*    s2n_server_key_share_send_spec.ml): the KEM ciphertext kct (val knid)  *)
(*    pkb x for some randomness x, alone for a pure KEM group (whose curve   *)
(*    is the curve none) and otherwise with the public value pub (val hnid)  *)
(*    k of a new key pair of the hybrid curve in the order of the group's    *)
(*    flag, of 4 + kctlen bytes, or 4 + kctlen + hcs for a hybrid group      *)
(*    (s2n_kssg_kem_l_gcc13_O2 and s2n_kssg_kem_d_gcc13_O2), or the callback *)
(*    fails. The kex_params before the call satisfy                          *)
(*    s2n_kssg_kem_kex_gcc13_O2 (as s2n_kssg_kex_gcc13_O2, with the kem      *)
(*    group kg and no curve).                                                *)
(*                                                                           *)
(* The generalized contract can describe the block of the key as it stands,  *)
(* through its allocator model: the statement for a KEM group uses the       *)
(* frozen model of the blocks bl with contents cv                            *)
(* (s2n_kssg_frozen_repr_gcc13_O2 and s2n_kssg_frozen_live_gcc13_O2 below),  *)
(* in which those blocks are part of the representation of the allocator     *)
(* instead of live blocks. It is an allocator model whenever the original is *)
(* (S2N_KSSG_FROZEN_MODEL), so the theorems stated with the generalized      *)
(* contracts, for any allocator model, apply to it: with it a callback may   *)
(* rely on the contents of the frozen blocks (here the key, in bl with the   *)
(* contents num_of_bytelist pkb) and keeps them and the blocks. The          *)
(* statement rests on the theorem of s2n_server_key_share_send_live_spec.ml, *)
(* for a key that is a live block (the theorem of                            *)
(* s2n_server_key_share_send_spec.ml has the key apart from the owned        *)
(* regions of the allocator, which a block of the allocator is not).         *)
(*                                                                           *)
(* The hypotheses are those of the statement of s2n_server_key_share_send:   *)
(* the contracts of the allocator and of AWS-LC (whose region is (ka,kl)),   *)
(* with its stack window of sk + 352 bytes inside the 65536 of the contract; *)
(* the fields of the connection outside the kex_params (the state of the     *)
(* handshake and the configuration pointers) in its bytes cc; and the        *)
(* environment: the GOT slots, the allocator's hooks, the tables of the      *)
(* handshake and the structures that the function reads through pointers     *)
(* (the curve, the configuration and its security policy, the KEM            *)
(* preferences, the kem group, the KEM of the client and the hybrid curve)   *)
(* with their contents in every state in which the image, the library's data *)
(* and the second region (xa,xl) have their contents, and those structures   *)
(* in one of these regions.                                                  *)
(*                                                                           *)
(* The two bytes of the KEM of the client that the theorem of the function   *)
(* reads (its public key length, at ckem + 14) belong to the environment     *)
(* hypotheses of a KEM share only: for an ECDHE group ckem is NULL, the      *)
(* bytes are in the first page, in neither the library's data nor the second *)
(* region, so the statement for an ECDHE group has them (their containment   *)
(* in one of these regions and their value in every state) under             *)
(* ~(ckem = word 0), where it is as before (an earlier form without the      *)
(* guard had an antecedent that no instance can meet). The proof chooses     *)
(* the bytes at the address ckem + 14 of the state as the ghost pklen of     *)
(* the theorem; their separation from the stack and the TLS block comes from *)
(* the first page of the contract.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_live_spec.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecdhe_server_curve"; "s2n_ecdhe_server_pkey"; "s2n_kss_pq_skg";
   "s2n_ecdhe_client_curve"; "s2n_ecdhe_client_pkey"; "s2n_kss_pq_skem";
   "s2n_kss_pq_ckg"; "s2n_kss_pq_ckem"; "s2n_kss_pq_cpkdata";
   "s2n_kss_pq_cpksz"; "s2n_kss_hpe_curve"; "s2n_kss_hpe_pkey";
   "s2n_connection__kex_params"; "s2n_connection__kex_params_size"];;

let () = assert (layout "s2n_connection__kex_params" = 592 &&
                 layout "s2n_ecdhe_client_curve" = 648 &&
                 layout "s2n_ecdhe_client_pkey" = 656 &&
                 layout "s2n_kss_pq_cpkdata" = 784 &&
                 layout "s2n_kss_pq_cpksz" = 792 &&
                 layout "s2n_kss_hpe_curve" = 752 &&
                 layout "s2n_kss_hpe_pkey" = 760);;

(* ------------------------------------------------------------------------- *)
(* The kex_params kx of the connection at conn that the function reads, as   *)
(* reads in every state in which the kex_params are kx.                      *)
(* ------------------------------------------------------------------------- *)

let s2n_kssg_kex_gcc13_O2 = new_definition
 `s2n_kssg_kex_gcc13_O2 (conn:int64) (curve:int64) (ccurve:int64)
    (cpkey:int64) (skem:int64) (ckg:int64) (ckem:int64) (cpkdata:int64)
    (cpksz:int32) (hcurve:int64) (kx:num) <=>
   !s. read (memory :> bytes(word_add conn (word s2n_connection__kex_params),
                             s2n_connection__kex_params_size)) s = kx
       ==> read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_server_curve))) s = curve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_server_pkey))) s = word 0 /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_skg))) s = word 0 /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_client_curve))) s = ccurve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_client_pkey))) s = cpkey /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_skem))) s = skem /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_ckg))) s = ckg /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_ckem))) s = ckem /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_cpkdata))) s = cpkdata /\
           read (memory :> bytes32(word_add conn
                  (word s2n_kss_pq_cpksz))) s = cpksz /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_hpe_curve))) s = hcurve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_hpe_pkey))) s = word 0`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free ins conn cc
   curve (sm:int32) (htype:int32) (mn:int32) hs12 config override cpolicy
   eprefs ccurve cpkey ciana
   cnid ccs cgk skem kprefs cnt groups g ids ckg ckem pklen cpkdata cpksz
   hcurve hnid hcs hgk fm ff sk cnf pif scf pgf cxf kif kgf pff cff gef osf
   nrf enf (kv:num->int64->kex_obj option) (ko:num->K)
   (pub:num->num->byte list) (kct:num->byte list->num->byte list)
   (kss:num->byte list->num->byte list).
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract kif ea el ev sk ka kl kv ko /\
     evp_pkey_keygen_contract kgf ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     evp_pkey_get1_tls_encodedpoint_contract gef ea el ev sk ka kl kv ko pub /\
     openssl_free_contract osf ea el ev sk ka kl kv ko /\
     evp_pkey_kem_new_raw_public_key_contract nrf ea el ev sk ka kl kv ko /\
     evp_pkey_encapsulate_contract enf ea el ev sk ka kl kv ko kct kss /\
     sk + 352 <= 65536 /\
     ~(curve = word 0) /\ ckem = word 0 /\
     ~(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
       HELLO_RETRY_MSG) /\
     val htype < 256 /\ val mn < 32 /\ ~(ccs = word 0) /\
     (~(cgk = word 0)
      ==> cgk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
          cgk = word(pc + s2n_ecc_evp_generate_key_nist_curves)) /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__state_machine 4 = val sm /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__handshake_type 4 = val htype /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__message_number 4 = val mn /\
     s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__config 8 =
     val config /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__security_policy_override 8 = val override /\
     cc < 2 EXP (8 * s2n_connection_size) /\
     (!r. MEM r [curve,32]
          ==> contained r (word(pc + libs2n_data),libs2n_data_size) \/
              contained r (xa,xl)) /\
     (~(ckem = word 0)
      ==> contained (word_add ckem (word s2n_kem__public_key_length),2)
           (word(pc + libs2n_data),libs2n_data_size) \/
          contained (word_add ckem (word s2n_kem__public_key_length),2)
           (xa,xl)) /\
     (~(config = word 0)
      ==> contained (config,s2n_config_size)
           (word(pc + libs2n_data),libs2n_data_size) \/
          contained (config,s2n_config_size) (xa,xl)) /\
     (~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0)
      ==> contained ((if override = word 0 then cpolicy else override),
                     s2n_security_policy_size)
           (word(pc + libs2n_data),libs2n_data_size) \/
          contained ((if override = word 0 then cpolicy else override),
                     s2n_security_policy_size) (xa,xl)) /\
     (!s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
          read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
          dv /\
          read (memory :> bytes(xa,xl)) s = xv /\
          read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes16 curve) s = ciana /\
              read (memory :> bytes32(word_add curve (word 4))) s = cnid /\
              read (memory :> bytes8(word_add curve (word 16))) s = ccs /\
              read (memory :> bytes64(word_add curve (word 24))) s = cgk /\
              (~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__security_policy))) s = cpolicy /\
                   (~(override = word 0 /\ cpolicy = word 0)
                    ==> read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__ecc_preferences)))
                              s = eprefs /\
                        read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__kem_preferences)))
                              s = kprefs)) /\
              (~(ckem = word 0)
               ==> read (memory :> bytes16(word_add ckem
                     (word s2n_kem__public_key_length))) s = pklen) /\
              (~(kprefs = word 0)
               ==> read (memory :> bytes8(word_add kprefs
                      (word s2n_kem_preferences__tls13_kem_group_count))) s =
                   cnt /\
                   read (memory :> bytes64(word_add kprefs
                      (word s2n_kem_preferences__tls13_kem_groups))) s =
                   groups /\
                   (!j. j < val cnt
                        ==> read (memory :> bytes64
                                   (word_add groups (word(8 * j)))) s =
                            g j /\
                            read (memory :> bytes16(word_add (g j)
                                   (word s2n_kem_group__iana_id))) s =
                            ids j)) /\
              (~(hcurve = word 0)
               ==> read (memory :> bytes32(word_add hcurve (word 4))) s =
                   hnid /\
                   read (memory :> bytes8(word_add hcurve (word 16))) s =
                   hcs /\
                   read (memory :> bytes64(word_add hcurve (word 24))) s =
                   hgk) /\
              read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                   s =
              num_of_wordlist tls13_handshakes_gcc13_O2 /\
              read (memory :> bytes(word(pc + data_handshakes),32768)) s =
              hs12 /\
              read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s =
              word(pc + data_s2n_ecc_curve_none) /\
              read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
              read (memory :> bytes64(word(pc + got_free))) s = ff /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
              cnf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                   s = scf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
              pgf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
              cxf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_keygen_init))) s = kif /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_keygen))) s =
              kgf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
              pff /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
              cff /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_get1_tls_encodedpoint))) s =
              gef /\
              read (memory :> bytes64(word(pc + got_OPENSSL_free))) s = osf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_kem_new_raw_public_key))) s =
              nrf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_encapsulate))) s = enf /\
              read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
              word(pc + s2n_mem_malloc_no_mlock_impl) /\
              read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
              word(pc + s2n_mem_free_no_mlock_impl) /\
              read (memory :> bytes8(word(pc + data_initialized))) s =
              word 1)
     ==> s2n_extension_send_send_gcontract_gcc13_O2
          (word(pc + s2n_server_key_share_send)) 65536 pc tga mmf msf tlsb
          ea el ev xa xl xv dv ka kl regions heap_repr live ins conn cc
          (s2n_kssg_kex_gcc13_O2 conn curve ccurve cpkey skem ckg ckem cpkdata
            cpksz hcurve)
          (\x. T) (4 + val ccs)
          (\d. ?k. d = tls_key_share_server(ciana,pub (val cnid) k) /\
                   LENGTH(pub (val cnid) k) = val ccs)`;;

let S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2 =
  assume_spec S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* Frozen blocks. For a list bl of live blocks of the allocator with the     *)
(* contents cv, s2n_kssg_frozen_repr_gcc13_O2 adds to the representation     *)
(* that the blocks of bl are live and have those contents, and               *)
(* s2n_kssg_frozen_live_gcc13_O2 takes them out of the live blocks. With the *)
(* same regions, this is again an allocator model (S2N_KSSG_FROZEN_MODEL):   *)
(* the bytes of the blocks of bl are owned bytes outside the live blocks,    *)
(* on which a representation may depend. (Generic in the allocator model;   *)
(* the definitions could move to utils/alloc_contract.ml.)                   *)
(* ------------------------------------------------------------------------- *)

let s2n_kssg_frozen_repr_gcc13_O2 = new_definition
 `s2n_kssg_frozen_repr_gcc13_O2 (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (bl:(int64#num)list) (cv:int64#num->num)
    (h:H) (s:armstate) <=>
    heap_repr h s /\ ALL (\b. MEM b (live h)) bl /\
    ALL (\b. read (memory :> bytes b) s = cv b) bl`;;

let s2n_kssg_frozen_live_gcc13_O2 = new_definition
 `s2n_kssg_frozen_live_gcc13_O2 (live:H->(int64#num)list)
    (bl:(int64#num)list) (h:H) =
    FILTER (\b. ~MEM b bl) (live h)`;;

let S2N_KSSG_FILTER_COMM = prove
 (`!P Q (l:A list). FILTER P (FILTER Q l) = FILTER Q (FILTER P l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  MAP_EVERY ASM_CASES_TAC [`(P:A->bool) h`; `(Q:A->bool) h`] THEN
  ASM_REWRITE_TAC[FILTER]);;

let S2N_KSSG_ALL_FILTER = prove
 (`!P Q (l:A list). ALL P l ==> ALL P (FILTER Q l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_FILTER] THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let S2N_KSSG_PAIRWISE_FILTER = prove
 (`!R P (l:A list). PAIRWISE R l ==> PAIRWISE R (FILTER P l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER; PAIRWISE] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[PAIRWISE; S2N_KSSG_ALL_FILTER]);;

let S2N_KSSG_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_KSSG_NONOVERLAPPING_SYM = prove
 (`!(x:int64#num) y. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_KSSG_FROZEN_MODEL = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free bl cv.
     allocator_model regions align heap_repr live alloc free
     ==> allocator_model regions align
          (s2n_kssg_frozen_repr_gcc13_O2 heap_repr live bl cv)
          (s2n_kssg_frozen_live_gcc13_O2 live bl) alloc free`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let mth = ASSUME
   `allocator_model regions align (heap_repr:H->armstate->bool) live
                    alloc free` in
  let m1,m2,m3,m4,m5 =
    match CONJUNCTS(REWRITE_RULE[allocator_model] mth) with
      [a;b;c;d;e] -> a,b,c,d,e | _ -> failwith "allocator_model" in
  let live_th = SPECL
   [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`] ALLOCATOR_MODEL_LIVE in
  REWRITE_TAC[allocator_model; s2n_kssg_frozen_repr_gcc13_O2;
              s2n_kssg_frozen_live_gcc13_O2] THEN
  REPEAT CONJ_TAC THENL
   [(* Well-formedness *)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:H`; `s:armstate`] m1) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[S2N_KSSG_ALL_FILTER; S2N_KSSG_PAIRWISE_FILTER];
    (* The frame property *)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `s':armstate`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`h:H`; `s:armstate`] m1) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(MP (SPECL [`h:H`; `s:armstate`] live_th)
              (CONJ mth (ASSUME `(heap_repr:H->armstate->bool) h s`))) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL
     [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `h:H`; `bl:(int64#num)list`;
      `cv:int64#num->num`; `s:armstate`; `s':armstate`]
     ALLOC_SNAPSHOT_FRAME) THEN
    ASM_REWRITE_TAC[alloc_snapshot] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`ALL (\b. EX (contained b) regions)
               ((live:H->(int64#num)list) h)`;
          `ALL (\b. MEM b ((live:H->(int64#num)list) h)) bl`] THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[S2N_KSSG_ALL_FILTER]; ALL_TAC] THEN
      REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
      X_GEN_TAC `y:int64#num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
          Comb(Comb(Const("EX",_),_),l) -> l = `bl:(int64#num)list`
        | _ -> false)) THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `MEM (b:int64#num) ((live:H->(int64#num)list) h)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ALL (\b. MEM b ((live:H->(int64#num)list) h)) bl` THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(b:int64#num = y)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `nonoverlapping (y:int64#num) b` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                       `(live:H->(int64#num)list) h`; `b:int64#num`;
                       `y:int64#num`] S2N_KSSG_PAIRWISE_MEM) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[S2N_KSSG_NONOVERLAPPING_SYM];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    (* A successful alloc *)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `n:num`; `p:int64`; `h':H`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`h:H`; `s:armstate`; `n:num`; `p:int64`; `h':H`] m3) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[S2N_KSSG_ALL_FILTER; FILTER] THEN
    SUBGOAL_THEN `~MEM (p:int64,n:num) bl` (fun th -> REWRITE_TAC[th]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `MEM (p:int64,n:num) ((live:H->(int64#num)list) h)`
    MP_TAC THENL
     [UNDISCH_TAC `ALL (\b. MEM b ((live:H->(int64#num)list) h)) bl` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
        Comb(Comb(Const("ALL",_),_),l) ->
          l = `(live:H->(int64#num)list) h` &&
          can (find_term (fun t -> match t with
                 Const("nonoverlapping",_) -> true | _ -> false))
              (concl th)
      | _ -> false)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    (* A failed alloc *)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `n:num`; `h':H`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC m4 THEN
    MAP_EVERY EXISTS_TAC [`s:armstate`; `n:num`] THEN ASM_REWRITE_TAC[];
    (* free *)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `p:int64`] THEN
    STRIP_TAC THEN
    (MP_TAC(SPECL [`h:H`; `s:armstate`; `p:int64`] m5) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       RULE_ASSUM_TAC(REWRITE_RULE[MEM_FILTER]) THEN ASM_MESON_TAC[];
       DISCH_THEN SUBST1_TAC]) THEN
    MATCH_ACCEPT_TAC S2N_KSSG_FILTER_COMM]);;

(* ------------------------------------------------------------------------- *)
(* The kex_params kx of the connection at conn that the function reads for a *)
(* KEM group kg (the server's curve is NULL), as reads in every state in     *)
(* which the kex_params are kx.                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_kssg_kem_kex_gcc13_O2 = new_definition
 `s2n_kssg_kem_kex_gcc13_O2 (conn:int64) (kg:int64) (ccurve:int64)
    (cpkey:int64) (skem:int64) (ckg:int64) (ckem:int64) (cpkdata:int64)
    (cpksz:int32) (hcurve:int64) (kx:num) <=>
   !s. read (memory :> bytes(word_add conn (word s2n_connection__kex_params),
                             s2n_connection__kex_params_size)) s = kx
       ==> read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_server_curve))) s = word 0 /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_server_pkey))) s = word 0 /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_skg))) s = kg /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_client_curve))) s = ccurve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_ecdhe_client_pkey))) s = cpkey /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_skem))) s = skem /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_ckg))) s = ckg /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_ckem))) s = ckem /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_pq_cpkdata))) s = cpkdata /\
           read (memory :> bytes32(word_add conn
                  (word s2n_kss_pq_cpksz))) s = cpksz /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_hpe_curve))) s = hcurve /\
           read (memory :> bytes64(word_add conn
                  (word s2n_kss_hpe_pkey))) s = word 0`;;

(* ------------------------------------------------------------------------- *)
(* The length and the data of the key_exchange of a KEM group: the KEM       *)
(* ciphertext of kctlen bytes for a pure KEM group (whose curve kgcurve is   *)
(* the curve none), and otherwise with the hybrid curve's share of hcs bytes *)
(* in the order of the flag kfirst (s2n_kss_ke_gcc13_O2), for some           *)
(* randomness x of the encapsulation for the client's public key pkb and     *)
(* some private key k.                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_kssg_kem_l_gcc13_O2 = new_definition
 `s2n_kssg_kem_l_gcc13_O2 (pure:bool) (kctlen:int16) (hcs:byte) =
    if pure then 4 + val kctlen else 4 + val kctlen + val hcs`;;

let s2n_kssg_kem_d_gcc13_O2 = new_definition
 `s2n_kssg_kem_d_gcc13_O2 (pure:bool) (kfirst:byte) (kgiana:int16)
    (knid:int32) (kctlen:int16) (hnid:int32) (hcs:byte) (pkb:byte list)
    (pub:num->num->byte list) (kct:num->byte list->num->byte list)
    (d:byte list) <=>
    ?x k. LENGTH(kct (val knid) pkb x) = val kctlen /\
          (~pure ==> LENGTH(pub (val hnid) k) = val hcs) /\
          d = tls_key_share_server
               (kgiana,s2n_kss_ke_gcc13_O2 pure (bit 0 kfirst)
                        (kct (val knid) pkb x) (pub (val hnid) k))`;;

(* ------------------------------------------------------------------------- *)
(* The statement for a KEM group.                                            *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_kem_group_size"; "s2n_kem_group__iana_id"; "s2n_kem_group__curve";
   "s2n_kem_group__kem"; "s2n_kem_group__send_kem_first";
   "s2n_kem__public_key_length"; "s2n_kem__encapsulate"; "s2n_kem__kem_nid";
   "s2n_kem__shared_secret_key_length"; "s2n_kem__ciphertext_length";
   "s2n_evp_kem_encapsulate"; "data_s2n_ecc_curve_none";
   "got_s2n_ecc_curve_none"; "s2n_ecc_evp_generate_key_x25519";
   "s2n_ecc_evp_generate_key_nist_curves"];;

let S2N_SERVER_KEY_SHARE_SEND_GEN_KEM_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl regions align
   (heap_repr:H->armstate->bool) live alloc free ins conn cc
   kg (sm:int32) (htype:int32) (mn:int32) hs12 config override cpolicy
   eprefs ccurve cpkey skem kprefs cnt groups g ids kgiana kgcurve kgkem
   kfirst ckg ckem pklen cpkdata cpksz enc knid ksslen kctlen pkb bl cv
   hcurve hnid hcs hgk fm ff sk cnf pif scf pgf cxf kif kgf pff cff gef osf
   nrf enf (kv:num->int64->kex_obj option) (ko:num->K)
   (pub:num->num->byte list) (kct:num->byte list->num->byte list)
   (kss:num->byte list->num->byte list).
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract kif ea el ev sk ka kl kv ko /\
     evp_pkey_keygen_contract kgf ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     evp_pkey_get1_tls_encodedpoint_contract gef ea el ev sk ka kl kv ko pub /\
     openssl_free_contract osf ea el ev sk ka kl kv ko /\
     evp_pkey_kem_new_raw_public_key_contract nrf ea el ev sk ka kl kv ko /\
     evp_pkey_encapsulate_contract enf ea el ev sk ka kl kv ko kct kss /\
     sk + 352 <= 65536 /\
     ~(kg = word 0) /\ ~(kgkem = word 0) /\ ~(ckem = word 0) /\
     ~(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
       HELLO_RETRY_MSG) /\
     val htype < 256 /\ val mn < 32 /\
     ~(ksslen = word 0) /\ ~(kctlen = word 0) /\
     (~(enc = word 0) ==> enc = word(pc + s2n_evp_kem_encapsulate)) /\
     (~(kgcurve = word(pc + data_s2n_ecc_curve_none))
      ==> val kctlen + val hcs < 65536 /\ ~(hcs = word 0) /\
          ~(hcurve = word 0) /\
          (~(hgk = word 0)
           ==> hgk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
               hgk = word(pc + s2n_ecc_evp_generate_key_nist_curves))) /\
     MEM (cpkdata,val pklen) bl /\ LENGTH pkb = val pklen /\
     cv (cpkdata,val pklen) = num_of_bytelist pkb /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__state_machine 4 = val sm /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__handshake_type 4 = val htype /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__handshake__message_number 4 = val mn /\
     s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__config 8 =
     val config /\
     s2n_extension_send_bytes_gcc13_O2 cc
      s2n_connection__security_policy_override 8 = val override /\
     cc < 2 EXP (8 * s2n_connection_size) /\
     (!r. MEM r [kg,s2n_kem_group_size; ckem,48;
                 word_add ckem (word s2n_kem__public_key_length),2]
          ==> contained r (word(pc + libs2n_data),libs2n_data_size) \/
              contained r (xa,xl)) /\
     (~(kgcurve = word(pc + data_s2n_ecc_curve_none))
      ==> contained (hcurve,32) (word(pc + libs2n_data),libs2n_data_size) \/
          contained (hcurve,32) (xa,xl)) /\
     (~(kprefs = word 0)
      ==> !r. MEM r [kprefs,32] \/
              (?j. j < val(cnt:byte) /\
                   (r = (word_add groups (word(8 * j)),8) \/
                    r = (word_add ((g:num->int64) j)
                                  (word s2n_kem_group__iana_id),2)))
              ==> contained r (word(pc + libs2n_data),libs2n_data_size) \/
                  contained r (xa,xl)) /\
     (~(config = word 0)
      ==> contained (config,s2n_config_size)
           (word(pc + libs2n_data),libs2n_data_size) \/
          contained (config,s2n_config_size) (xa,xl)) /\
     (~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0)
      ==> contained ((if override = word 0 then cpolicy else override),
                     s2n_security_policy_size)
           (word(pc + libs2n_data),libs2n_data_size) \/
          contained ((if override = word 0 then cpolicy else override),
                     s2n_security_policy_size) (xa,xl)) /\
     (!s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
          read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
          dv /\
          read (memory :> bytes(xa,xl)) s = xv /\
          read (memory :> bytes(ea,el)) s = ev
          ==> (~(config = word 0)
               ==> read (memory :> bytes64(word_add config
                          (word s2n_config__security_policy))) s = cpolicy /\
                   (~(override = word 0 /\ cpolicy = word 0)
                    ==> read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__ecc_preferences)))
                              s = eprefs /\
                        read (memory :> bytes64(word_add
                               (if override = word 0 then cpolicy
                                else override)
                               (word s2n_security_policy__kem_preferences)))
                              s = kprefs)) /\
              read (memory :> bytes16(word_add kg
                     (word s2n_kem_group__iana_id))) s = kgiana /\
              read (memory :> bytes64(word_add kg
                     (word s2n_kem_group__curve))) s = kgcurve /\
              read (memory :> bytes64(word_add kg
                     (word s2n_kem_group__kem))) s = kgkem /\
              read (memory :> bytes8(word_add kg
                     (word s2n_kem_group__send_kem_first))) s = kfirst /\
              read (memory :> bytes16(word_add ckem
                     (word s2n_kem__public_key_length))) s = pklen /\
              read (memory :> bytes64(word_add ckem
                     (word s2n_kem__encapsulate))) s = enc /\
              read (memory :> bytes32(word_add ckem
                     (word s2n_kem__kem_nid))) s = knid /\
              read (memory :> bytes16(word_add ckem
                     (word s2n_kem__shared_secret_key_length))) s = ksslen /\
              read (memory :> bytes16(word_add ckem
                     (word s2n_kem__ciphertext_length))) s = kctlen /\
              (~(kprefs = word 0)
               ==> read (memory :> bytes8(word_add kprefs
                      (word s2n_kem_preferences__tls13_kem_group_count))) s =
                   cnt /\
                   read (memory :> bytes64(word_add kprefs
                      (word s2n_kem_preferences__tls13_kem_groups))) s =
                   groups /\
                   (!j. j < val cnt
                        ==> read (memory :> bytes64
                                   (word_add groups (word(8 * j)))) s =
                            g j /\
                            read (memory :> bytes16(word_add (g j)
                                   (word s2n_kem_group__iana_id))) s =
                            ids j)) /\
              (~(hcurve = word 0)
               ==> read (memory :> bytes32(word_add hcurve (word 4))) s =
                   hnid /\
                   read (memory :> bytes8(word_add hcurve (word 16))) s =
                   hcs /\
                   read (memory :> bytes64(word_add hcurve (word 24))) s =
                   hgk) /\
              read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                   s =
              num_of_wordlist tls13_handshakes_gcc13_O2 /\
              read (memory :> bytes(word(pc + data_handshakes),32768)) s =
              hs12 /\
              read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s =
              word(pc + data_s2n_ecc_curve_none) /\
              read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
              read (memory :> bytes64(word(pc + got_free))) s = ff /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
              cnf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                   s = scf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
              pgf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
              cxf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_keygen_init))) s = kif /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_keygen))) s =
              kgf /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
              pff /\
              read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
              cff /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_get1_tls_encodedpoint))) s =
              gef /\
              read (memory :> bytes64(word(pc + got_OPENSSL_free))) s = osf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_kem_new_raw_public_key))) s =
              nrf /\
              read (memory :> bytes64
                     (word(pc + got_EVP_PKEY_encapsulate))) s = enf /\
              read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
              word(pc + s2n_mem_malloc_no_mlock_impl) /\
              read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
              word(pc + s2n_mem_free_no_mlock_impl) /\
              read (memory :> bytes8(word(pc + data_initialized))) s =
              word 1)
     ==> s2n_extension_send_send_gcontract_gcc13_O2
          (word(pc + s2n_server_key_share_send)) 65536 pc tga mmf msf tlsb
          ea el ev xa xl xv dv ka kl regions
          (s2n_kssg_frozen_repr_gcc13_O2 heap_repr live bl cv)
          (s2n_kssg_frozen_live_gcc13_O2 live bl) ins conn cc
          (s2n_kssg_kem_kex_gcc13_O2 conn kg ccurve cpkey skem ckg ckem
            cpkdata cpksz hcurve)
          (\x. T)
          (s2n_kssg_kem_l_gcc13_O2
            (kgcurve = word(pc + data_s2n_ecc_curve_none)) kctlen hcs)
          (s2n_kssg_kem_d_gcc13_O2
            (kgcurve = word(pc + data_s2n_ecc_curve_none)) kfirst kgiana
            knid kctlen hnid hcs pkb pub kct)`;;

let S2N_SERVER_KEY_SHARE_SEND_GEN_KEM_GCC13_O2 =
  assume_spec S2N_SERVER_KEY_SHARE_SEND_GEN_KEM_GCC13_O2_STMT;;
