(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ======================================================================= *)
(* Helpers of the lift of s2n_tls13_cert_verify_send to the repaired       *)
(* contract of the top-level statement (S2N_HSEE_CV_SEND_CONTRACT of       *)
(* s2n_contracts_discharged_hsee.ml).                                      *)
(*                                                                         *)
(* The handler signs the transcript hash of the handshake with the key of  *)
(* the chain and key of the connection (RFC 8446, 4.4.3) and writes the    *)
(* body of the CertificateVerify message into handshake.io: the IANA value *)
(* of the signature scheme and the signature, as a vector with a 16-bit    *)
(* length.                                                                 *)
(*                                                                         *)
(* The lemmas below: the contracts of the digest group of AWS-LC with the  *)
(* decoder of the whole state (the triple of the decoders of the public    *)
(* keys, the signing contexts and the signature group of the theorem of    *)
(* the handler) from those with the decoder of the digest group; the slots *)
(* of the data of the image that the handler reads; what the RFC side says *)
(* of the body written (it decodes, it is a legal server CertificateVerify *)
(* for the last ClientHello and the certificate of the choice, its         *)
(* signature is that of the signature primitive of the abstract machine    *)
(* for the transcript hash); frames of memory regions; and the facts about *)
(* the live blocks of the allocator (the pointers of a model are distinct, *)
(* the blocks that the handler allocates and frees leave the other live    *)
(* blocks as they were, and the part of the invariant that the handler     *)
(* does not write reads the live blocks only as a set).                    *)
(* ======================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_cv_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_cert.ml";;

(* ----------------------------------------------------------------------- *)
(* Contracts of the digest group with another decoder: a decoder ko2 that  *)
(* is a function of the decoder ko1 of the contract (ko1 m1 = ko1 m2       *)
(* implies ko2 m1 = ko2 m2) has the same contract (the frame of AWS-LC's   *)
(* region keeps the observation ko2 as it keeps ko1).                      *)
(* ----------------------------------------------------------------------- *)

let S2N_HSEE_ENSURES_POST = prove
 (`!(P:A->bool) C Q Q'.
     (!x. Q x ==> Q' x) ==> ensures step P Q C ==> ensures step P Q' C`,
  MESON_TAC[ENSURES_POSTCONDITION_THM]);;

let S2N_HSEE_MD_FRAME_KO = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko1:num->K) (ko2:num->J) m p m'.
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_md_ctx_frame mdr ko1 m p m'
     ==> evp_md_ctx_frame mdr ko2 m p m'`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let hsee_md_ko_tac cdef =
  REPEAT GEN_TAC THEN REWRITE_TAC[cdef] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun h ->
    if is_forall(concl h) &&
       not(is_forall(snd(dest_forall(concl h))) && false) &&
       has_const_named "ensures" (concl h)
    then MP_TAC(SPEC_ALL h) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HSEE_ENSURES_POST THEN
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_MESON_TAC[S2N_HSEE_MD_FRAME_KO];;

let S2N_HSEE_MD_NEW_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J).
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_md_ctx_new_contract f ea el ev sk ka kl mdr ko1
     ==> evp_md_ctx_new_contract f ea el ev sk ka kl mdr ko2`,
  hsee_md_ko_tac evp_md_ctx_new_contract);;

let S2N_HSEE_MD_FREE_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J).
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_md_ctx_free_contract f ea el ev sk ka kl mdr ko1
     ==> evp_md_ctx_free_contract f ea el ev sk ka kl mdr ko2`,
  hsee_md_ko_tac evp_md_ctx_free_contract);;

let S2N_HSEE_MD_COPY_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J).
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_md_ctx_copy_ex_contract f ea el ev sk ka kl mdr ko1
     ==> evp_md_ctx_copy_ex_contract f ea el ev sk ka kl mdr ko2`,
  hsee_md_ko_tac evp_md_ctx_copy_ex_contract);;

let S2N_HSEE_MD_INIT_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J) mds.
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_digestinit_ex_contract f ea el ev sk ka kl mdr ko1 mds
     ==> evp_digestinit_ex_contract f ea el ev sk ka kl mdr ko2 mds`,
  hsee_md_ko_tac evp_digestinit_ex_contract);;

let S2N_HSEE_MD_UPDATE_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J).
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_digestupdate_contract f ea el ev sk ka kl mdr ko1
     ==> evp_digestupdate_contract f ea el ev sk ka kl mdr ko2`,
  hsee_md_ko_tac evp_digestupdate_contract);;

let S2N_HSEE_MD_FINAL_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J) (H:num->byte list->byte list) HL.
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_digestfinal_ex_contract f ea el ev sk ka kl mdr ko1 H HL
     ==> evp_digestfinal_ex_contract f ea el ev sk ka kl mdr ko2 H HL`,
  hsee_md_ko_tac evp_digestfinal_ex_contract);;

let S2N_HSEE_MD_XOF_KO = prove
 (`!f ea el ev sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko1:num->K) (ko2:num->J) (H:num->byte list->byte list) HL.
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     evp_digestfinalxof_contract f ea el ev sk ka kl mdr ko1 H HL
     ==> evp_digestfinalxof_contract f ea el ev sk ka kl mdr ko2 H HL`,
  hsee_md_ko_tac evp_digestfinalxof_contract);;

(* ----------------------------------------------------------------------- *)
(* The slots of the data of the image that the handler reads: the GOT      *)
(* slots of the library functions that it calls (the environment has the   *)
(* relocations of the loader), and the pointer of the function reset of    *)
(* the table of the EVP hashes.                                            *)
(* ----------------------------------------------------------------------- *)

let hsee_cv_got_names =
  ["malloc"; "free"; "EVP_MD_CTX_reset"; "EVP_PKEY_get_raw_public_key";
   "EVP_PKEY_size"; "EVP_PKEY_CTX_new"; "EVP_PKEY_CTX_free";
   "EVP_PKEY_sign_init"; "EVP_PKEY_sign"; "EVP_PKEY_CTX_set_signature_md";
   "EVP_PKEY_CTX_set_rsa_padding"; "EVP_PKEY_CTX_set_rsa_pss_saltlen";
   "EVP_MD_CTX_set_pkey_ctx"; "EVP_DigestSignFinal"];;
let hsee_cv_got_offsets =
  map (fun n -> layout ("got_" ^ n)) hsee_cv_got_names;;

let hsee_cv_got_stmt =
  parse_term
   ("!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate). " ^
    "s2n_srv_env pc imp hs12 sm12 s ==> " ^
    String.concat " /\\ "
     (map (fun n -> Printf.sprintf
        "read (memory :> bytes64(word(pc + got_%s))) s = imp \"%s\"" n n)
      hsee_cv_got_names));;

let S2N_HSEE_CV_ENV_GOT = prove
 (hsee_cv_got_stmt,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (map (REWRITE_RULE[GSYM WORD_ADD])
         (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at hsee_cv_got_offsets) th)))
    else NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[WORD_ADD] THEN
  REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the library is initialized and not in FIPS mode, and the callbacks of     *)
(* malloc and free are those without mlock (s2n_lib_init)                    *)

let S2N_HSEE_CV_ENV_INIT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes8(word(pc + data_initialized))) s = word 1 /\
         read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled))) s =
         word 0 /\
         read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
         word(pc + s2n_mem_malloc_no_mlock_impl) /\
         read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
         word(pc + s2n_mem_free_no_mlock_impl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env; s2n_lib_init] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSEE_CV_ENV_RESET = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64
                (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
         word(pc + s2n_evp_hash_reset)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xf8778]) th))
    else NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* What the RFC side says of the body of the message: the decoder, the     *)
(* event, that it is not a hello, its length and well-formedness, and its  *)
(* legality (RFC 8446, 4.4.3: the signature is that of the key of the      *)
(* certificate chosen over the transcript hash with the context string of  *)
(* the server).                                                            *)
(* ----------------------------------------------------------------------- *)

let S2N_HSEE_CV_DEC = prove
 (`!a s. tls_certificate_verify_wf (a,s)
         ==> tls_decode tls_get_certificate_verify
               (tls_certificate_verify (a,s)) = SOME (a,s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_CERTIFICATE_VERIFY) THEN
  DISCH_THEN(MP_TAC o
    SPECL [`tls_certificate_verify (a:int16,s:byte list)`;
           `(a:int16,s:byte list)`]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_CV_EVENT = prove
 (`!body. tls_handshake_wf (tls_msg_certificate_verify,body)
          ==> tls_ev_event (EvMsg F (tls_handshake
                (tls_msg_certificate_verify,body)))
              = SOME (HandshakeEvent SendCertificateVerify)`,
  REPEAT STRIP_TAC THEN hsee_cert_msg_tac);;

let S2N_HSEE_CV_NONHELLO = prove
 (`!body. tls_nonhello_msg (tls_handshake (tls_msg_certificate_verify,body))`,
  GEN_TAC THEN
  REWRITE_TAC[tls_nonhello_msg; tls_handshake; NOT_CONS_NIL; HD] THEN
  REWRITE_TAC[tls_msg_certificate_verify; tls_msg_client_hello;
              tls_msg_server_hello] THEN
  REWRITE_TAC hsee_msg_neq);;

let S2N_HSEE_CV_NOTCERT = prove
 (`!body. ~(HD (tls_handshake (tls_msg_certificate_verify,body)) =
            tls_msg_certificate)`,
  GEN_TAC THEN REWRITE_TAC[tls_handshake; HD] THEN
  REWRITE_TAC[tls_msg_certificate_verify; tls_msg_certificate] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_HSEE_CV_OK = prove
 (`!P cfg ss ms a sg.
     tls_certificate_verify_wf (a,sg) /\
     tls_handshake_wf (tls_msg_certificate_verify,
                       tls_certificate_verify (a,sg)) /\
     tls_srv_cv_ok P cfg ms (a,sg)
     ==> tls_srv_ok P cfg ss ms F
           (tls_handshake (tls_msg_certificate_verify,
                           tls_certificate_verify (a,sg)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_srv_ok] THEN
  ASM_SIMP_TAC[S2N_HSEE_HS_DEC] THEN
  REWRITE_TAC[tls_opt_all] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[] THEN
  REWRITE_TAC[tls_msg_server_hello; tls_msg_encrypted_extensions;
              tls_msg_certificate_request; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_finished] THEN
  REWRITE_TAC hsee_msg_neq THEN
  ASM_SIMP_TAC[S2N_HSEE_CV_DEC; tls_opt_all]);;

let S2N_HSEE_CV_LENGTH = prove
 (`!(a:int16) (sg:byte list).
     LENGTH sg < 2 EXP 16
     ==> LENGTH (tls_certificate_verify (a,sg)) = 4 + LENGTH sg`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_certificate_verify; LENGTH_APPEND; LENGTH_TLS_VECTOR;
              LENGTH_TLS_U16] THEN ARITH_TAC);;

let S2N_HSEE_CV_WF = prove
 (`!(a:int16) (sg:byte list).
     LENGTH sg < 2 EXP 16
     ==> tls_certificate_verify_wf (a,sg) /\
         tls_handshake_wf (tls_msg_certificate_verify,
                           tls_certificate_verify (a,sg))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_certificate_verify_wf; tls_handshake_wf; tls_bounded] THEN
  MP_TAC(SPECL [`a:int16`; `sg:byte list`] S2N_HSEE_CV_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_HSEE_CV_E0 = prove
 (`tls_ev_event (EvMsg F (tls_handshake (tls_msg_certificate_verify,
     tls_certificate_verify (word 0:int16,[]:byte list)))) =
   SOME (HandshakeEvent SendCertificateVerify)`,
  MP_TAC(SPEC `tls_certificate_verify (word 0:int16,[]:byte list)`
              S2N_HSEE_CV_EVENT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`word 0:int16`; `[]:byte list`] S2N_HSEE_CV_WF) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSEE_CV_CONTENT = prove
 (`!(H:num->byte list->byte list) (c:int16) (ms:(byte list)list).
     tls_cv_content H c ms =
     tls_certificate_verify_content T
       (tls_transcript_hash (H(tls_suite_prf c)) ms)`,
  REWRITE_TAC[tls_cv_content; tls_certificate_verify_content;
              tls_certificate_verify_context; ITLIST; APPEND; APPEND_NIL;
              COND_CLAUSES]);;

let S2N_HSEE_CV_SIG = prove
 (`!(H:tls_hashf) SEAL OPEN pub pt dh ptv
    (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32)
    (key:num) (ss:int16) (c:byte list) (sg:byte list).
     tls_p_SIG (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) key ss c sg
     <=> ?r. sg = SIGN (Evp_sign_ctx key (tls_scheme_halg ss)
                         (if tls_scheme_pss ss then word 6 else FST(dps key))
                         (if tls_scheme_pss ss then word 0xffffffff
                          else SND(dps key)))
                       (H (tls_scheme_halg ss) c) r`,
  REWRITE_TAC[s2n_prims_of; tls_p_SIG; tls_sigf_of]);;

let S2N_HSEE_CV_CVOK = prove
 (`!(P:tls_prims) cfg (ms:(byte list)list) ch cert (a:int16) (sg:byte list).
     tls_ms_ch ms = SOME ch /\ tls_cert_legal cfg ch cert a /\
     tls_opt_chain (tls_ms_cert ms) = tls_cert_chain cert /\
     tls_p_SIG P (tls_cert_key cert) a
       (tls_cv_content (tls_p_H P) (tls_ms_suite ms) ms) sg /\
     LENGTH sg < 2 EXP 16
     ==> tls_srv_cv_ok P cfg ms (a,sg)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_srv_cv_ok] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a:int16`; `sg:byte list`] S2N_HSEE_CV_WF) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `cert:tls_cert` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tls_cert_legal cfg (ch:tls_client_hello) cert (a:int16)` THEN
  REWRITE_TAC[tls_cert_legal] THEN MESON_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* The scheme of the connection: the hash algorithm of an IANA scheme is   *)
(* none or one of the SHA-2 algorithms of the image, with the digest       *)
(* length of the table of the image; and the signature of the handler, for *)
(* a scheme with a hash algorithm and a PSS flag that agree with the IANA  *)
(* value, is a signature of the abstract machine.                          *)
(* ----------------------------------------------------------------------- *)

let S2N_HSEE_SCHEME_HALG = prove
 (`!(ss:int16). tls_scheme_halg ss = 0 \/ tls_scheme_halg ss = 4 \/
                tls_scheme_halg ss = 5 \/ tls_scheme_halg ss = 6`,
  GEN_TAC THEN REWRITE_TAC[tls_scheme_halg] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[]);;

let S2N_HSEE_SCHEME_HL = prove
 (`!(HL:num->num) (ss:int16).
     s2n_hash_sizes_law HL /\ ~(tls_scheme_halg ss = 0)
     ==> tls_scheme_halg ss <= 8 /\
         HL (tls_scheme_halg ss) =
         EL (tls_scheme_halg ss) s2n_hash_digest_sizes_gcc13_O2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_sizes_law] THEN
  MP_TAC(SPEC `ss:int16` S2N_HSEE_SCHEME_HALG) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HSEE_CV_SIG_OK = prove
 (`!(H:tls_hashf) SEAL OPEN pub pt dh ptv
    (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32)
    (mup:num->num->byte list) (cert:tls_cert) (iana:int16) (sga:int32)
    (halg:int32) (ha:num) (c:int16) (ms:(byte list)list) (rnd:num)
    (sg:byte list).
     ~(val sga = 226) /\ val halg = tls_scheme_halg iana /\
     ((val sga = 224 \/ val sga = 225) <=> tls_scheme_pss iana) /\
     ha = tls_suite_prf c /\
     sg = SIGN (s2n_pkey_evp_sign_ctx_gcc13_O2 dps (tls_cert_key cert) sga
                 (val halg))
               (H (val halg)
                  (APPEND (if val sga = 226
                           then mup (val halg) (tls_cert_key cert) else [])
                    (tls_certificate_verify_content T
                       (tls_transcript_hash (H ha) ms)))) rnd
     ==> tls_p_SIG (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps)
           (tls_cert_key cert) iana
           (tls_cv_content (tls_p_H (s2n_prims_of H SEAL OPEN pub pt dh ptv
                                       SIGN dps)) c ms) sg`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_HSEE_CV_SIG; S2N_HSEE_CV_CONTENT; s2n_prims_of; tls_p_H] THEN
  EXISTS_TAC `rnd:num` THEN
  ASM_REWRITE_TAC[s2n_pkey_evp_sign_ctx_gcc13_O2; APPEND_NIL; APPEND] THEN
  SUBGOAL_THEN `(if val(sga:int32) = 224 \/ val sga = 225 then word 6:int32
                 else FST ((dps:num->int32#int32) (tls_cert_key cert))) =
                (if tls_scheme_pss iana then word 6
                 else FST (dps (tls_cert_key cert)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* Frames of memory regions: a list of regions inside another list is      *)
(* subsumed, and the frame of a list that is an append is the sequence of  *)
(* the frames.                                                             *)
(* ----------------------------------------------------------------------- *)

let S2N_HSEE_ID_SUB = prove
 (`!(L:(int64#num)list).
     (=) subsumed MAYCHANGE (MAP (\r. memory :> bytes r) L)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE; SUBSUMED_REFL] THEN
  MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV);;

let S2N_HSEE_MAYCHANGE_SUB = prove
 (`!(L2:(int64#num)list) (L1:(int64#num)list).
     ALL (\r. EX (contained r) L2) L1
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) L1) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP; MAYCHANGE] THENL
   [MATCH_ACCEPT_TAC S2N_HSEE_ID_SUB; ALL_TAC] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(SPEC `L2:(int64#num)list` MAYCHANGE_REGIONS_IDEMPOT)] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSEE_MAYCHANGE_APPEND = prove
 (`!(L1:(int64#num)list) (L2:(int64#num)list).
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND L1 L2)) =
     MAYCHANGE (MAP (\r. memory :> bytes r) L1) ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; MAP; MAYCHANGE; SEQ_ID] THEN
  ASM_REWRITE_TAC[SEQ_ASSOC]);;

let S2N_HSEE_EX_APPEND = prove
 (`!(P:A->bool) l1 l2. EX P (APPEND l1 l2) <=> EX P l1 \/ EX P l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; EX] THEN
  ASM_REWRITE_TAC[DISJ_ASSOC] THEN CONV_TAC TAUT);;

let S2N_HSEE_CONTAINED_HEAD = prove
 (`!(x:int64) k n. k <= n ==> contained (x,k) (x,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC);;

(* ----------------------------------------------------------------------- *)
(* The live blocks of the allocator: the pointers of a model are distinct  *)
(* (so a pointer has one block), the live blocks of two heaps that agree   *)
(* on the blocks other than the six and have the six are the same set, and *)
(* the part of the invariant that the handler does not write only reads    *)
(* the live blocks as a set.                                               *)
(* ----------------------------------------------------------------------- *)

let S2N_HSEE_PTR_FN = prove
 (`(\(p:int64,m:num) (q:int64,n:num). ~(p = q)) =
   (\a:int64#num b:int64#num. ~(FST a = FST b))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; FST] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

let S2N_HSEE_PAIRWISE_PTR = prove
 (`!(l:(int64#num)list) (x:int64#num) (y:int64#num).
     PAIRWISE (\(p,m) (q,n). ~(p = q)) l /\ MEM x l /\ MEM y l /\
     FST x = FST y
     ==> x = y`,
  REWRITE_TAC[S2N_HSEE_PTR_FN] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `x:int64#num = h`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (hsl_is_app "ALL")) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `y:int64#num`) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `y:int64#num = h`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (hsl_is_app "ALL")) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `x:int64#num`) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let hsee_live_pw hh =
  subst [hh,`HH:H`] `PAIRWISE (\(p,m) (q,n). ~(p = q))
                       ((live:H->(int64#num)list) (HH:H))`;;

let hsee_live_mb hh =
  subst [hh,`HH:H`] `MEM (b:int64#num) ((live:H->(int64#num)list) (HH:H))`;;

let S2N_HSEE_LIVE_EQ = prove
 (`!(bl:(int64#num)list) (live:H->(int64#num)list) (h:H) (h':H).
     PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h) /\
     PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h') /\
     ALL (\x. MEM x (live h)) bl /\ ALL (\x. MEM x (live h')) bl /\
     s2n_hsee_carves_live live bl h' = s2n_hsee_carves_live live bl h
     ==> !x. MEM x (live h') <=> MEM x (live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:int64#num` THEN
  ASM_CASES_TAC `MEM (FST(x:int64#num)) (MAP FST (bl:(int64#num)list))` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `MEM (FST(x:int64#num)) (MAP FST (bl:(int64#num)list))`)) THEN
    REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
    SUBGOAL_THEN (hsee_live_mb `h:H`) ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (hsee_live_mb `h':H`) ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!hh:H. PAIRWISE (\(p,m) (q,n). ~(p = q))
                           ((live:H->(int64#num)list) hh) /\
                         MEM (b:int64#num) (live hh)
                         ==> (MEM (x:int64#num) (live hh) <=> x = b)`
     ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(SPECL [`(live:H->(int64#num)list) (hh:H)`; `x:int64#num`;
                      `b:int64#num`] S2N_HSEE_PAIRWISE_PTR) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(MP (SPEC `h:H` th) (CONJ (ASSUME (hsee_live_pw `h:H`))
                                      (ASSUME (hsee_live_mb `h:H`)))) THEN
      MP_TAC(MP (SPEC `h':H` th) (CONJ (ASSUME (hsee_live_pw `h':H`))
                                       (ASSUME (hsee_live_mb `h':H`))))) THEN
    CONV_TAC TAUT;
    MP_TAC(SPECL [`bl:(int64#num)list`; `live:H->(int64#num)list`; `h':H`;
                  `x:int64#num`] S2N_HSEE_CARVES_LIVE) THEN
    MP_TAC(SPECL [`bl:(int64#num)list`; `live:H->(int64#num)list`; `h:H`;
                  `x:int64#num`] S2N_HSEE_CARVES_LIVE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]);;

let S2N_HSEE_REST_LIVE = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (h':H) (g:tls_ghost) (s:armstate).
     (!x. MEM x (live h') <=> MEM x (live h))
     ==> (s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
            P cfg conn recvf sendf rctx sctx io iol inpf outpf live h' g s <=>
          s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
            P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hsl_rest; s2n_hsl_int_core_nohio; s2n_hsl_int_bufs_nohio;
              s2n_int_stuffer; s2n_int_ch; s2n_int_heap; s2n_int_out;
              s2n_int_blobs; s2n_srv_heap; ALL;
              LET_DEF; LET_END_DEF; GSYM EX_MEM] THEN
  ASM_REWRITE_TAC[]);;

(* the conjunct s2n_int_hio reads the live blocks as a set too *)

let S2N_HSEE_INT_HIO_LIVE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H)
    (ms:(byte list)list) (s:armstate).
     (!x. MEM x (live h') <=> MEM x (live h))
     ==> (s2n_int_hio conn live h' ms s <=> s2n_int_hio conn live h ms s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_PAIR_NE = prove
 (`!(p:int64) (q:int64) (n:num) (m:num). ~(p = q) ==> ~((p,n) = (q,m))`,
  REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Certificate message of the trace at the CertificateVerify.            *)
(* The abstract machine enters the state in which a CertificateVerify can be *)
(* sent only by a Certificate event (S_SENT_CERT), and the event of a        *)
(* message that the server sends as a Certificate is a message of the type   *)
(* Certificate. So if the CertificateVerify may come next, the messages of   *)
(* the trace have a message of the type Certificate (which the invariant     *)
(* then says that it decodes and that its chain is that of the stored        *)
(* choice).                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_STEP_H = prove
 (`!s e s1. tls_server_step s e s1
            ==> (((?x y. s1 = S_SENT_CERT x y) \/ (?x y. s1 = S_SENT_CV x y))
                 ==> e = SendCertificate \/
                     (?x y. s = S_SENT_CERT x y) \/
                     (?x y. s = S_SENT_CV x y))`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT; tls_server_finished;
              tls_server_flight2] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT] THEN
  TRY(MESON_TAC[]));;

let S2N_HSEE_RUN_H = prove
 (`!s es s'.
     tls_server_run s es s'
     ==> (~((?x y. s = S_SENT_CERT x y) \/ (?x y. s = S_SENT_CV x y)) /\
          ((?x y. s' = S_SENT_CERT x y) \/ (?x y. s' = S_SENT_CV x y))
          ==> MEM SendCertificate es)`,
  MATCH_MP_TAC tls_server_run_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN
    ASM_MESON_TAC[S2N_HSEE_STEP_H]]);;

let S2N_HSEE_STEP_CV = prove
 (`!s s1. tls_server_step s SendCertificateVerify s1
          ==> ?x y. s = S_SENT_CERT x y`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_EVENT_DISTINCT;
              TLS_SERVER_STATE_INJECTIVE] THEN
  MESON_TAC[]);;

let S2N_HSEE_MEM_HEVS = prove
 (`!rs e. MEM e (tls_server_handshake_events rs)
          ==> MEM (HandshakeEvent e) rs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST; MEM];
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `h:tls_server_record_event`
                           (cases "tls_server_record_event")) THEN
    REWRITE_TAC[TLS_HEVS_CONS_L; tls_server_record_handshake; APPEND; MEM;
                TLS_SERVER_RECORD_EVENT_INJECTIVE;
                TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
    ASM_MESON_TAC[]]);;


let S2N_HSEE_MAP_MEM = prove
 (`!(f:A->B option) (tr:A list) (rs:B list) r.
     MAP f tr = MAP SOME rs /\ MEM r rs ==> ?x. MEM x tr /\ f x = SOME r`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `rs:B list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; MEM; CONS_11; injectivity "option"] THEN
  GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':B list`; `r:B`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let S2N_HSEE_HELLO_EV_NOT_CERT = prove
 (`!x. ~(tls_server_hello_event x = SOME SendCertificate)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_hello_event; option_DISTINCT] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `a:tls_server_hello` (cases "tls_server_hello")) THEN
  REWRITE_TAC[tls_server_hello_event] THEN COND_CASES_TAC THEN
  REWRITE_TAC[injectivity "option"; TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HSEE_EE_EV_NOT_CERT = prove
 (`!x. ~(tls_server_ee_event x = SOME SendCertificate)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_ee_event; option_DISTINCT;
              injectivity "option"; TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HSEE_CERT_EV_NOT_CERT = prove
 (`!x. ~(tls_server_certificate_event x = SOME SendCertificate)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM;
              tls_server_certificate_event; option_DISTINCT;
              injectivity "option"; TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HSEE_HS_EVENT_CERT = prove
 (`!recv x. tls_server_handshake_event recv x = SOME SendCertificate
            ==> ~recv /\ ?body. x = SOME (tls_msg_certificate,body)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[tls_server_handshake_event; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`t:byte`; `body:byte list`] THEN
  ASM_CASES_TAC `recv:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[S2N_HSEE_HELLO_EV_NOT_CERT; S2N_HSEE_EE_EV_NOT_CERT;
                  S2N_HSEE_CERT_EV_NOT_CERT; option_DISTINCT;
                  injectivity "option"; TLS_SERVER_EVENT_DISTINCT] THEN
  TRY(MESON_TAC[]));;

let S2N_HSEE_EVENT_CERT = prove
 (`!x. tls_ev_event x = SOME (HandshakeEvent SendCertificate)
       ==> ?m. x = EvMsg F m /\ ~(m = []) /\ HD m = tls_msg_certificate`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[tls_ev_event; tls_server_event_of] THEN
    MP_TAC(SPECL [`a0:bool`; `tls_decode tls_get_handshake a1`]
                 S2N_HSEE_HS_EVENT_CERT) THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC)
      (ISPEC `tls_server_handshake_event a0
                (tls_decode tls_get_handshake a1)` (cases "option")) THEN
    ASM_REWRITE_TAC[tls_opt_map; option_DISTINCT; injectivity "option";
                    TLS_SERVER_RECORD_EVENT_INJECTIVE] THEN
    DISCH_THEN(fun imp -> DISCH_THEN(fun eq ->
      STRIP_ASSUME_TAC(MP imp eq))) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HS_DEC] o
      check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `tls_decode tls_get_handshake a1`)) THEN
    EXISTS_TAC `a1:byte list` THEN
    ASM_REWRITE_TAC[injectivity "tls_ev"; tls_handshake; NOT_CONS_NIL; HD];
    BOOL_CASES_TAC `a:bool` THEN
    REWRITE_TAC[tls_ev_event; injectivity "option";
                TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

let hsee_cv_e0 =
 `EvMsg F (tls_handshake (tls_msg_certificate_verify,
             tls_certificate_verify (word 0:int16,[]:byte list)))`;;

let S2N_HSEE_CV_HAS_CERT_EV = prove
 (`!tr. tls_srv_next_event tr (HandshakeEvent SendCertificateVerify)
        ==> ?x. MEM x tr /\
                tls_ev_event x = SOME (HandshakeEvent SendCertificate)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC hsee_cv_e0 o
                REWRITE_RULE[tls_srv_next_event]) THEN
  REWRITE_TAC[S2N_HSEE_CV_E0; tls_srv_order] THEN
  DISCH_THEN(X_CHOOSE_THEN `st':tls_server_state`
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && has_const_named "MAP" (lhs(concl th)) &&
    has_const_named "APPEND" (lhs(concl th)))) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; hsee_cv_e0;
                 `rs:tls_server_record_event list`;
                 `HandshakeEvent SendCertificateVerify`] TLS_MAP_SNOC) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN ASM_REWRITE_TAC[S2N_HSEE_CV_E0] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `rs:tls_server_record_event list`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_server_run" (concl th))) THEN
  REWRITE_TAC[TLS_HEVS_APPEND; TLS_HEVS_CONS_L; tls_server_record_handshake;
              APPEND; TLS_SERVER_RUN_APPEND; TLS_SERVER_RUN_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:tls_server_state` (CONJUNCTS_THEN2
    ASSUME_TAC (X_CHOOSE_THEN `s2:tls_server_state` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`s1:tls_server_state`; `s2:tls_server_state`]
               S2N_HSEE_STEP_CV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:bool` (X_CHOOSE_THEN `y:bool` ASSUME_TAC)) THEN
  SUBGOAL_THEN `MEM SendCertificate (tls_server_handshake_events rs1)`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`S_START`; `tls_server_handshake_events rs1`;
                  `s1:tls_server_state`] S2N_HSEE_RUN_H) THEN
    ASM_REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HSEE_MEM_HEVS) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`;
                 `rs1:tls_server_record_event list`;
                 `HandshakeEvent SendCertificate`] S2N_HSEE_MAP_MEM) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_MEM_EV_MSGS = prove
 (`!tr r m. MEM (EvMsg r m) tr ==> MEM m (tls_ev_msgs tr)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_ev_msgs; MEM; injectivity "tls_ev";
              distinctness "tls_ev"] THEN
  ASM_MESON_TAC[]);;

let S2N_HSEE_CV_HAS_CERT = prove
 (`!tr. tls_srv_next_event tr (HandshakeEvent SendCertificateVerify)
        ==> ?m. MEM m (tls_ev_msgs tr) /\ ~(m = []) /\
                HD m = tls_msg_certificate`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_HSEE_CV_HAS_CERT_EV) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:tls_ev` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HSEE_EVENT_CERT) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:byte list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HSEE_MEM_EV_MSGS THEN
  EXISTS_TAC `F` THEN ASM_MESON_TAC[]);;

(* every key of the configuration has the size bound that the environment   *)
(* gives to all keys (s2n_lib_prims)                                         *)

let S2N_HSEE_KSZ_ALL = prove
 (`!(ksz:num->int32) (cs:tls_cert list).
     (!k. val(ksz k) <= 17405)
     ==> ALL (\cert. val(ksz (tls_cert_key cert)) <= 17405) cs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;
