(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Helpers of the lift of s2n_encrypted_extensions_send to the repaired      *)
(* contract of the top-level statement (S2N_HSEE_EE_SEND_CONTRACT of         *)
(* s2n_contracts_discharged_hsee.ml).                                        *)
(*                                                                           *)
(* The handler writes the EncryptedExtensions message into handshake.io:     *)
(* the extensions of the list of the connection (server_name and the         *)
(* application protocol, when the ClientHello asked for them and the         *)
(* connection has them to send; the maximum fragment length, the QUIC        *)
(* transport parameters and the early data indication are not sent in the    *)
(* scope of the statement). The lemmas below: the bytes of the connection    *)
(* with the fields that the extension list writes put back are the bytes of  *)
(* the connection; the length of the extensions that can be sent; the        *)
(* extensions that the list writes in the scope; what the RFC side says of   *)
(* that body (it decodes, it is a legal server EncryptedExtensions for the   *)
(* last ClientHello); what the invariant gives that the theorem reads (the   *)
(* application protocol has a 0 byte, no transport parameters, no maximum    *)
(* fragment length, the extension list and its types, the bits of the        *)
(* requests received, the slot of strlen in the GOT, the flags byte of the   *)
(* configuration from the contents of the data segment and of the            *)
(* configuration). Then the instance of the theorem S2N_HSEE_EE_SEND_FLAGS   *)
(* (the committed theorem with the callbacks given by their key-carrying     *)
(* contracts and the flags byte of handshake.io in the outcome) and the      *)
(* tactics of the lift.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_flags_spec.ml";;

let () = ignore(map layout
  ["data_encrypted_extensions"; "data_extension_lists";
   "data_s2n_extension_ianas_to_ids"; "data_s2n_server_server_name_extension";
   "data_s2n_server_max_fragment_length_extension";
   "data_s2n_server_alpn_extension";
   "data_s2n_quic_transport_parameters_extension";
   "data_s2n_server_early_data_indication_extension";
   "s2n_connection__negotiated_mfl_code";
   "s2n_connection__application_protocol_size";
   "s2n_connection__extension_requests_received"]);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection with the fields put back.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ESG_ID = prove
 (`!cc. s2n_esg_conn_gcc13_O2 T cc
          (s2n_extension_send_bytes_gcc13_O2 cc 592 440)
          (word(cc DIV 2 EXP (8 * 1900)):int32)
          (word(cc DIV 2 EXP (8 * 1904)):int32)
          (word(cc DIV 2 EXP (8 * 1908)):byte) = cc`,
  GEN_TAC THEN REWRITE_TAC[s2n_esg_conn_gcc13_O2] THEN
  REWRITE_TAC[ARITH_RULE `s2n_connection__kex_params = 592 /\
                s2n_connection__kex_params_size = 440`] THEN
  REWRITE_TAC[S2N_HSEE_PUT_ID; S2N_HSEE_IO_ID]);;

(* ------------------------------------------------------------------------- *)
(* The room that the extensions need: the length of the application          *)
(* protocol list (a 0-terminated string of the connection) is below 256, so  *)
(* the extensions of the list take at most 279 bytes; the message is below   *)
(* 300 bytes.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_ALPNS_LENGTH_LT = prove
 (`!cc. (?i. i < s2n_connection__application_protocol_size /\
             (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
             MOD 256 = 0)
        ==> s2n_alpns_length_gcc13_O2 cc <
            s2n_connection__application_protocol_size`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[s2n_alpns_length_gcc13_O2] THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\i:num. (cc DIV 2 EXP
                    (8 * (s2n_connection__application_protocol + i)))
                          MOD 256 = 0`; `i:num`] MINIMAL_LE) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LE_REFL]);;

let S2N_HSEE_EES_ROOM = prove
 (`!cc. s2n_alpns_length_gcc13_O2 cc < 256
        ==> s2n_elsg_room_gcc13_O2
              (\j. LENGTH(s2n_ees_d_gcc13_O2 cc [] j)) 5 <= 279`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `5 = SUC 4`; ARITH_RULE `4 = SUC 3`;
              ARITH_RULE `3 = SUC 2`; ARITH_RULE `2 = SUC 1`;
              ARITH_RULE `1 = SUC 0`; s2n_elsg_room_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[s2n_ees_d_gcc13_O2; EL; HD; TL; LENGTH;
              s2n_mfls_tls_max_fragment_length;
              s2n_alpns_tls_protocol_name_list; LENGTH_TLS_VECTOR;
              TLS_LIST_CLAUSES; APPEND_NIL; s2n_alpns_protocol_gcc13_O2;
              LENGTH_BYTELIST_OF_NUM] THEN
  ASM_ARITH_TAC);;

let S2N_HSEE_EES_ALPN_LEN = prove
 (`!cc. s2n_alpns_length_gcc13_O2 cc < 256
        ==> LENGTH (s2n_ees_d_gcc13_O2 cc [] 2) <= 258`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_ees_d_gcc13_O2; ARITH_RULE `2 = SUC 1`;
              ARITH_RULE `1 = SUC 0`;
              EL; HD; TL; s2n_alpns_tls_protocol_name_list;
              LENGTH_TLS_VECTOR; TLS_LIST_CLAUSES; APPEND_NIL;
              s2n_alpns_protocol_gcc13_O2; LENGTH_BYTELIST_OF_NUM] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The static data of the image that the theorem reads: the five extension   *)
(* types are supported, their objects, should-send and send callbacks are    *)
(* not NULL; the slots of the table of extension lists, of the array of the  *)
(* types and of the objects, and of the GOT of memset, from the relocations. *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_EES_STATIC = prove
 (`!pc j. pc + 1221912 <= 2 EXP 64 /\ j < 5
          ==> MEM (EL j [word 0; word 1; word 16; word 57; word 42])
                  s2n_supported_extensions_gcc13_O2 /\
              ~(word(pc + EL j [1029016; 1028896; 1028696; 1018560;
                                1018600]):int64 = word 0) /\
              ~(s2n_ees_should_send_gcc13_O2 pc j = word 0) /\
              ~(s2n_ees_send_gcc13_O2 pc j = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_ees_should_send_gcc13_O2; s2n_ees_send_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM] THEN
         CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
         MATCH_MP_TAC S2N_HSEE_WORD_NZ THEN CONJ_TAC THENL
          [ARITH_TAC; ASM_ARITH_TAC]]);;

let hsee_slot_offsets =
  [0x100178; 0xfb070; 0xfb078; 0xfb080; 0xfb088; 0xfb090;
   0xfb3a0; 0xfb3b0; 0xfb328; 0xfb338; 0xfb260; 0xfb270; 0xf8ac8; 0xf8ad8;
   0xf8af0; 0xf8b00; 0xffdd0];;

let S2N_HSEE_ENV_SLOTS = prove
 (`!pc imp hs12 sm12 s.
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1048888 + 16 * 4 + 0))) s =
         word(pc + 1028208) /\
         read (memory :> bytes64(word(pc + 1048016))) s = imp "memset" /\
         (!j. j < 5
              ==> read (memory :> bytes64
                    (word_add (word(pc + 1028208)) (word(8 * j)))) s =
                  word(pc + EL j [1029016; 1028896; 1028696; 1018560;
                                  1018600]) /\
                  read (memory :> bytes64
                    (word_add (word(pc + EL j [1029016; 1028896; 1028696;
                                               1018560; 1018600]))
                              (word 8))) s = s2n_ees_send_gcc13_O2 pc j /\
                  read (memory :> bytes64
                    (word_add (word(pc + EL j [1029016; 1028896; 1028696;
                                               1018560; 1018600]))
                              (word 24))) s =
                  s2n_ees_should_send_gcc13_O2 pc j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (map (REWRITE_RULE[GSYM WORD_ADD])
         (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at hsee_slot_offsets) th)))
    else NO_TAC) THEN
  REWRITE_TAC[s2n_ees_send_gcc13_O2; s2n_ees_should_send_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[S2N_HSEE_WORD_OFF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* What the invariant gives that the theorem asks. The application protocol  *)
(* of the connection has a 0 byte, the size of the QUIC transport parameters *)
(* and the maximum fragment length code are 0 (s2n_cfg_ok); the count of    *)
(* the extension list of EncryptedExtensions and the fields of its five      *)
(* types (s2n_lib_static of the environment); the bits of the requests       *)
(* received are extensions of the last ClientHello (s2n_int_ch); the slot of *)
(* strlen and the flags byte of the configuration from the contents that     *)
(* the data segment of the library and the configuration have.               *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_READ_BYTELIST = prove
 (`!(a:int64) n (s:armstate).
     read (memory :> bytelist(a,n)) s =
     bytelist_of_num n (read (memory :> bytes(a,n)) s)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; read; through]);;

let S2N_HSEE_BYTE_ZERO = prove
 (`!x. word 0:byte = word(x MOD 256) <=> x MOD 256 = 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8; VAL_WORD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  CONV_TAC(LAND_CONV SYM_CONV) THEN REWRITE_TAC[]);;

let S2N_HSEE_BYTELIST_NUL = prove
 (`!n x. MEM (word 0:byte) (bytelist_of_num n x) <=>
         ?i. i < n /\ (x DIV 2 EXP (8 * i)) MOD 256 = 0`,
  INDUCT_TAC THENL
   [REWRITE_TAC[bytelist_of_num; MEM; LT]; ALL_TAC] THEN
  GEN_TAC THEN
  REWRITE_TAC[bytelist_of_num; MEM; S2N_HSEE_BYTE_ZERO] THEN
  ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THENL
     [EXISTS_TAC `0` THEN
      ASM_REWRITE_TAC[LT_0; ARITH_RULE `8 * 0 = 0`; EXP; DIV_1];
      EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[LT_SUC] THEN
      REWRITE_TAC[ARITH_RULE `8 * SUC i = 8 + 8 * i`; EXP_ADD;
                  GSYM DIV_DIV] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k:num` ASSUME_TAC)
      (SPEC `i:num` num_CASES) THENL
     [DISJ1_TAC THEN
      UNDISCH_TAC `(x DIV 2 EXP (8 * i)) MOD 256 = 0` THEN
      ASM_REWRITE_TAC[ARITH_RULE `8 * 0 = 0`; EXP; DIV_1];
      DISJ2_TAC THEN EXISTS_TAC `k:num` THEN
      UNDISCH_TAC `i < SUC n` THEN
      UNDISCH_TAC `(x DIV 2 EXP (8 * i)) MOD 256 = 0` THEN
      ASM_REWRITE_TAC[LT_SUC; ARITH_RULE `8 * SUC k = 8 + 8 * k`; EXP_ADD;
                      GSYM DIV_DIV] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      DISCH_THEN(fun a -> DISCH_THEN(fun b -> ASM_REWRITE_TAC[a;b]))]]);;

let S2N_HSEE_NUL_SLICE = prove
 (`!(x:num) k m i. i < m
     ==> (((x DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)) DIV 2 EXP (8 * i))
         MOD 256 = (x DIV 2 EXP (8 * (k + i))) MOD 256`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP (8 * m) = 2 EXP (8 * i) * 2 EXP (8 * (m - i))`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD] THEN
  SUBGOAL_THEN `MIN (8 * (m - i)) 8 = 8` ASSUME_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`(x DIV 2 EXP (8 * k)) DIV 2 EXP (8 * i)`; `2`;
                `8 * (m - i)`; `8`] MOD_MOD_EXP_MIN) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; LEFT_ADD_DISTRIB] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_HSEE_MEM_NUL = prove
 (`!(conn:int64) n cc k m (s:armstate).
     read (memory :> bytes(conn,n)) s = cc /\ k + m <= n /\
     MEM (word 0:byte)
         (read (memory :> bytelist(word_add conn (word k),m)) s)
     ==> ?i. i < m /\ (cc DIV 2 EXP (8 * (k + i))) MOD 256 = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `n:num`; `cc:num`; `k:num`; `m:num`;
                `s:armstate`] S2N_HSEE_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> hsl_is_app "MEM" th)) THEN
  ASM_REWRITE_TAC[S2N_HSEE_READ_BYTELIST; S2N_HSEE_BYTELIST_NUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    let sl = MP (SPECL [`cc:num`; `k:num`; `m:num`; `i:num`]
                       S2N_HSEE_NUL_SLICE) th in
    REWRITE_TAC[GSYM sl] THEN FIRST_ASSUM ACCEPT_TAC));;

let S2N_HSEE_APP_NUL = prove
 (`!(conn:int64) cc (s:armstate).
     read (memory :> bytes(conn,4280)) s = cc /\
     MEM (word 0:byte) (read (memory :> bytelist
       (word_add conn (word s2n_connection__application_protocol),
        s2n_connection__application_protocol_size)) s)
     ==> ?i. i < s2n_connection__application_protocol_size /\
             (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
             MOD 256 = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`conn:int64`; `4280`; `cc:num`;
                      `s2n_connection__application_protocol:num`;
                      `s2n_connection__application_protocol_size:num`;
                      `s:armstate`] S2N_HSEE_MEM_NUL) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSEE_EE_CFG = prove
 (`!pc (conn:int64) cc (s:armstate).
     s2n_cfg_ok pc conn s /\ read (memory :> bytes(conn,4280)) s = cc
     ==> (?i. i < s2n_connection__application_protocol_size /\
              (cc DIV 2 EXP
                (8 * (s2n_connection__application_protocol + i))) MOD 256 =
              0) /\
         val(s2n_qtps_size_gcc13_O2 cc) = 0 /\
         word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code)):byte =
         word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `cc:num`; `s:armstate`]
                 S2N_HSEE_APP_NUL) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_qtps_size_gcc13_O2] THEN
    MP_TAC(SPECL [`conn:int64`; `4280`; `cc:num`;
                  `s2n_connection__our_quic_transport_parameters__size:num`;
                  `s:armstate`] S2N_HSEE_READ_BYTES32) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th; VAL_WORD_0]);
    MP_TAC(SPECL [`conn:int64`; `4280`; `cc:num`;
                  `s2n_connection__negotiated_mfl_code:num`; `s:armstate`]
           S2N_HSEE_READ_BYTES8) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let S2N_HSEE_EE_STATIC = prove
 (`!pc imp hs12 sm12 s.
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes8
           (word(pc + 1048888 + 16 * 4 + 8))) s = word 5 /\
         (!j. j < 5
              ==> read (memory :> bytes16
                    (word(pc + EL j [1029016; 1028896; 1028696; 1018560;
                                     1018600]))) s =
                  EL j [word 0; word 1; word 16; word 57; word 42] /\
                  read (memory :> bytes8
                    (word_add (word(pc + EL j [1029016; 1028896; 1028696;
                                               1018560; 1018600]))
                              (word 2))) s =
                  EL j [word 1; word 1; word 1; word 0; word 1] /\
                  read (memory :> bytes16
                    (word_add (word(pc + EL j [1029016; 1028896; 1028696;
                                               1018560; 1018600]))
                              (word 4))) s =
                  EL j [word 0; word 0; word 0; word 34; word 0])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env; s2n_lib_static] THEN
  STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[S2N_HSEE_WORD_OFF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_MSG_CH = prove
 (`!(m:byte list) ch. tls_msg_ch m = SOME ch
       ==> ~(m = []) /\ HD m = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_msg_ch] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)
   (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_msg_ch_aux; option_DISTINCT];
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `x:byte#byte list`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_msg_ch_aux] THEN
    COND_CASES_TAC THENL
     [DISCH_THEN(K ALL_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try concl th = `tls_decode tls_get_handshake m = SOME (u:byte,body:byte
          list)`
        with Failure _ -> false)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP TLS_DEC_HD) THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `m:byte list`
        then SUBST_ALL_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[tls_handshake; HD; NOT_CONS_NIL];
      REWRITE_TAC[option_DISTINCT]]]);;

let S2N_HSEE_MS_CH_FILTER = prove
 (`!ms (ch:tls_client_hello). tls_ms_ch ms = SOME ch
     ==> ~(FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello)
                  ms = [])`,
  REWRITE_TAC[tls_ms_ch] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[tls_last_dec; option_DISTINCT] THEN
  X_GEN_TAC `ch:tls_client_hello` THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:tls_client_hello` ASSUME_TAC)
   (ISPEC `tls_last_dec tls_msg_ch (t:(byte list)list)` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_orelse] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h:byte list`; `ch:tls_client_hello`] S2N_HSEE_MSG_CH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[FILTER; NOT_CONS_NIL];
    ASM_REWRITE_TAC[tls_orelse] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:tls_client_hello`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[FILTER] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL]]);;

let S2N_HSEE_EE_REQ = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list) cc
    (s:armstate) (ch:tls_client_hello).
     s2n_int_ch conn live h ms s /\ tls_ms_ch ms = SOME ch /\
     read (memory :> bytes (word_add conn (word 83),3)) s =
     s2n_extension_send_bytes_gcc13_O2 cc 83 3
     ==> (ODD(s2n_extension_send_bytes_gcc13_O2 cc 83 3 DIV
              2 EXP s2n_extension_id_gcc13_O2 (word 0))
          ==> ~(tls_ch_ext ch (word 0) = NONE)) /\
         (ODD(s2n_extension_send_bytes_gcc13_O2 cc 83 3 DIV
              2 EXP s2n_extension_id_gcc13_O2 (word 16))
          ==> ~(tls_ch_ext ch (word 16) = NONE))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> hsl_is_app "s2n_int_ch" th)) THEN
  REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`ms:(byte list)list`; `ch:tls_client_hello`]
    S2N_HSEE_MS_CH_FILTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(find (fun t -> has_const_named "tls_opt_all" (concl t))
                (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[tls_opt_all]);;

(* the slot of strlen in the GOT is that of the relocations, in every state  *)
(* in which the data segment of the library has the contents dv              *)

let S2N_HSEE_ENV_STRLEN = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_strlen))) s = imp "strlen"`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (map (REWRITE_RULE[GSYM WORD_ADD])
         (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [layout "got_strlen"]) th)))
    else NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[WORD_ADD] THEN
  REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSEE_GOT_STRLEN = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (dv:num)
    (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s /\
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s = dv
     ==> !s'. read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                   s' = dv
              ==> read (memory :> bytes64(word(pc + got_strlen))) s' =
                  imp "strlen"`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s':armstate` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if hsl_is_app "s2n_srv_env" th then
    ASSUME_TAC(MATCH_MP S2N_HSEE_ENV_STRLEN th) else NO_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `imp "strlen":int64`)) THEN
  SUBGOAL_THEN `word(pc + got_strlen):int64 =
                word_add (word(pc + libs2n_data))
                         (word(got_strlen - libs2n_data))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
                `dv:num`; `(got_strlen:num) - libs2n_data`; `s':armstate`]
         S2N_HSEE_READ_BYTES64) THEN
  MP_TAC(SPECL [`word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
                `dv:num`; `(got_strlen:num) - libs2n_data`; `s:armstate`]
         S2N_HSEE_READ_BYTES64) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* the first byte of the configuration is the same in the states with the    *)
(* same contents of the region                                              *)

let S2N_HSEE_CFG_BYTE = prove
 (`!(a:int64) n (xv:num) (s:armstate) (s':armstate).
     1 <= n /\ read (memory :> bytes(a,n)) s = xv /\
     read (memory :> bytes(a,n)) s' = xv
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `xv:num`; `0`; `s:armstate`]
         S2N_HSEE_READ_BYTES8) THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `xv:num`; `0`; `s':armstate`]
         S2N_HSEE_READ_BYTES8) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ARITH_RULE `0 + 1 <= n <=> 1 <= n`] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* bits 0 and 1 of the flags byte are kept by the clearing of bit 2 *)

let S2N_HSEE_FLAGS_251 = prove
 (`!fl:byte. (bit 0 (word_and fl (word 251)) <=> bit 0 fl) /\
             (bit 1 (word_and fl (word 251)) <=> bit 1 fl)`,
  GEN_TAC THEN BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* The RFC side: the message that the handler writes, EncryptedExtensions    *)
(* with the extensions es, decodes, is the event SendEncryptedExtensions of  *)
(* the server (with the early data indication not sent), and it is legal for *)
(* the last ClientHello when es is made of an empty server_name (when the    *)
(* ClientHello has that extension) and the application protocol list (when   *)
(* the ClientHello has the ALPN extension).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_EE_DEC = prove
 (`!es. tls_encrypted_extensions_wf es
        ==> tls_decode tls_get_encrypted_extensions
              (tls_encrypted_extensions es) = SOME es`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_ENCRYPTED_EXTENSIONS) THEN
  DISCH_THEN(MP_TAC o
    SPECL [`tls_encrypted_extensions es`; `es:tls_exts`]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_EE_EVENT = prove
 (`!es. tls_encrypted_extensions_wf es /\
        tls_handshake_wf (tls_msg_encrypted_extensions,
                          tls_encrypted_extensions es)
        ==> tls_ev_event
              (EvMsg F (tls_handshake (tls_msg_encrypted_extensions,
                                       tls_encrypted_extensions es))) =
            SOME (HandshakeEvent
                   (SendEncryptedExtensions
                     (MEM tls_ext_early_data (MAP FST es))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ev_event; tls_server_event_of] THEN
  ASM_SIMP_TAC[S2N_HSEE_HS_DEC] THEN
  REWRITE_TAC[tls_server_handshake_event] THEN
  REWRITE_TAC[tls_msg_server_hello; tls_msg_encrypted_extensions] THEN
  REWRITE_TAC hsee_msg_neq THEN
  REWRITE_TAC[REWRITE_RULE[tls_msg_encrypted_extensions] S2N_HSEE_EE_DEC] THEN
  ASM_SIMP_TAC[REWRITE_RULE[tls_msg_encrypted_extensions] S2N_HSEE_EE_DEC;
               tls_server_ee_event; tls_opt_map]);;

let S2N_HSEE_EE_OK = prove
 (`!P cfg ss ms es.
     tls_encrypted_extensions_wf es /\
     tls_handshake_wf (tls_msg_encrypted_extensions,
                       tls_encrypted_extensions es) /\
     tls_srv_ee_ok cfg ms es
     ==> tls_srv_ok P cfg ss ms F
           (tls_handshake (tls_msg_encrypted_extensions,
                           tls_encrypted_extensions es))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_srv_ok] THEN
  ASM_SIMP_TAC[S2N_HSEE_HS_DEC] THEN
  REWRITE_TAC[tls_opt_all] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[] THEN
  REWRITE_TAC[tls_msg_server_hello; tls_msg_encrypted_extensions] THEN
  REWRITE_TAC hsee_msg_neq THEN
  ASM_SIMP_TAC[REWRITE_RULE[tls_msg_encrypted_extensions] S2N_HSEE_EE_DEC;
               tls_opt_all]);;

let S2N_HSEE_EE_E0 = prove
 (`tls_ev_event (EvMsg F (tls_handshake (tls_msg_encrypted_extensions,
                                         tls_encrypted_extensions []))) =
   SOME (HandshakeEvent (SendEncryptedExtensions F))`,
  MP_TAC(SPEC `[]:tls_exts` S2N_HSEE_EE_EVENT) THEN
  REWRITE_TAC[MAP; MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[tls_encrypted_extensions_wf; tls_extensions_wf; ALL;
              tls_encrypted_extensions; tls_extensions; TLS_LIST_CLAUSES;
              tls_handshake_wf; tls_bounded; LENGTH_TLS_VECTOR; LENGTH] THEN
  ARITH_TAC);;

let S2N_HSEE_EE_NONHELLO = prove
 (`!es. tls_nonhello_msg (tls_handshake (tls_msg_encrypted_extensions,
                                         tls_encrypted_extensions es))`,
  GEN_TAC THEN
  REWRITE_TAC[tls_nonhello_msg; tls_handshake; NOT_CONS_NIL; HD] THEN
  REWRITE_TAC[tls_msg_encrypted_extensions; tls_msg_client_hello;
              tls_msg_server_hello] THEN
  REWRITE_TAC hsee_msg_neq);;

let S2N_HSEE_EE_NOTCERT = prove
 (`!es. ~(HD (tls_handshake (tls_msg_encrypted_extensions,
                             tls_encrypted_extensions es)) =
          tls_msg_certificate)`,
  GEN_TAC THEN REWRITE_TAC[tls_handshake; HD] THEN
  REWRITE_TAC[tls_msg_encrypted_extensions; tls_msg_certificate] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let hsee_i16_neq =
  let ns = [0; 1; 16; 42; 57] in
  let eq a b = mk_eq(mk_comb(`word:num->int16`,mk_small_numeral a),
                     mk_comb(`word:num->int16`,mk_small_numeral b)) in
  itlist (fun a acc -> itlist (fun b acc2 ->
    if a = b then acc2 else
    (EQF_INTRO(EQF_ELIM(WORD_REDUCE_CONV(eq a b)))) :: acc2) ns acc) ns [];;

let S2N_HSEE_EE_LEGAL = prove
 (`!cfg ms ch (s0:bool) (s2:bool) (alpn:byte list) es.
     tls_ms_ch ms = SOME ch /\
     (s0 ==> ~(tls_ch_ext ch (word 0) = NONE)) /\
     (s2 ==> ~(tls_ch_ext ch (word 16) = NONE)) /\
     LENGTH alpn <= 300 /\
     es = APPEND (if s0 then [(word 0:int16,[]:byte list)] else [])
                 (if s2 then [(word 16:int16,alpn)] else [])
     ==> tls_encrypted_extensions_wf es /\
         tls_handshake_wf (tls_msg_encrypted_extensions,
                           tls_encrypted_extensions es) /\
         tls_srv_ee_ok cfg ms es /\
         ~MEM tls_ext_early_data (MAP FST es)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s0:bool` THEN ASM_CASES_TAC `s2:bool` THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o EQT_INTRO o
        check (fun th -> concl th = `s0:bool`))) THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o EQT_INTRO o
        check (fun th -> concl th = `s2:bool`))) THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o EQF_INTRO o
        check (fun th -> concl th = `~s0`))) THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o EQF_INTRO o
        check (fun th -> concl th = `~s2`))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhand(concl th) = `es:tls_exts`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  ASM_REWRITE_TAC[APPEND; APPEND_NIL] THEN
  REWRITE_TAC[tls_srv_ee_ok; tls_encrypted_extensions_wf;
              tls_extensions_wf; tls_handshake_wf; tls_encrypted_extensions;
              tls_extensions; tls_bounded; ALL; tls_extension_wf; MAP; FST;
              tls_distinct; PAIRWISE; MEM; tls_list; ITLIST; tls_extension;
              LENGTH_APPEND; LENGTH_TLS_VECTOR; tls_u16; LENGTH_TLS_UINT;
              LENGTH; tls_ee_ext_ok; tls_ext_server_name;
              tls_ext_application_layer_protocol_negotiation;
              tls_ext_early_data] THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  REWRITE_TAC hsee_i16_neq THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC]);;

let S2N_HSEE_EE_L_BOUND = prove
 (`!(s0:bool) (s2:bool) (alpn:byte list) es.
     LENGTH alpn <= 258 /\
     es = APPEND (if s0 then [(word 0:int16,[]:byte list)] else [])
                 (if s2 then [(word 16:int16,alpn)] else [])
     ==> LENGTH (tls_extensions es) <= 268`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s0:bool` THEN ASM_CASES_TAC `s2:bool` THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o EQT_INTRO o
        check (fun th -> concl th = `s0:bool`))) THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o EQT_INTRO o
        check (fun th -> concl th = `s2:bool`))) THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o EQF_INTRO o
        check (fun th -> concl th = `~s0`))) THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o EQF_INTRO o
        check (fun th -> concl th = `~s2`))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhand(concl th) = `es:tls_exts`)) THEN
  REWRITE_TAC[APPEND; APPEND_NIL; tls_extensions; LENGTH_TLS_VECTOR;
              tls_list; MAP; ITLIST; tls_extension; LENGTH_APPEND; tls_u16;
              LENGTH_TLS_UINT; LENGTH] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The extensions that the list writes in the scope: the five types, with    *)
(* the maximum fragment length, QUIC and early data not sent, are the        *)
(* server_name (empty body) and the application protocol, each when the      *)
(* ClientHello asked for it (the bit of the requests received) and the       *)
(* connection has it to send.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HSEE_EXTS5 = prove
 (`!(iana:num->int16) (resp:num->byte) (minv:num->int16) (b:num->bool)
    (d:num->byte list) (av:byte) (rcv:num).
    s2n_els_exts_gcc13_O2 iana resp minv b d av rcv 5 =
    APPEND (APPEND (APPEND (APPEND (APPEND []
      (if s2n_els_sent_gcc13_O2 (iana 0) (resp 0) (minv 0) (b 0) av rcv
       then [iana 0,d 0] else []))
      (if s2n_els_sent_gcc13_O2 (iana 1) (resp 1) (minv 1) (b 1) av rcv
       then [iana 1,d 1] else []))
      (if s2n_els_sent_gcc13_O2 (iana 2) (resp 2) (minv 2) (b 2) av rcv
       then [iana 2,d 2] else []))
      (if s2n_els_sent_gcc13_O2 (iana 3) (resp 3) (minv 3) (b 3) av rcv
       then [iana 3,d 3] else []))
      (if s2n_els_sent_gcc13_O2 (iana 4) (resp 4) (minv 4) (b 4) av rcv
       then [iana 4,d 4] else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `5 = SUC 4`; ARITH_RULE `4 = SUC 3`;
              ARITH_RULE `3 = SUC 2`; ARITH_RULE `2 = SUC 1`;
              ARITH_RULE `1 = SUC 0`; s2n_els_exts_gcc13_O2]);;

let hsee_word_facts =
  [WORD_REDUCE_CONV `bit 0 (word 1:byte)`;
   WORD_REDUCE_CONV `bit 0 (word 0:byte)`;
   WORD_REDUCE_CONV `val (word 34:byte)`;
   WORD_REDUCE_CONV `val (word 0:int16)`;
   WORD_REDUCE_CONV `val (word 34:int16)`];;

let S2N_HSEE_EES_SHAPE = prove
 (`!cc fflags (d:num->byte list) rcv.
     ~(s2n_ees_b_gcc13_O2 cc fflags 1) /\
     ~(s2n_ees_b_gcc13_O2 cc fflags 3) /\
     ~(s2n_ees_b_gcc13_O2 cc fflags 4)
     ==> s2n_els_exts_gcc13_O2
           (\j. EL j [word 0; word 1; word 16; word 57; word 42])
           (\j. EL j [word 1; word 1; word 1; word 0; word 1])
           (\j. EL j [word 0; word 0; word 0; word 34; word 0])
           (s2n_ees_b_gcc13_O2 cc fflags) d (word 34) rcv 5 =
         APPEND
          (if ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 0)) /\
              s2n_ees_b_gcc13_O2 cc fflags 0
           then [(word 0:int16,d 0)] else [])
          (if ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 16)) /\
              s2n_ees_b_gcc13_O2 cc fflags 2
           then [(word 16:int16,d 2)] else [])`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_HSEE_EXTS5; s2n_els_sent_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC hsee_word_facts THEN
  ASM_REWRITE_TAC[APPEND; APPEND_NIL; ARITH_RULE `~(34 < 0)`;
                  ARITH_RULE `~(34 < 34)`; IMP_CLAUSES; NOT_CLAUSES;
                  CONJ_ACI]);;

let S2N_HSEE_EES_D_FACTS = prove
 (`!cc fflags rcv (d:num->byte list).
     (!j. j < 5 /\
          s2n_els_sent_gcc13_O2
           (EL j [word 0; word 1; word 16; word 57; word 42])
           (EL j [word 1; word 1; word 1; word 0; word 1])
           (EL j [word 0; word 0; word 0; word 34; word 0])
           (s2n_ees_b_gcc13_O2 cc fflags j) (word 34) rcv
          ==> d j = s2n_ees_d_gcc13_O2 cc [] j /\
              LENGTH (d j) = LENGTH (s2n_ees_d_gcc13_O2 cc [] j))
     ==> (ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 0)) /\
          s2n_ees_b_gcc13_O2 cc fflags 0
          ==> d 0 = []) /\
         (ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 16)) /\
          s2n_ees_b_gcc13_O2 cc fflags 2
          ==> d 2 = s2n_ees_d_gcc13_O2 cc [] 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[s2n_els_sent_gcc13_O2; s2n_ees_d_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    REWRITE_TAC hsee_word_facts THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < 5`; ARITH_RULE `~(34 < 0)`] THEN
    REWRITE_TAC[] THEN STRIP_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN
    REWRITE_TAC[s2n_els_sent_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    REWRITE_TAC hsee_word_facts THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 < 5`; ARITH_RULE `~(34 < 0)`] THEN
    REWRITE_TAC[] THEN STRIP_TAC]);;

let S2N_HSEE_EES_SHAPE2 = prove
 (`!cc fflags rcv (d:num->byte list).
     ~(s2n_ees_b_gcc13_O2 cc fflags 1) /\
     ~(s2n_ees_b_gcc13_O2 cc fflags 3) /\
     ~(s2n_ees_b_gcc13_O2 cc fflags 4) /\
     (!j. j < 5 /\
          s2n_els_sent_gcc13_O2
           (EL j [word 0; word 1; word 16; word 57; word 42])
           (EL j [word 1; word 1; word 1; word 0; word 1])
           (EL j [word 0; word 0; word 0; word 34; word 0])
           (s2n_ees_b_gcc13_O2 cc fflags j) (word 34) rcv
          ==> d j = s2n_ees_d_gcc13_O2 cc [] j /\
              LENGTH (d j) = LENGTH (s2n_ees_d_gcc13_O2 cc [] j))
     ==> s2n_els_exts_gcc13_O2
           (\j. EL j [word 0; word 1; word 16; word 57; word 42])
           (\j. EL j [word 1; word 1; word 1; word 0; word 1])
           (\j. EL j [word 0; word 0; word 0; word 34; word 0])
           (s2n_ees_b_gcc13_O2 cc fflags) d (word 34) rcv 5 =
         APPEND
          (if ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 0)) /\
              s2n_ees_b_gcc13_O2 cc fflags 0
           then [(word 0:int16,[]:byte list)] else [])
          (if ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 16)) /\
              s2n_ees_b_gcc13_O2 cc fflags 2
           then [(word 16:int16,s2n_ees_d_gcc13_O2 cc [] 2)] else [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`cc:num`; `fflags:byte`; `d:num->byte list`; `rcv:num`]
          S2N_HSEE_EES_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`cc:num`; `fflags:byte`; `rcv:num`; `d:num->byte list`]
          S2N_HSEE_EES_D_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "H0") (LABEL_TAC "H2")) THEN
  ASM_CASES_TAC `ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 0)) /\
                 s2n_ees_b_gcc13_O2 cc fflags 0` THENL
   [USE_THEN "H0" (fun h0 -> ASSUME_TAC(MP h0 (ASSUME(lhand(concl h0))))) THEN
    ASM_CASES_TAC `ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 16)) /\
                   s2n_ees_b_gcc13_O2 cc fflags 2` THENL
     [USE_THEN "H2" (fun h2 ->
        ASSUME_TAC(MP h2 (ASSUME(lhand(concl h2))))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ASM_CASES_TAC `ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 16)) /\
                   s2n_ees_b_gcc13_O2 cc fflags 2` THENL
     [USE_THEN "H2" (fun h2 ->
        ASSUME_TAC(MP h2 (ASSUME(lhand(concl h2))))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of the handler, for the contract: the allocator model has no  *)
(* blocks (the handler allocates nothing: AWS-LC's region is (tlsb,0)), the  *)
(* five types of the extension list, the callbacks, and the kex_params kept  *)
(* (the predicate of the kex_params is "they are the bytes of the entry      *)
(* state").                                                                  *)
(* ------------------------------------------------------------------------- *)

let hsee_ee_inst =
  CONV_RULE(DEPTH_CONV BETA_CONV)
  (SPECL
   [`conn:int64`; `5`; `word(pc + data_encrypted_extensions):int64`;
    `\j:num. word(pc +
        EL j [data_s2n_server_server_name_extension;
              data_s2n_server_max_fragment_length_extension;
              data_s2n_server_alpn_extension;
              data_s2n_quic_transport_parameters_extension;
              data_s2n_server_early_data_indication_extension]):int64`;
    `\j:num. EL j [word 0; word 1; word 16; word 57; word 42]:int16`;
    `\j:num. EL j [word 1; word 1; word 1; word 0; word 1]:byte`;
    `\j:num. EL j [word 0; word 0; word 0; word 34; word 0]:int16`;
    `s2n_ees_send_gcc13_O2 pc`; `s2n_ees_should_send_gcc13_O2 pc`;
    `s2n_ees_b_gcc13_O2 cc fflags`;
    `\(j:num) (x:num). x = s2n_extension_send_bytes_gcc13_O2 cc
        s2n_connection__kex_params s2n_connection__kex_params_size`;
    `\j:num. LENGTH(s2n_ees_d_gcc13_O2 cc [] j)`;
    `\(j:num) (d:byte list). d = s2n_ees_d_gcc13_O2 cc [] j`;
    `cc:num`;
    `s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__kex_params
        s2n_connection__kex_params_size`;
    `word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)):byte`;
    `s2n_extension_send_bytes_gcc13_O2 cc
        s2n_connection__extension_requests_received 3`;
    `s2n_extension_send_bytes_gcc13_O2 cc
        s2n_connection__extension_requests_sent 3`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `h:H`; `[]:(int64#num)list`; `\b:int64#num. 0`;
    `pc:num`; `ra:int64`; `sp:int64`;
    `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
    `imp "memset":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `word(cc DIV 2 EXP (8 * s2n_connection__config)):int64`;
    `s2n_config_size:num`; `xvc:num`; `dv:num`; `tlsb:int64`; `0`; `0`;
    `[]:(int64#num)list`; `1`;
    `\(h:H) (s:armstate). T`; `\(h:H). []:(int64#num)list`;
    `\(h:H) (n:num). (word 0:int64,h)`; `\(h:H) (p:int64). h`]
   S2N_HSEE_EE_SEND_FLAGS);;

(* the objects of the five extension types and the array of them, inside the *)
(* data of the library                                                       *)

let hsee_obj_facts =
  map (fun c -> subst [mk_small_numeral c,`c:num`]
         `contained (word(pc + c):int64,40) (word(pc + 1016080),205832)`)
   [1029016; 1028896; 1028696; 1018560; 1018600; 1028208];;

(* ------------------------------------------------------------------------- *)
(* The foot at the entry state: the blindness and the gap in pieces; the     *)
(* gap facts in the forms that the theorem uses, with the ghosts.            *)
(* ------------------------------------------------------------------------- *)

let HSEE_EE_FOOT_TAC =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_hsee_ee_foot" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsee_ee_foot] th)
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The configuration of the connection is a block of the allocator           *)
(* (s2n_int_heap), so it is apart from the stack window and the thread-local *)
(* block (the regions of the allocator are apart from them) and from the     *)
(* other blocks of the connection (the blocks of the allocator are pairwise  *)
(* disjoint, and the configuration is smaller than the blob of handshake.io).*)

let S2N_HSEE_HEAP_CONFIG = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s,
              s2n_config_size) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[]);;

let hsee_cfgsep_conn_blk = `(conn:int64,4280)`
and hsee_cfgsep_blob_blk = `(bdata:int64,val(bsize:int32))`;;

let HSEE_EE_CFGSEP_TAC =
  hsl_with_asm (hsl_is_app "s2n_hsl_int_core_nohio") (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_fl;
      tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
      APPEND_NIL] th)) THEN
  hsl_with_asm (hsl_is_app "s2n_int_heap") (fun hp ->
  hsl_with_asm hsl_is_all_live_blocks (fun allb ->
  hsl_with_asm (hsl_asm_is `PAIRWISE nonoverlapping ((live:H->(int64#num)list)
    (h:H))`) (fun pw ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 8))) s =
     word(cc DIV 2 EXP (8 * 8))`) (fun cfgth ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun bsth ->
  hsl_with_asm (hsl_is_mem_of hsee_conn_v) (fun memc ->
  hsl_with_asm (hsl_is_mem_of hsee_bdata_v) (fun memb ->
  hsl_with_asm (hsl_is_app "s2n_int_hio") (fun hio ->
  hsl_with_asm (hsl_asm_is `~(tls_nfin (tls_ev_msgs tr) = 2)`) (fun nf ->
    let cap = REWRITE_RULE[bsth]
      (MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `tls_ev_msgs tr`; `s:armstate`] S2N_HSEE_HIO_CAP)
          (CONJ (REWRITE_RULE[tls_g_tr] hio) nf)) in
    let memcfg = REWRITE_RULE[cfgth] (MATCH_MP S2N_HSEE_HEAP_CONFIG hp) in
    let cfgb = lhand(concl memcfg) in
    let cfgp = fst(dest_pair cfgb) in
    let neq1_tm = mk_neg(mk_eq(cfgb,hsee_cfgsep_conn_blk))
    and neq2_tm = mk_neg(mk_eq(cfgb,hsee_cfgsep_blob_blk)) in
    ASSUME_TAC cap THEN
    STRIP_ASSUME_TAC(hsl_blockfacts allb memcfg cfgb) THEN
    SUBGOAL_THEN neq1_tm ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `SND:int64#num->num`) THEN
      REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN neq2_tm ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `SND:int64#num->num`) THEN
      REWRITE_TAC[SND] THEN MP_TAC cap THEN ARITH_TAC;
      ALL_TAC] THEN
    hsl_with_asm (hsl_asm_is neq1_tm) (fun neq1 ->
    hsl_with_asm (hsl_asm_is neq2_tm) (fun neq2 ->
      ASSUME_TAC (MATCH_MP S2N_HSL_PAIRWISE_NONOV
        (CONJ pw (CONJ memcfg (CONJ memc neq1)))) THEN
      ASSUME_TAC (MATCH_MP S2N_HSL_PAIRWISE_NONOV
        (CONJ pw (CONJ memcfg (CONJ memb neq2)))))) THEN
    W(fun (asl,_) ->
      let wanted th =
        hsl_is_all_nov_regions th &&
        (let x = fst(dest_pair(rand(rand(rator(concl th))))) in
         x = `word_sub (sp:int64) (word(sk + n))` || x = `tlsb:int64`) in
      let alls = filter wanted (map snd asl) in
      let exc = snd(find (fun (_,th) -> hsl_is_ex_contained cfgp th) asl) in
      MAP_EVERY (fun a ->
        ASSUME_TAC (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ exc a)))
        alls))))))))));;

(* the gap (the configuration apart from the regions that the handler       *)
(* writes), the room, and what the invariant gives: the application         *)
(* protocol                                                                  *)
(* has a 0 byte, no QUIC transport parameters, no maximum fragment length   *)
(* (s2n_cfg_ok); the list of the extensions of EncryptedExtensions and its  *)
(* five types, the ids table, the slot of strlen (the environment)          *)

let HSEE_GAP_TAC =
  hsl_with_asm (hsl_asm_is `read (memory :> bytes (conn,4280)) s = cc`)
   (fun cth ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`)
   (fun wcth ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun bsth ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
   (fun bdth ->
    SUBGOAL_THEN `val(wc:int32) + 300 <= val(bsize:int32)` ASSUME_TAC THENL
     [hsl_with_asm (hsl_is_app "s2n_int_hio") (fun hio ->
      hsl_with_asm (hsl_asm_is `~(tls_nfin (tls_ev_msgs tr) = 2)`) (fun nf ->
      hsl_with_asm (hsl_asm_is `wc = word 4:int32`) (fun w4 ->
        let cap = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`;
                             `h:H`; `tls_ev_msgs tr`; `s:armstate`]
                        S2N_HSEE_HIO_CAP)
                     (CONJ (REWRITE_RULE[tls_g_tr] hio) nf) in
        SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
         [REWRITE_TAC[w4] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
        HSEE_USE [`val(wc:int32) = 4`] THEN
        MP_TAC(REWRITE_RULE[bsth] cap) THEN ARITH_TAC)));
      ALL_TAC] THEN
    hsee_slice64 8 THEN
    HSEE_EE_CFGSEP_TAC THEN
    hsl_with_asm (hsl_is_app "s2n_cfg_ok") (fun cok ->
      MAP_EVERY ASSUME_TAC
        (CONJUNCTS(MATCH_MP S2N_HSEE_EE_CFG (CONJ cok cth)))) THEN
    hsl_with_asm (hsl_is_app "s2n_srv_env") (fun env ->
      ASSUME_TAC(MATCH_MP S2N_HSEE_ENV_IDS env) THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP S2N_HSEE_EE_STATIC env)))))));;

(* the request bits of the connection come from extensions of the last      *)
(* ClientHello (s2n_int_ch)                                                 *)

let hsee_slice83_tm =
 `read (memory :> bytes (word_add conn (word 83),3)) s =
  s2n_extension_send_bytes_gcc13_O2 cc 83 3`;;

let HSEE_GAP2_TAC =
  SUBGOAL_THEN hsee_slice83_tm ASSUME_TAC THENL
   [hsee_slice_tac 83 3; ALL_TAC] THEN
  hsl_with_asm (hsl_is_app "s2n_int_ch") (fun chth ->
  hsl_with_asm (hsl_asm_is hsee_slice83_tm) (fun sth ->
    SUBGOAL_THEN
      `!ch. tls_ms_ch (tls_ev_msgs tr) = SOME ch
            ==> (ODD(s2n_extension_send_bytes_gcc13_O2 cc 83 3 DIV
                     2 EXP s2n_extension_id_gcc13_O2 (word 0))
                 ==> ~(tls_ch_ext ch (word 0) = NONE)) /\
                (ODD(s2n_extension_send_bytes_gcc13_O2 cc 83 3 DIV
                     2 EXP s2n_extension_id_gcc13_O2 (word 16))
                 ==> ~(tls_ch_ext ch (word 16) = NONE))` ASSUME_TAC THENL
     [X_GEN_TAC `ch:tls_client_hello` THEN DISCH_TAC THEN
      MATCH_MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
        `tls_ev_msgs tr`; `cc:num`; `s:armstate`; `ch:tls_client_hello`]
        S2N_HSEE_EE_REQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]));;

(* facts of the environment: the contract of strlen, the read cursor, the   *)
(* slot of strlen in the data segment, the flags byte of the configuration  *)

let HSEE_ENV_TAC =
  SUBGOAL_THEN `s2n_alpns_strlen_contract (imp "strlen") ea el ev`
    ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "s2n_lib_prims") (fun th ->
      let th' = REWRITE_RULE[s2n_lib_prims; s2n_lib_libc] th in
      ACCEPT_TAC (find (fun t -> concl t =
        `s2n_alpns_strlen_contract (imp "strlen") ea el ev`)
        (CONJUNCTS th')));
    ALL_TAC] THEN
  SUBGOAL_THEN `rc = word 0:int32` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1896))) s = rc`)
     (fun h1 ->
      hsl_with_asm (hsl_asm_is
        `read (memory :> bytes32 (word_add conn (word 1896))) s = word 0`)
       (fun h2 -> ACCEPT_TAC(TRANS (SYM h1) h2)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s':armstate.
      read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s' = dv
      ==> read (memory :> bytes64(word(pc + got_strlen))) s' = imp "strlen"`
   ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "s2n_srv_env") (fun env ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
       dv`) (fun gdv ->
      ACCEPT_TAC(MATCH_MP S2N_HSEE_GOT_STRLEN (CONJ env gdv))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t0:armstate.
      read (memory :> bytes(word(cc DIV 2 EXP (8 * s2n_connection__config)):
                              int64,s2n_config_size)) t0 = xvc
      ==> read (memory :> bytes8
            (word(cc DIV 2 EXP (8 * s2n_connection__config)):int64)) t0 =
          fflags` ASSUME_TAC THENL
   [X_GEN_TAC `t0:armstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`word(cc DIV 2 EXP (8 * s2n_connection__config)):int64`;
                  `s2n_config_size:num`; `xvc:num`; `s:armstate`;
                  `t0:armstate`] S2N_HSEE_CFG_BYTE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The facts of the entry state that the antecedent of the theorem and the   *)
(* postcondition need: the narrow stack window, the regions are in the       *)
(* address space, the objects of the library, the message is the one that    *)
(* the machine allows after the ServerHello, the stuffer of handshake.io,    *)
(* the gap facts, the environment, the room.                                 *)
(* ------------------------------------------------------------------------- *)

let hsee_facts_tac =
  (* the narrow stack window *)
  SUBGOAL_THEN `contained (word_sub (sp:int64) (word 65712),65712)
                  (word_sub sp (word (sk + n)),sk + n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [HSEE_USE [`65712 <= sk + n`] THEN ARITH_TAC;
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      HSEE_USE [`sk + n <= val(sp:int64)`] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(conn:int64) + 4280 <= 2 EXP 64` ASSUME_TAC THENL
   [HSL_NOWRAP_TAC hsee_conn_v; ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64`
   ASSUME_TAC THENL [HSL_NOWRAP_TAC hsee_bdata_v; ALL_TAC] THEN
  MAP_EVERY (fun tm ->
     SUBGOAL_THEN tm ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_HSL_CONTAINED_PC THEN ARITH_TAC; ALL_TAC])
   hsee_obj_facts THEN
  (* the next-event facts *)
  SUBGOAL_THEN `~(tls_ev_msgs tr = []) /\ tls_sent_sh (tls_ev_msgs tr) /\
                tls_prefix_len (tls_ev_msgs tr)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`tr:tls_ev list`;
       `HandshakeEvent (SendEncryptedExtensions F)`;
       `EvMsg F (tls_handshake (tls_msg_encrypted_extensions,
                                tls_encrypted_extensions []))`]
       TLS_NEXT_AFTER_SH) THEN
    REPEAT CONJ_TAC THENL
     [hsl_with_asm (hsl_is_app "tls_srv_next_event")
       (fun th -> ACCEPT_TAC (REWRITE_RULE[S2N_HSEE_SEND_EV_EE] th));
      ACCEPT_TAC S2N_HSEE_EE_E0;
      REWRITE_TAC[tls_srv_after_sh] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tr:tls_ev list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(tls_ev_msgs tr = [])`)) THEN
    ASM_REWRITE_TAC[tls_ev_msgs];
    ALL_TAC] THEN
  hsl_with_asm (hsl_is_app "s2n_srv_fields_in") (fun th ->
    let th' = REWRITE_RULE[s2n_srv_fields_in; tls_g_tr] th in
    let imp = find (fun t -> is_imp(concl t) &&
                             has_const_named "tls_sent_sh" (lhand(concl t)))
                   (CONJUNCTS th') in
    hsl_with_asm (hsl_asm_is `tls_sent_sh (tls_ev_msgs tr)`) (fun ssh ->
      ASSUME_TAC (MP imp ssh))) THEN
  SUBGOAL_THEN `word(cc DIV 2 EXP (8 * 163)):byte = word 34` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes8 (word_add conn (word 163))) s =
       word(cc DIV 2 EXP (8 * 163))`) (fun h1 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes8 (word_add conn (word 163))) s = word 34`)
     (fun h2 -> ACCEPT_TAC(TRANS (SYM h1) h2)));
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if hsl_is_app "s2n_int_stuffer" th then
    W(fun (asl,_) ->
      let ghs = map snd (filter (fun (_,t) -> hsee_is_ghost_eq t) asl) in
      STRIP_ASSUME_TAC(REWRITE_RULE ghs (hsee_norm_stuffer_rule th)))
    else NO_TAC) THEN
  HSEE_GAP_TAC THEN
  HSEE_ENV_TAC THEN
  SUBGOAL_THEN `s2n_elsg_room_gcc13_O2
      (\j. LENGTH(s2n_ees_d_gcc13_O2 cc [] j)) 5 <= 279` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_EES_ROOM THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `256` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_ALPNS_LENGTH_LT THEN
      FIRST_ASSUM ACCEPT_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  hsl_with_asm (hsl_is_app "s2n_srv_env") (fun th ->
    STRIP_ASSUME_TAC (MATCH_MP S2N_HSEE_ENV_SLOTS th));;

(* ------------------------------------------------------------------------- *)
(* The antecedent and the precondition of the theorem: a dispatcher that     *)
(* closes each conjunct by the tactic that fits its shape.                   *)
(* ------------------------------------------------------------------------- *)

let hsee_snt_j =
 `s2n_els_snt_gcc13_O2
    (\j:num. EL j [word 0; word 1; word 16; word 57; word 42]:int16)
    (\j:num. EL j [word 1; word 1; word 1; word 0; word 1]:byte)
    (\j:num. EL j [word 0; word 0; word 0; word 34; word 0]:int16)
    (s2n_ees_b_gcc13_O2 cc fflags)
    (word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)):byte)
    (s2n_extension_send_bytes_gcc13_O2 cc
       s2n_connection__extension_requests_received 3)
    (s2n_extension_send_bytes_gcc13_O2 cc
       s2n_connection__extension_requests_sent 3) j`;;

let hsee_ees_lem_j =
  CONV_RULE(DEPTH_CONV BETA_CONV)
   (SPECL
     [`pc:num`; `imp "__tls_get_addr":int64`; `imp "memmove":int64`;
      `imp "memset":int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
      `word(cc DIV 2 EXP (8 * s2n_connection__config)):int64`;
      `s2n_config_size:num`; `xvc:num`; `dv:num`; `tlsb:int64`; `0`;
      `[]:(int64#num)list`; `1`; `\(h:H) (s:armstate). T`;
      `\(h:H). []:(int64#num)list`; `\(h:H) (n:num). (word 0:int64,h)`;
      `\(h:H) (p:int64). h`; `conn:int64`; `cc:num`;
      `imp "strlen":int64`; `fflags:byte`; hsee_snt_j;
      `\x:num. x = s2n_extension_send_bytes_gcc13_O2 cc
          s2n_connection__kex_params s2n_connection__kex_params_size`]
     S2N_HSEE_EES_JCALLBACKS);;

let HSEE_CALLBACKS_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC hsee_ees_lem_j THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC S2N_HSEE_EMPTY_MODEL;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `j:num`] S2N_HSEE_EES_STATIC) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [HSEE_USE [`pc + 1016080 + 205832 <= 2 EXP 64`] THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[];;

(* the handshake.io fields of the connection put back in the bytes cc *)

let HSEE_ESG_TAC =
  SUBGOAL_THEN `wc = word(cc DIV 2 EXP (8 * 1900)):int32` ASSUME_TAC THENL
   [HSEE_EQ_FROM `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`
      `read (memory :> bytes32 (word_add conn (word 1900))) s =
       word(cc DIV 2 EXP (8 * 1900))`; ALL_TAC] THEN
  SUBGOAL_THEN `hwm = word(cc DIV 2 EXP (8 * 1904)):int32` ASSUME_TAC THENL
   [HSEE_EQ_FROM `read (memory :> bytes32 (word_add conn (word 1904))) s = hwm`
      `read (memory :> bytes32 (word_add conn (word 1904))) s =
       word(cc DIV 2 EXP (8 * 1904))`; ALL_TAC] THEN
  SUBGOAL_THEN `fl = word(cc DIV 2 EXP (8 * 1908)):byte` ASSUME_TAC THENL
   [HSEE_EQ_FROM `read (memory :> bytes8 (word_add conn (word 1908))) s = fl`
      `read (memory :> bytes8 (word_add conn (word 1908))) s =
       word(cc DIV 2 EXP (8 * 1908))`; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `wc = word(cc DIV 2 EXP (8 * 1900)):int32` then
      MP_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `hwm = word(cc DIV 2 EXP (8 * 1904)):int32` then
      MP_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `fl = word(cc DIV 2 EXP (8 * 1908)):byte` then
      MP_TAC th else NO_TAC) THEN
  DISCH_THEN(fun t3 -> DISCH_THEN(fun t2 -> DISCH_THEN(fun t1 ->
    REWRITE_TAC[t1;t2;t3;S2N_HSEE_ESG_ID] THEN FIRST_ASSUM ACCEPT_TAC)));;

(* the tables of the extension types and of their callbacks *)

let HSEE_TABLES_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
       has_const_named "EL" (concl th) &&
       has_const_named "s2n_ees_send_gcc13_O2" (concl th)
     then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < 5`)) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
       has_const_named "EL" (concl th) &&
       has_const_named "bytes16" (concl th) &&
       not(has_const_named "s2n_ees_send_gcc13_O2" (concl th))
     then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < 5`)) else NO_TAC) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let hsee_norm8 = REWRITE_TAC[ARITH_RULE `8 * 5 = 40`];;

let HSEE_NOVLIST_TAC d =
  hsee_norm8 THEN REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC d;;

let hsee_slice80_tm =
 `read (memory :> bytes (word_add conn (word 80),3)) s =
  s2n_extension_send_bytes_gcc13_O2 cc 80 3`;;

let rec hsee_ant_close : tactic = fun g ->
  FIRST (map (fun t -> t THEN NO_TAC)
   [FIRST_ASSUM ACCEPT_TAC;
    hsee_when (fun w -> w = `65712 <= val(sp:int64)`)
      (HSEE_USE [`sk + n <= val(sp:int64)`; `65712 <= sk + n`] THEN
       ARITH_TAC);
    hsee_when (fun w -> w = `5 < 256`) ARITH_TAC;
    MATCH_ACCEPT_TAC S2N_HSEE_EMPTY_MODEL;
    hsee_when (fun w -> is_forall w && has_const_named "MEM" w &&
                        not(has_const_named "ALL" w))
      (REWRITE_TAC[MEM]);
    hsee_when (fun w -> is_eq w && lhand w = rand w) REFL_TAC;
    hsee_when (fun w -> is_binary "<" w &&
                        has_const_named "s2n_extension_send_bytes_gcc13_O2" w)
      (REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0;
                   ARITH_EQ]);
    hsee_when (fun w -> hsee_fst_const w = "ALLPAIRS")
      (REWRITE_TAC[ALLPAIRS; ALL]);
    hsee_when (fun w -> w = `T`) (REWRITE_TAC[]);
    hsee_when (fun w -> hsee_fst_const w = "ALL" &&
                        not(has_const_named "nonoverlapping" w))
      (REWRITE_TAC[ALL]);
    hsee_when (fun w -> hsee_fst_const w = "ALL")
      (HSEE_NOVLIST_TAC 3);
    hsee_when (fun w -> is_imp w && lhand w = `~(conn:int64 = word 0)`)
      (DISCH_TAC THEN REPEAT CONJ_TAC THEN hsee_ant_close);
    hsee_when (fun w -> is_imp w && is_binary "<" (lhand w) &&
                        has_const_named "val" (lhand w))
      (DISCH_TAC THEN REPEAT CONJ_TAC THEN hsee_ant_close);
    hsee_when (fun w -> is_binary "<=" w &&
                        has_const_named "s2n_elsg_room_gcc13_O2" w)
      (HSEE_USE [`val(wc:int32) + 300 <= val(bsize:int32)`;
                 `s2n_elsg_room_gcc13_O2
                    (\j. LENGTH(s2n_ees_d_gcc13_O2 cc [] j)) 5 <= 279`] THEN
       ARITH_TAC);
    hsee_when (fun w -> is_binary "<" w &&
                        has_const_named "s2n_elsg_room_gcc13_O2" w)
      (HSEE_USE [`s2n_elsg_room_gcc13_O2
                    (\j. LENGTH(s2n_ees_d_gcc13_O2 cc [] j)) 5 <= 279`] THEN
       ARITH_TAC);
    hsee_when (fun w -> is_forall w && has_const_named "nonoverlapping" w)
      (CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
       REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3);
    hsee_when (fun w -> is_eq w && has_const_named "s2n_esg_conn_gcc13_O2" w)
      HSEE_ESG_TAC;
    hsee_when (fun w -> w = hsee_slice83_tm) (hsee_slice_tac 83 3);
    hsee_when (fun w -> w = hsee_slice80_tm) (hsee_slice_tac 80 3);
    hsee_when (fun w -> is_forall w &&
                        has_const_named "s2n_ees_send_gcc13_O2" w &&
                        has_const_named "bytes64" w)
      HSEE_TABLES_TAC;
    hsee_when (fun w -> is_eq w && has_const_named "bytes" w &&
                        rand w = `0`)
      (REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);
    hsee_when (fun w -> is_forall w && has_const_named
        "s2n_extension_send_should_send_gcontract_gcc13_O2" w)
      HSEE_CALLBACKS_TAC])
  g;;

(* ------------------------------------------------------------------------- *)
(* The postcondition: the theorem's final state s' from the entry state s.   *)
(* The frame of the theorem as regions: the stack window of the handler and  *)
(* its callee, the blob of handshake.io from the write cursor, the write     *)
(* cursor with the high water mark and the flags (9 bytes), the bitmap of    *)
(* the requests sent (3 bytes), the kex_params (440 bytes) and the thread    *)
(* local block (also as the empty region of AWS-LC).                         *)
(* ------------------------------------------------------------------------- *)

let hsee_k8 = CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP);;
let hsee_k64 = CONJUNCT1 S2N_HSL_FRAME_KEEP
and hsee_k32 = CONJUNCT1(CONJUNCT2 S2N_HSL_FRAME_KEEP);;

let hsee_is_theorem_frame th =
  hsl_is_app "MAYCHANGE" th && hsl_is_app "X18" th &&
  (try rand(concl th) = `s':armstate` with _ -> false);;

let hsee_is_theorem_frame4 th =
  hsee_is_theorem_frame th &&
  (try let c' = rator(rator(concl th)) in
       let _,r1 = dest_binop seq_armstate c' in
       let _,r2 = dest_binop seq_armstate r1 in
       let _ = dest_binop seq_armstate r2 in true
   with _ -> false);;

let hsee_wfull =
 `[word_sub (sp:int64) (word 65712),65712;
   word_add bdata (word(val(wc:int32))),val(bsize:int32) - val wc;
   word_add conn (word 1900),9; word_add conn (word 80),3;
   word_add conn (word 592),440; tlsb:int64,0; tlsb:int64,36]`;;

(* the postcondition of the theorem at s', simplified for the connection not *)
(* NULL and the protocol version 34 (TLS 1.3)                                *)

let HSEE_POST_SIMP_TAC =
  SUBGOAL_THEN `val(word(cc DIV 2 EXP (8 * 163)):byte) = 34` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is `word(cc DIV 2 EXP (8 * 163)):byte = word 34`)
      (fun th -> REWRITE_TAC[th] THEN CONV_TAC WORD_REDUCE_CONV);
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
     if has_const_named "COND" (concl th) &&
        can (find_term (fun t -> t = `s':armstate`)) (concl th) &&
        hsl_is_app "X0" th
     then
       hsl_with_asm (hsl_asm_is `~(conn:int64 = word 0)`) (fun cne ->
       hsl_with_asm (hsl_asm_is `val(word(cc DIV 2 EXP (8 * 163)):byte) = 34`)
         (fun av ->
          ASSUME_TAC(REWRITE_RULE[EQF_INTRO cne; av; COND_CLAUSES;
                                  ARITH_RULE `34 <= 33 <=> F`] th)))
     else NO_TAC);;

(* the frame of the theorem as regions, and the bytes outside it are kept *)

let HSEE_POST_FRAME_TAC =
  SUBGOAL_THEN
  (subst [hsee_wfull,`W:(int64#num)list`]
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'`) ASSUME_TAC THENL
  [FIRST_ASSUM(fun th -> if hsee_is_theorem_frame th then MP_TAC th
                         else NO_TAC) THEN
   REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
   ALL_TAC] THEN
  SUBGOAL_THEN
  (subst [hsee_wfull,`W:(int64#num)list`]
   `!a:int64. ALL (nonoverlapping (a,1)) W
              ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`)
  ASSUME_TAC THENL
  [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
   MP_TAC(SPECL [hsee_wfull; `a:int64`; `s:armstate`; `s':armstate`]
            hsee_k8) THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM(fun th -> if try rand(rator(concl th)) = `s:armstate` &&
              hsl_is_app "MAP" th with _ -> false then ACCEPT_TAC th
              else NO_TAC)];
     DISCH_THEN ACCEPT_TAC];
   ALL_TAC];;

(* the regions of the frame are inside the connection, the blob of           *)
(* handshake.io, or apart from the allocator's regions                       *)

let HSEE_POST_CONTAINED_TAC =
  SUBGOAL_THEN `contained (word_add (bdata:int64) (word(val(wc:int32))),
                           val(bsize:int32) - val wc) (bdata,val bsize)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THENL
     [HSEE_USE [`val(wc:int32) <= val(hwm:int32)`;
                `val(hwm:int32) <= val(bsize:int32)`] THEN ARITH_TAC;
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun (k,m) ->
     SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`;
                          mk_small_numeral m,`m:num`]
        `contained (word_add (conn:int64) (word k),m) (conn,4280)`)
       ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC; ALL_TAC])
   [1900,9; 80,3; 592,440] THEN
  SUBGOAL_THEN
  (subst [hsee_wfull,`W:(int64#num)list`]
   `ALL (\w. ALL (nonoverlapping w) (regions:(int64#num)list) \/
             EX (contained w) ((live:H->(int64#num)list) h)) W`)
  ASSUME_TAC THENL
  [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
    [DISJ1_TAC THEN MATCH_MP_TAC S2N_HSEE_ALL_NOV_CONT THEN
     EXISTS_TAC `(word_sub (sp:int64) (word (sk + n)),sk + n)` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ2_TAC THEN MATCH_MP_TAC S2N_HSEE_EX_CONT_LIVE THEN
     EXISTS_TAC `(bdata:int64,val(bsize:int32))` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ2_TAC THEN MATCH_MP_TAC S2N_HSEE_EX_CONT_LIVE THEN
     EXISTS_TAC `(conn:int64,4280)` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ2_TAC THEN MATCH_MP_TAC S2N_HSEE_EX_CONT_LIVE THEN
     EXISTS_TAC `(conn:int64,4280)` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ2_TAC THEN MATCH_MP_TAC S2N_HSEE_EX_CONT_LIVE THEN
     EXISTS_TAC `(conn:int64,4280)` THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISJ1_TAC THEN REWRITE_TAC[S2N_HSEE_ALL_NOV_EMPTY];
     DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
   ALL_TAC];;

(* the allocator's state keeps representing the memory; the two outcomes *)

let hsee_is_agree th =
  try is_forall(concl th) && has_const_named "bytes8" (concl th) &&
      has_const_named "ALL" (concl th) &&
      not(has_const_named "MAYCHANGE" (concl th))
  with _ -> false;;

let HSEE_POST_HEAP_TAC =
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) h s'` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
     hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      hsl_with_asm hsee_is_agree (fun ag ->
       hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
                               has_const_named "EX" (concl th) &&
                               has_const_named "contained" (concl th))
        (fun win ->
          ACCEPT_TAC(MATCH_MP S2N_HSL_HEAP_KEEP
            (CONJ am (CONJ hr (CONJ win ag))))))));
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
     if is_disj(concl th) && hsl_is_app "X0" th &&
        has_const_named "tls_extensions" (concl th)
     then DISJ_CASES_TAC th else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The frame of the contract from that of the theorem: the stack window is   *)
(* widened, and the regions of the frame are inside the regions of the       *)
(* contract.                                                                 *)
(* ------------------------------------------------------------------------- *)

let HSEE_FRAME_TAC =
  SUBGOAL_THEN `EX (contained (word_add (bdata:int64) (word(val(wc:int32))),
                               val(bsize:int32) - val(wc:int32)))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(word_add (bdata:int64) (word(val(wc:int32))),
                     val(bsize:int32) - val(wc:int32))`;
                   `(bdata:int64,val(bsize:int32))`;
                   `regions:(int64#num)list`] S2N_HSL_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (k,m) ->
     SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`;
                          mk_small_numeral m,`m:num`]
        `EX (contained (word_add (conn:int64) (word (k:num)),(m:num)))
            (regions:(int64#num)list)`) ASSUME_TAC THENL
      [MP_TAC(ISPECL [subst [mk_small_numeral k,`k:num`;
                             mk_small_numeral m,`m:num`]
                        `(word_add (conn:int64) (word (k:num)),(m:num))`;
                      `(conn:int64,4280)`; `regions:(int64#num)list`]
                S2N_HSL_EX_CONTAINED_SUB) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC])
   [1900,9; 80,3; 592,440] THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsee_is_theorem_frame4 th) asl) in
    let c' = rator(rator(concl cth)) in
    let r1,rest1 = dest_binop seq_armstate c' in
    let r2,rest2 = dest_binop seq_armstate rest1 in
    let m,d = dest_binop seq_armstate rest2 in
    let c2 = mk_binop seq_armstate r1 (mk_binop seq_armstate r2 m) in
    let cwin = subst [`(word_sub (sp:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (sp:int64) (word 65712),65712)`] c2 in
    let fc = rator(rator w) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN (mk_comb(mk_comb(c2,`s:armstate`),`s':armstate`))
     ASSUME_TAC THENL
     [MP_TAC cth THEN REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(mk_comb(hsl_subsumed_tm,c2),cwin)) ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC S2N_HSEE_STACK_SUBSUME THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    (fun (asl,w) ->
      let c2th = snd(find (fun (_,th) ->
        try concl th = mk_comb(mk_comb(c2,`s:armstate`),`s':armstate`)
        with _ -> false) asl) in
      let sub1 = snd(find (fun (_,th) ->
        try fst(dest_const(rator(rator(concl th)))) = "subsumed"
        with _ -> false) asl) in
      let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
      (SUBGOAL_THEN sub2 (fun sth ->
         ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
           (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ c2th sub1)) sth))) THEN
       ALLOC_SUBSUMED_TAC idem) (asl,w)));;

(* the failed outcome (X0 = -1): the contract needs only the heap and the    *)
(* live connection                                                           *)

let HSEE_POST_FAIL_TAC =
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `h:H` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
       CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC]]];
    HSEE_FRAME_TAC];;

(* ------------------------------------------------------------------------- *)
(* The successful outcome (X0 = 0): the facts of the scope. The extensions   *)
(* that the list of the scope does not send: the QUIC bit of the connection  *)
(* is off, the configuration has the bit 1 of its flags off (no early data), *)
(* the early data state is not 3. The last ClientHello of the trace.         *)
(* ------------------------------------------------------------------------- *)

let hsee_cfg_conjuncts =
  hsl_with_asm (hsl_is_app "s2n_cfg_ok") (fun th ->
    MAP_EVERY ASSUME_TAC
      (filter (fun c -> has_const_named "bit" (concl c))
        (CONJUNCTS (REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF] th))));;

let hsee_scope_a =
  hsee_slice8 0 THEN hsee_slice64 8 THEN hsee_cfg_conjuncts THEN
  SUBGOAL_THEN `~bit 2 (word(cc DIV 2 EXP (8 * 0)):byte)` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `~bit 2 (read (memory :> bytes8 (word_add conn (word 0))) s)`)
      (fun c ->
       hsl_with_asm (hsl_asm_is
        `read (memory :> bytes8 (word_add conn (word 0))) s =
         word(cc DIV 2 EXP (8 * 0))`)
        (fun sl -> ACCEPT_TAC(REWRITE_RULE[sl] c)));
    ALL_TAC] THEN
  SUBGOAL_THEN `~bit 1 (fflags:byte)` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `~bit 1 (read (memory :> bytes8
          (word_add (read (memory :> bytes64 (word_add conn (word 8))) s)
                    (word 0))) s)`)
      (fun c ->
       hsl_with_asm (hsl_asm_is
        `read (memory :> bytes64 (word_add conn (word 8))) s =
         word(cc DIV 2 EXP (8 * 8))`)
        (fun sl ->
         hsl_with_asm (hsl_asm_is
          `read (memory :> bytes8 (word(cc DIV 2 EXP (8 * 8)):int64)) s =
           fflags`)
          (fun fg -> ACCEPT_TAC(REWRITE_RULE[sl; WORD_ADD_0; fg] c))));
    ALL_TAC];;

let hsee_scope_c =
  hsee_slice32 (layout "s2n_connection__early_data_state") THEN
  SUBGOAL_THEN `~(word(cc DIV 2 EXP
                       (8 * s2n_connection__early_data_state)):int32 =
                  word 3)` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "s2n_int_misc") (fun th ->
      let th' = REWRITE_RULE[s2n_int_misc; LET_DEF; LET_END_DEF; tls_g_tr;
                             tls_g_fl; APPEND_NIL] th in
      let ed = find (fun c -> has_const_named "COND" (concl c))
                    (CONJUNCTS th') in
      hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
      hsl_with_asm (fun t ->
        try is_eq(concl t) && has_const_named "bytes32" (concl t) &&
            rand(concl t) =
            `word(cc DIV 2 EXP
                  (8 * s2n_connection__early_data_state)):int32`
        with _ -> false)
        (fun sl ->
          let ed' = REWRITE_RULE[EQF_INTRO ne; COND_CLAUSES; sl] ed in
          DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
          MP_TAC ed' THEN
          CONV_TAC WORD_REDUCE_CONV THEN
          REWRITE_TAC[] THEN ARITH_TAC)));
    ALL_TAC];;

(* the last ClientHello *)

let hsee_ch_tac =
  hsl_with_asm (hsl_is_app "s2n_int_choice") (fun th ->
    hsl_with_asm (hsl_asm_is `~(tls_ev_msgs tr = [])`) (fun ne ->
      let th' = MP (REWRITE_RULE[s2n_int_choice; LET_DEF; LET_END_DEF] th)
                   ne in
      let th'' = CONJUNCT1(REWRITE_RULE[GSYM EX_MEM] th') in
      SUBGOAL_THEN `?ch. tls_ms_ch (tls_ev_msgs tr) = SOME ch` ASSUME_TAC
       THENL
       [MP_TAC th'' THEN REWRITE_TAC[s2n_rel_choice] THEN
        DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o check (fun t -> is_imp(concl t))) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ALL_TAC]));;

(* the three should-sends that are false: the extensions not in the scope *)

let hsee_b_tac =
  SUBGOAL_THEN `~(s2n_ees_b_gcc13_O2 cc fflags 1) /\
                ~(s2n_ees_b_gcc13_O2 cc fflags 3) /\
                ~(s2n_ees_b_gcc13_O2 cc fflags 4)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_ees_b_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC];;

(* the extensions that the list writes, es, are those of the shape *)

let hsee_rcv = `s2n_extension_send_bytes_gcc13_O2 cc
        s2n_connection__extension_requests_received 3`;;

let hsee_es_tm =
 `s2n_els_exts_gcc13_O2
        (\j:num. EL j [word 0; word 1; word 16; word 57; word 42]:int16)
        (\j:num. EL j [word 1; word 1; word 1; word 0; word 1]:byte)
        (\j:num. EL j [word 0; word 0; word 0; word 34; word 0]:int16)
        (s2n_ees_b_gcc13_O2 cc fflags) d
        (word(cc DIV 2 EXP (8 * s2n_connection__actual_protocol_version)):byte)
        (s2n_extension_send_bytes_gcc13_O2 cc
           s2n_connection__extension_requests_received 3) 5`;;

let hsee_shape_tac =
  hsl_with_asm (fun th -> try is_eq(concl th) && rand(concl th) = `es:tls_exts`
                          with _ -> false) (fun hes ->
  hsl_with_asm (hsl_asm_is `word(cc DIV 2 EXP (8 * 163)):byte = word 34`)
   (fun av34 ->
  hsl_with_asm (hsl_asm_is
    `~(s2n_ees_b_gcc13_O2 cc fflags 1) /\ ~(s2n_ees_b_gcc13_O2 cc fflags 3) /\
     ~(s2n_ees_b_gcc13_O2 cc fflags 4)`) (fun bf ->
  hsl_with_asm (fun th -> is_forall(concl th) &&
                          has_const_named "s2n_els_sent_gcc13_O2" (concl th))
   (fun hd ->
     let sh = MATCH_MP (SPECL [`cc:num`; `fflags:byte`; hsee_rcv;
                               `d:num->byte list`] S2N_HSEE_EES_SHAPE2)
                (end_itlist CONJ (CONJUNCTS bf @ [REWRITE_RULE[av34] hd])) in
     ASSUME_TAC(TRANS (SYM (REWRITE_RULE[av34] hes)) sh)))));;

(* the length of the application protocol list is below 256, the bits of     *)
(* the requests received that are set are extensions of the ClientHello      *)

let hsee_s0 = `ODD(s2n_extension_send_bytes_gcc13_O2 cc 83 3 DIV
        2 EXP s2n_extension_id_gcc13_O2 (word 0)) /\
     s2n_ees_b_gcc13_O2 cc fflags 0`;;
let hsee_s2 = `ODD(s2n_extension_send_bytes_gcc13_O2 cc 83 3 DIV
        2 EXP s2n_extension_id_gcc13_O2 (word 16)) /\
     s2n_ees_b_gcc13_O2 cc fflags 2`;;

let hsee_legal_tac =
  SUBGOAL_THEN `s2n_alpns_length_gcc13_O2 cc < 256` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `?i. i < s2n_connection__application_protocol_size /\
           (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
           MOD 256 = 0`) (fun nul ->
      ACCEPT_TAC(MATCH_MP S2N_HSEE_ALPNS_LENGTH_LT nul));
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (s2n_ees_d_gcc13_O2 cc [] 2) <= 258` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSEE_EES_ALPN_LEN THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `ch:tls_client_hello` o check (fun th ->
    concl th = `?ch. tls_ms_ch (tls_ev_msgs tr) = SOME ch`)) THEN
  SUBGOAL_THEN
   (subst [hsee_s0,`S0:bool`; hsee_s2,`S2:bool`]
    `(S0 ==> ~(tls_ch_ext ch (word 0:int16) = NONE)) /\
     (S2 ==> ~(tls_ch_ext ch (word 16:int16) = NONE))`) ASSUME_TAC THENL
   [hsl_with_asm (fun th -> is_forall(concl th) &&
                            has_const_named "tls_ch_ext" (concl th))
     (fun tie ->
      hsl_with_asm (hsl_asm_is `tls_ms_ch (tls_ev_msgs tr) = SOME ch`)
       (fun hch ->
        let t = MP (SPEC `ch:tls_client_hello` tie) hch in
        MP_TAC t THEN MESON_TAC[]));
    ALL_TAC];;

(* the message that the handler wrote is legal: es is a well-formed          *)
(* EncryptedExtensions body for the last ClientHello (and the flight is the  *)
(* event that the machine allows), and the trace extended with it is still   *)
(* an invariant state of the abstract machine                                *)

let hsee_inv_tac =
  hsl_with_asm (fun th ->
    try is_eq(concl th) && lhand(concl th) = `es:tls_exts`
    with _ -> false) (fun shape ->
  hsl_with_asm (hsl_asm_is `tls_ms_ch (tls_ev_msgs tr) = SOME ch`) (fun hch ->
  hsl_with_asm (fun th -> try is_conj(concl th) &&
                                has_const_named "tls_ch_ext" (concl th) &&
                                is_imp(lhand(concl th)) with _ -> false)
   (fun offered ->
  hsl_with_asm (hsl_asm_is `LENGTH (s2n_ees_d_gcc13_O2 cc [] 2) <= 258`)
   (fun alen ->
    let alen' = MP (INST [`LENGTH (s2n_ees_d_gcc13_O2 cc [] 2)`,`n:num`]
                       (ARITH_RULE `n <= 258 ==> n <= 300`)) alen in
    let legal = MP (SPECL [`cfg:tls_cfg`; `tls_ev_msgs tr`;
                           `ch:tls_client_hello`; hsee_s0; hsee_s2;
                           `s2n_ees_d_gcc13_O2 cc [] 2`; `es:tls_exts`]
                      S2N_HSEE_EE_LEGAL)
                  (end_itlist CONJ [hch; CONJUNCT1 offered;
                                    CONJUNCT2 offered; alen'; shape]) in
    let lbound = MP (SPECL [hsee_s0; hsee_s2;
                            `s2n_ees_d_gcc13_O2 cc [] 2`; `es:tls_exts`]
                       S2N_HSEE_EE_L_BOUND) (CONJ alen shape) in
    MAP_EVERY ASSUME_TAC (lbound :: CONJUNCTS legal)))));;

let hsee_m = `tls_handshake (tls_msg_encrypted_extensions,
                         tls_encrypted_extensions es)`;;
let hsee_r = `HandshakeEvent (SendEncryptedExtensions F)`;;

let hsee_inv_tac2 =
  hsl_with_asm (hsl_asm_is `tls_encrypted_extensions_wf es`) (fun wf ->
  hsl_with_asm (hsl_asm_is `tls_handshake_wf (tls_msg_encrypted_extensions,
                               tls_encrypted_extensions es)`) (fun hswf ->
  hsl_with_asm (hsl_asm_is `tls_srv_ee_ok cfg (tls_ev_msgs tr) es`)
   (fun eeok ->
  hsl_with_asm (hsl_asm_is `~MEM tls_ext_early_data (MAP FST (es:tls_exts))`)
   (fun nomem ->
  hsl_with_asm (hsl_asm_is
    `tls_inv_abs P cfg (TlsGhost ss tr [] ri ro R rest S inp)`) (fun inv0 ->
  hsl_with_asm (hsl_asm_is `tls_prefix_len (tls_ev_msgs tr)`) (fun plen ->
  hsl_with_asm (hsl_asm_is
    `tls_srv_next_event tr (s2n_hsl_send_ev tls_msg_encrypted_extensions F)`)
   (fun nx ->
    let ev = REWRITE_RULE[EQF_INTRO nomem]
               (MP (SPEC `es:tls_exts` S2N_HSEE_EE_EVENT) (CONJ wf hswf)) in
    let ok = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                        `tls_ev_msgs tr`; `es:tls_exts`] S2N_HSEE_EE_OK)
                (end_itlist CONJ [wf; hswf; eeok]) in
    let nonh = SPEC `es:tls_exts` S2N_HSEE_EE_NONHELLO in
    let inv = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                         `tr:tls_ev list`; `ri:tls_rec list`;
                         `ro:tls_rec list`; `R:byte list`;
                         `rest:byte list`; `S:byte list`; `inp:byte list`;
                         hsee_m; hsee_r] TLS_INV_ABS_MSG_FLIGHT)
                (end_itlist CONJ [inv0;
                   REWRITE_RULE[S2N_HSEE_SEND_EV_EE] nx; ev; nonh; plen;
                   ok]) in
    MAP_EVERY ASSUME_TAC [inv; ev])))))));;

(* ------------------------------------------------------------------------- *)
(* The fields of handshake.io that the handler keeps (the blob, its size,    *)
(* the read cursor), the 4 header bytes at the start of the blob.            *)
(* ------------------------------------------------------------------------- *)

let hsee_frame_map_asm =
  hsl_with_asm (fun th -> try rand(rator(concl th)) = `s:armstate` &&
                              hsl_is_app "MAP" th with _ -> false)
    (fun th -> ACCEPT_TAC th);;

let hsee_contained_field k m =
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`; mk_small_numeral m,`m:num`]
    `contained (word_add (conn:int64) (word k),(m:num)) (conn,4280)`)
   ASSUME_TAC THENL [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ARITH_TAC;
                     ALL_TAC];;

let hsee_kept64 k =
  hsee_contained_field k 8 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes64 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes64 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_wfull;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_k64) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;
        hsee_frame_map_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_kept32 k =
  hsee_contained_field k 4 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes32 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes32 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_wfull;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_k32) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;
        hsee_frame_map_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_kept8 k =
  hsee_contained_field k 1 THEN
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
   `read (memory :> bytes8 (word_add (conn:int64) (word k))) s' =
    read (memory :> bytes8 (word_add conn (word k))) s`) ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_wfull;
                  subst [mk_small_numeral k,`k:num`]
                    `word_add (conn:int64) (word k)`;
                  `s:armstate`; `s':armstate`] hsee_k8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSEE_NOV_TAC 3;
        hsee_frame_map_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let hsee_hdr_tac =
  SUBGOAL_THEN `val(wc:int32) = 4` ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is `wc = word 4:int32`) (fun th ->
      REWRITE_TAC[th] THEN CONV_TAC WORD_REDUCE_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (bdata:int64,4) (bdata,val(bsize:int32))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`bdata:int64`; `0`; `4`; `val(bsize:int32)`]
             S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    HSEE_USE [`val(wc:int32) + 300 <= val(bsize:int32)`;
              `val(wc:int32) = 4`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(bdata:int64,4)) s' =
                read (memory :> bytes(bdata,4)) s` ASSUME_TAC THENL
   [MP_TAC(SPECL [hsee_wfull; `bdata:int64`; `4`; `s:armstate`; `s':armstate`]
             S2N_HSL_FRAME_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN
        FIRST_ASSUM(fun th -> if concl th = `val(wc:int32) = 4` then
                       REWRITE_TAC[th] else NO_TAC) THEN
        REPEAT CONJ_TAC THENL
         [HSEE_NOV_TAC 3;
          MATCH_MP_TAC S2N_HSEE_NOV_HEAD THEN
          EXISTS_TAC `val(bsize:int32)` THEN
          REPEAT CONJ_TAC THENL
           [ARITH_TAC;
            HSEE_USE [`val(wc:int32) + 300 <= val(bsize:int32)`;
                      `val(wc:int32) = 4`] THEN ARITH_TAC;
            HSEE_USE [`val(wc:int32) + 300 <= val(bsize:int32)`;
                      `val(wc:int32) = 4`] THEN ARITH_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          HSEE_NOV_TAC 3; HSEE_NOV_TAC 3; HSEE_NOV_TAC 3; HSEE_NOV_TAC 3;
          HSEE_NOV_TAC 3];
        hsee_frame_map_asm];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The state after the handler: the io predicate (the header and the body    *)
(* in handshake.io), the stuffer (cursors and high water mark), the rest of  *)
(* the invariant from the blindness hypothesis.                              *)
(* ------------------------------------------------------------------------- *)

let hsee_io_tac =
  REWRITE_TAC[s2n_srv_io_hmsg; s2n_srv_io_msg] THEN
  CONJ_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes32 (word_add conn (word 1896))) s' =
       read (memory :> bytes32 (word_add conn (word 1896))) s`)
     (fun kept ->
      hsl_with_asm (hsl_asm_is
        `read (memory :> bytes32 (word_add conn (word 1896))) s = rc`)
       (fun gh ->
        hsl_with_asm (hsl_asm_is `rc = word 0:int32`) (fun rc0 ->
          REWRITE_TAC[kept; gh; rc0])));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [hsl_with_asm (fun th ->
       try is_eq(concl th) &&
           lhand(concl th) =
           `read (memory :> bytes32 (word_add conn (word 1900))) s'`
       with _ -> false) (fun wc' ->
      hsl_with_asm (hsl_asm_is `wc = word 4:int32`) (fun wc4 ->
        REWRITE_TAC[wc'; wc4; LENGTH_APPEND] THEN
        CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN
        REWRITE_TAC[WORD_ADD]));
    ALL_TAC] THEN
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`)
   (fun kept ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
     (fun gh ->
      REWRITE_TAC[kept; gh; LENGTH_APPEND; S2N_HSEE_BYTELIST_APPEND] THEN
      CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN
      CONJ_TAC THENL
       [hsl_with_asm (hsl_asm_is
          `read (memory :> bytes(bdata:int64,4)) s' =
           read (memory :> bytes(bdata,4)) s`) (fun hk ->
        hsl_with_asm (fun th ->
          try is_eq(concl th) && has_const_named "bytelist" (concl th) &&
              lhand(concl th) =
              `read (memory :> bytelist
                (read (memory :> bytes64 (word_add conn (word 1872))) s,
                 4)) s`
          with _ -> false) (fun pre ->
          ACCEPT_TAC(TRANS (MATCH_MP S2N_HSEE_BYTELIST_KEPT hk)
                           (REWRITE_RULE[gh] pre))));
        hsl_with_asm (fun th ->
          try is_eq(concl th) && has_const_named "bytelist" (concl th) &&
              has_const_named "tls_extensions" (concl th) &&
              rand(lhand(concl th)) = `s':armstate`
          with _ -> false) (fun tl ->
          hsl_with_asm (hsl_asm_is `val(wc:int32) = 4`) (fun v4 ->
            ACCEPT_TAC(REWRITE_RULE[v4] tl)))]));;

(* the cursors after the write: the write cursor wc + len, the high water    *)
(* mark the larger of the old and the end; the fields of the blob are kept   *)

let hsee_stuffer_tac =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s' =
     read (memory :> bytes64 (word_add conn (word 1872))) s`) (fun k1 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
   (fun g1 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s' =
     read (memory :> bytes32 (word_add conn (word 1880))) s`) (fun k2 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun g2 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1896))) s' =
     read (memory :> bytes32 (word_add conn (word 1896))) s`) (fun k3 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1896))) s = rc`)
   (fun g3 ->
  hsl_with_asm (hsl_asm_is `rc = word 0:int32`) (fun rc0 ->
  hsl_with_asm (fun th ->
    try is_eq(concl th) &&
        lhand(concl th) =
        `read (memory :> bytes32 (word_add conn (word 1900))) s'`
    with _ -> false) (fun wc' ->
  hsl_with_asm (fun th ->
    try is_eq(concl th) &&
        lhand(concl th) =
        `read (memory :> bytes32 (word_add conn (word 1904))) s'`
    with _ -> false) (fun hwm' ->
    REWRITE_TAC[k1; g1; k2; g2; k3; g3; rc0; wc'; hwm'] THEN
    MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(word_add (wc:int32)
                      (word (LENGTH (tls_extensions es)))) =
                  val wc + LENGTH (tls_extensions es)` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_VAL_ADD32 THEN
      HSEE_USE [`val(wc:int32) = 4`; `LENGTH (tls_extensions es) <= 268`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word (MAX (val(hwm:int32))
                             (val(wc:int32) + LENGTH (tls_extensions es))):
                       int32) =
                  MAX (val hwm) (val wc + LENGTH (tls_extensions es))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSEE_VAL_WORD32 THEN REWRITE_TAC[MAX] THEN
      COND_CASES_TAC THEN
      HSEE_USE [`val(wc:int32) = 4`; `LENGTH (tls_extensions es) <= 268`;
                `val(hwm:int32) < 2 EXP 32`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    hsl_with_asm (hsl_asm_is
      `val(word_add (wc:int32) (word (LENGTH (tls_extensions es)))) =
       val wc + LENGTH (tls_extensions es)`) (fun f1 ->
    hsl_with_asm (hsl_asm_is
      `val(word (MAX (val(hwm:int32))
                     (val(wc:int32) + LENGTH (tls_extensions es))):int32) =
       MAX (val hwm) (val wc + LENGTH (tls_extensions es))`) (fun f2 ->
    REWRITE_TAC[VAL_WORD_0; LE_0; f1; f2])) THEN
    REPEAT CONJ_TAC THENL
     [HSEE_USE [`val(wc:int32) = 4`] THEN ARITH_TAC;
      HSEE_USE [`val(wc:int32) = 4`; `LENGTH (tls_extensions es) <= 268`;
                `val(wc:int32) + 300 <= val(bsize:int32)`;
                `val(hwm:int32) <= val(bsize:int32)`] THEN ARITH_TAC;
      DISCH_TAC THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC])))))))));;

(* the part of the invariant that the handler does not write: the bytes of   *)
(* the entry state outside the footprint W are kept (the kex_params from the *)
(* post of the theorem), so the blindness hypothesis gives it at s'          *)

let hsee_wblind =
 `[word_sub (sp:int64) (word(sk + n)),sk + n; tlsb:int64,36;
   word_add bdata (word(val(wc:int32))),val(bsize:int32) - val wc;
   word_add (conn:int64) (word 1900),9; word_add conn (word 80),3]`;;

let hsee_ag_tac =
  (* the kex_params are kept *)
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 592),440))
                  s = s2n_extension_send_bytes_gcc13_O2 cc 592 440`
   ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is `read (memory :> bytes (conn,4280)) s = cc`)
     (fun cth ->
      REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
      ACCEPT_TAC (MP (SPECL [`conn:int64`; `4280`; `cc:num`; `592`; `440`;
                             `s:armstate`] S2N_HSEE_READ_BYTES)
                     (CONJ cth (ARITH_RULE `592 + 440 <= 4280`))));
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 592),440))
                  s' =
                read (memory :> bytes(word_add conn (word 592),440)) s`
   ASSUME_TAC THENL
   [hsl_with_asm (hsl_asm_is
      `read (memory :> bytes (word_add conn (word 592),440)) s' = kx'`)
     (fun k1 ->
    hsl_with_asm (hsl_asm_is
      `kx' = s2n_extension_send_bytes_gcc13_O2 cc 592 440`) (fun k2 ->
    hsl_with_asm (hsl_asm_is
      `read (memory :> bytes(word_add (conn:int64) (word 592),440)) s =
       s2n_extension_send_bytes_gcc13_O2 cc 592 440`) (fun k3 ->
      ACCEPT_TAC(TRANS (TRANS k1 k2) (SYM k3)))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [hsee_wblind,`W:(int64#num)list`]
    `!a:int64. ALL (nonoverlapping (a,1)) W
               ==> read (memory :> bytes8 a) s' =
                   read (memory :> bytes8 a) s`)
   ASSUME_TAC THENL
   [X_GEN_TAC `a:int64` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    DISJ_CASES_TAC(SPECL [`a:int64`; `word_add (conn:int64) (word 592)`;
                          `440`] S2N_HSEE_NOV_OR_CONT) THENL
     [hsl_with_asm hsee_is_agree (fun ag ->
        MATCH_MP_TAC ag THEN REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
        HSEE_NOV_TAC 3);
      MATCH_MP_TAC S2N_HSEE_CONTAINED_BYTE_EQ THEN
      EXISTS_TAC `word_add (conn:int64) (word 592)` THEN
      EXISTS_TAC `440` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC];;

let hsee_rest_tac =
  hsl_with_asm (hsl_is_app "s2n_hsl_blind") (fun bl ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes64 (word_add conn (word 1872))) s = bdata`)
   (fun g1 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1880))) s = bsize`)
   (fun g2 ->
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes32 (word_add conn (word 1900))) s = wc`)
   (fun g3 ->
  hsl_with_asm (fun th ->
    try is_forall(concl th) && has_const_named "bytes8" (concl th) &&
        has_const_named "ALL" (concl th) &&
        can (find_term (fun t -> t = `sk:num`)) (concl th)
    with _ -> false) (fun ag ->
  hsl_with_asm (hsl_asm_is `tls_prefix_len (tls_ev_msgs tr)`) (fun plen ->
  hsl_with_asm (hsl_asm_is `tls_sent_sh (tls_ev_msgs tr)`) (fun ssh ->
    let bl' = REWRITE_RULE[s2n_hsl_blind; g1; g2; g3] bl in
    let rest_s' = CONV_RULE(DEPTH_CONV BETA_CONV)
                    (MP (SPEC `s':armstate` bl') ag) in
    let m = `tls_handshake (tls_msg_encrypted_extensions,
                            tls_extensions es)` in
    let nonh = REWRITE_RULE[tls_encrypted_extensions]
                 (SPEC `es:tls_exts` S2N_HSEE_EE_NONHELLO) in
    let notc = REWRITE_RULE[tls_encrypted_extensions]
                 (SPEC `es:tls_exts` S2N_HSEE_EE_NOTCERT) in
    let iff = MP (SPECL [`pc:num`; `imp:string->int64`; `hs12:num`;
                         `sm12:num`; `pkv:num->int64->num option`;
                         `ka:int64`; `kl:num`; `mds:num->int64`;
                         `mdr:num->int64->num->byte list->bool`;
                         `blkv:num->int64->num option`;
                         `aeadv:num->int64->(num#byte list)option`;
                         `cipv:num->int64->C option`;
                         `kv:num->int64->kex_obj option`; `P:tls_prims`;
                         `cfg:tls_cfg`; `conn:int64`; `recvf:int64`;
                         `sendf:int64`; `rctx:int64`; `sctx:int64`;
                         `io:int64`; `iol:num`;
                         `inpf:num->byte list`; `outpf:num->byte list`;
                         `live:H->(int64#num)list`; `h:H`; `ss:byte list`;
                         `tr:tls_ev list`; `ri:tls_rec list`;
                         `ro:tls_rec list`; `R:byte list`;
                         `rest:byte list`; `S:byte list`;
                         `inp:byte list`; m; `s':armstate`] S2N_HSL_REST_MSG)
                (end_itlist CONJ [nonh; plen; ssh; notc]) in
    REWRITE_TAC[iff] THEN ACCEPT_TAC rest_s')))))));;

(* ------------------------------------------------------------------------- *)
(* The tactics of the lift.                                                  *)
(* ------------------------------------------------------------------------- *)

(* the antecedent and the precondition of the theorem at the entry state *)

let HSEE_EE_PRE_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN HSEE_EE_FOOT_TAC THEN HSEE_PRE_FACTS_TAC THEN
  HSEE_FIELDS_TAC THEN hsee_facts_tac THEN
  REPEAT CONJ_TAC THEN hsee_ant_close;;

(* the goal of the contract after the successful write: the flight (the      *)
(* message in handshake.io, the trace extended), the frame                   *)

let HSEE_EE_STRUCT_TAC =
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `h:H` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
       CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
         CONJ_TAC THENL [hsee_keepo_tac; ALL_TAC] THEN
         EXISTS_TAC `ss:byte list` THEN EXISTS_TAC `tls_extensions es` THEN
         REPEAT CONJ_TAC]]]];
    HSEE_FRAME_TAC];;

(* bits 0 and 1 of the flags byte: the post of the theorem gives the flags   *)
(* byte as the old one if no extension was written, and with bit 2 cleared   *)
(* otherwise                                                                 *)

let hsee_flags_tac =
  hsl_with_asm (hsl_asm_is
    `read (memory :> bytes8 (word_add conn (word 1908))) s = fl`) (fun g ->
  hsl_with_asm (fun th ->
    try is_eq(concl th) &&
        lhand(concl th) =
        `read (memory :> bytes8 (word_add conn (word 1908))) s'`
    with _ -> false) (fun k ->
    REWRITE_TAC[g; k] THEN COND_CASES_TAC THEN
    REWRITE_TAC[S2N_HSEE_FLAGS_251]));;

let HSEE_EE_INV_TAC =
  REWRITE_TAC[S2N_HSL_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if hsl_is_app "tls_inv_abs" th && has_const_named "EvMsg" (concl th)
      then ACCEPT_TAC (REWRITE_RULE[tls_encrypted_extensions] th)
      else NO_TAC);
    hsee_ag_tac THEN hsee_rest_tac;
    hsee_stuffer_tac;
    HSEE_HIO_KEEP_TAC hsee_flags_tac];;

(* the event of the message in flight (F4) *)
let hsee_ee_ev_tac =
  REWRITE_TAC[S2N_HSEE_SEND_EV_EE; tls_encrypted_extensions] THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "tls_ev_event" th
    then ACCEPT_TAC(REWRITE_RULE[tls_encrypted_extensions] th)
    else NO_TAC);;

let HSEE_EE_SUCCESS_TAC =
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num->byte list` STRIP_ASSUME_TAC) THEN
  hsl_with_asm (hsl_is_app "s2n_hsl_int_core_nohio") (fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_hsl_int_core_nohio; tls_g_tr; tls_g_fl;
      tls_g_ss; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
      APPEND_NIL] th)) THEN
  hsee_scope_a THEN hsee_scope_c THEN
  HSEE_GAP2_TAC THEN hsee_ch_tac THEN hsee_b_tac THEN
  ABBREV_TAC (mk_eq(`es:tls_exts`,hsee_es_tm)) THEN
  hsee_shape_tac THEN hsee_legal_tac THEN hsee_inv_tac THEN hsee_inv_tac2 THEN
  hsee_kept64 1872 THEN hsee_kept32 1880 THEN hsee_kept32 1896 THEN
  hsee_kept32 1884 THEN hsee_kept8 1888 THEN
  hsee_kept64 1752 THEN hsee_kept32 1760 THEN hsee_kept32 1764 THEN
  hsee_kept8 1768 THEN hsee_kept32 1776 THEN hsee_kept32 1780 THEN
  hsee_kept32 1784 THEN hsee_kept8 1788 THEN
  hsee_kept32 2028 THEN hsee_kept32 2032 THEN hsee_kept32 2060 THEN
  hsee_kept32 1660 THEN hsee_kept64 1712 THEN hsee_kept32 1736 THEN
  hsee_kept32 1740 THEN hsee_kept32 1696 THEN hsee_kept32 1792 THEN
  hsee_kept64 1672 THEN hsee_kept32 1700 THEN
  hsee_hdr_tac THEN
  HSEE_EE_STRUCT_TAC THENL
   [REFL_TAC; hsee_io_tac; HSEE_EE_INV_TAC; hsee_ee_ev_tac;
    (* F5 (D1b-xv): the trace with the message has no HelloRetryRequest     *)
    (* with a cookie                                                        *)
    S2N_NC_NOTSH_TAC hsee_ee_ev_tac];;

(* the postcondition and the frame of the contract from those of the theorem *)

let HSEE_EE_POST_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  HSEE_EE_FOOT_TAC THEN HSEE_PRE_FACTS_TAC THEN HSEE_FIELDS_TAC THEN
  hsee_facts_tac THEN
  HSEE_POST_SIMP_TAC THEN HSEE_POST_FRAME_TAC THEN
  HSEE_POST_CONTAINED_TAC THEN HSEE_POST_HEAP_TAC THENL
   [HSEE_EE_SUCCESS_TAC; HSEE_POST_FAIL_TAC];;
