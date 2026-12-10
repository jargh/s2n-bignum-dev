(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_key_share_send_gen_kept_spec.ml, from  *)
(* the theorem of s2n_server_key_share_send_kept_spec.ml at the level of     *)
(* ensures (no simulation), as the proof of the statement for an ECDHE curve *)
(* in s2n_server_key_share_send_gen_proof.ml (whose lemmas and tactics it    *)
(* uses) is from the theorem of s2n_server_key_share_send_spec.ml.           *)
(*                                                                           *)
(* The ghost ss0 of the theorem is 0: the precondition s2n_kssg_kex_kept_    *)
(* gcc13_O2 gives the 24 bytes at conn + 832 as zero (and the 8 bytes at     *)
(* conn + 760 as zero, as the committed one). The postcondition              *)
(* s2n_kssg_kept_gcc13_O2 for the final state is that the 8 bytes and the 24 *)
(* bytes are zero in every state that has the same 440 bytes of the          *)
(* kex_params: they are sub-regions of those bytes (S2N_KSSKG_KEPT_BYTES),   *)
(* and the theorem says that they are zero at the final state.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_kept_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The 8 bytes at conn + 760 and the 24 bytes at conn + 832 of a state are   *)
(* determined by the 440 bytes of the kex_params of the connection that they *)
(* lie in.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSKG_SUB = prove
 (`!(a:int64) n k m (s:armstate) (s':armstate).
     k + m <= n /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(word_add a (word k),m)) s' =
         read (memory :> bytes(word_add a (word k),m)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`;
                 `read (memory :> bytes(a:int64,n)) (s:armstate)`;
                 `k:num`; `m:num`; `s:armstate`] S2N_KSSG_READ_PART) THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`;
                 `read (memory :> bytes(a:int64,n)) (s:armstate)`;
                 `k:num`; `m:num`; `s':armstate`] S2N_KSSG_READ_PART) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_KSSKG_KEPT_BYTES = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(word_add conn (word 592),440)) s' =
     read (memory :> bytes(word_add conn (word 592),440)) s
     ==> read (memory :> bytes64(word_add conn (word s2n_kss_hpe_pkey))) s' =
         read (memory :> bytes64(word_add conn (word s2n_kss_hpe_pkey))) s /\
         read (memory :> bytes(word_add conn (word 832),24)) s' =
         read (memory :> bytes(word_add conn (word 832),24)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`word_add conn (word 592):int64`; `440`; `168`; `8`;
                `s:armstate`; `s':armstate`] S2N_KSSKG_SUB) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  MP_TAC(SPECL [`word_add conn (word 592):int64`; `440`; `240`; `24`;
                `s:armstate`; `s':armstate`] S2N_KSSKG_SUB) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[S2N_KSSG_BYTES_WORD] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_KEPT_GCC13_O2 = prove
 (S2N_SERVER_KEY_SHARE_SEND_GEN_ECDHE_KEPT_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `kx:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("s2n_kssg_kex_kept_gcc13_O2",_),_ ->
        STRIP_ASSUME_TAC(REWRITE_RULE[s2n_kssg_kex_kept_gcc13_O2] th)
    | _ -> NO_TAC) THEN
  (* The ghosts of the theorem: the contents of the live blocks and of     *)
  (* AWS-LC's region at the state                                          *)
  MATCH_MP_TAC(INST_TYPE [`:int64#num->num`,`:B`; `:num`,`:D`]
    S2N_KSSG_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(c:int64#num->num) (m:num) (s:armstate).
      ALL (\blk. read (memory :> bytes blk) s = c blk)
          ((live:H->(int64#num)list) (h:H)) /\
      read (memory :> bytes(ka,kl)) s = m` THEN
  EXISTS_TAC
   `\(c:int64#num->num) (m:num). !bb. MEM bb blocks ==> c bb = cont bb` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `\blk:int64#num. read (memory :> bytes blk) s` THEN
    EXISTS_TAC `read (memory :> bytes(ka,kl)) s` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks`)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`cont':int64#num->num`; `m:num`] THEN
  BETA_TAC THEN DISCH_TAC THEN
  (* The two bytes at ckem + 14 of the state: the ghost pklen of the        *)
  (* theorem (the statement has them under ~(ckem = word 0) only)           *)
  MATCH_MP_TAC(INST_TYPE [`:int16`,`:B`; `:num`,`:D`]
    S2N_KSSG_ENSURES_CHOOSE) THEN
  EXISTS_TAC
   `\(x:int16) (y:num) (s:armstate).
      read (memory :> bytes16(word_add ckem
             (word s2n_kem__public_key_length))) s = x` THEN
  EXISTS_TAC `\(x:int16) (y:num). T` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`read (memory :> bytes16(word_add ckem
         (word s2n_kem__public_key_length))) s`; `0`] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`pk2:int16`; `y:num`] THEN
  BETA_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `kp:int64#H = (alloc:H->num->int64#H) (h:H) 0` THEN
  MP_TAC(SPECL
   [`conn:int64`; `out:int64`; `curve:int64`; `word 0:int64`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `eprefs:int64`; `ccurve:int64`;
    `cpkey:int64`; `ciana:int16`; `cnid:int32`; `ccs:byte`; `cgk:int64`;
    `skem:int64`; `kprefs:int64`; `cnt:byte`; `groups:int64`;
    `g:num->int64`; `ids:num->int16`; `word 0:int16`; `word 0:int64`;
    `ckg:int64`; `ckem:int64`; `pk2:int16`; `cpkdata:int64`;
    `cpksz:int32`; `word 0:int64`; `word 0:byte`; `word 0:int64`;
    `word 0:int32`; `word 0:int16`; `word 0:int16`; `[]:byte list`;
    `hcurve:int64`; `hnid:int32`; `hcs:byte`; `hgk:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `m:num`; `h:H`; `cont':int64#num->num`;
    `FST(kp:int64#H)`; `SND(kp:int64#H)`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`;
    `msf:int64`; `mmf:int64`; `cnf:int64`; `pif:int64`; `scf:int64`;
    `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`; `pff:int64`;
    `cff:int64`; `gef:int64`; `osf:int64`; `nrf:int64`; `enf:int64`;
    `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pub:num->num->byte list`; `kct:num->byte list->num->byte list`;
    `kss:num->byte list->num->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `0`]
   S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [(* The hypotheses of the theorem *)
    SUBGOAL_THEN
     `nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
        NONOVERLAPPING_TAC;
        NONOVERLAPPING_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> match t with
                Const("MEM",_) -> true | _ -> false)) (concl th) &&
         can (find_term (fun t -> match t with
                Const("contained",_) -> true | _ -> false)) (concl th)
      then
        ASSUME_TAC(REWRITE_RULE[MEM] (SPEC `curve:int64,32` th)) THEN
        ASSUME_TAC S2N_KSSG_FIRST_PAGE
      else NO_TAC) THEN
    MP_TAC(SPEC `conn:int64` S2N_KSSG_CONN_NULL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[ALL; ALLPAIRS; PAIR; VAL_WORD_0] THEN
    REPEAT(CONJ_TAC ORELSE DISCH_TAC) THEN S2N_KSSG_MP_TAC THEN
    S2N_KSSG_SIDE_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN CONJ_TAC THENL
   [(* The frame *)
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_KSSG_FRAME_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  FIRST_ASSUM(fun th ->
    let _,[_;p;q;_] = strip_comb(concl th) in
    MAP_EVERY EXISTS_TAC [p; q]) THEN
  REPEAT CONJ_TAC THENL
   [(* The precondition *)
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                  `hwm:int32`; `fl:byte`; `s:armstate`] S2N_KSSG_KEX_READ) THEN
    ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_forall c &&
         can (find_term (fun t -> t = `word_add conn (word 832):int64`)) c
      then MP_TAC(SPEC `s:armstate` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "s2n_kssg_kex_gcc13_O2")) (concl th)
      then MP_TAC(SPEC `s:armstate`
             (REWRITE_RULE[s2n_kssg_kex_gcc13_O2] th))
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "aligned_bytes_loaded")) (concl th)
      then MP_TAC(SPEC `s:armstate` th) else NO_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__state_machine))) s = sm /\
      read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__handshake_type))) s = htype /\
      read (memory :> bytes32(word_add conn
        (word s2n_connection__handshake__message_number))) s = mn /\
      read (memory :> bytes64(word_add conn
        (word s2n_connection__config))) s = config /\
      read (memory :> bytes64(word_add conn
        (word s2n_connection__security_policy_override))) s = override`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN S2N_KSSG_FIELD_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `ckem:int64 = word 0` then SUBST_ALL_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    (* The postcondition *)
    X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `ALL (\blk. read (memory :> bytes blk) s = c blk) l`) (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `!bb. MEM bb blocks ==> c bb = d bb`) (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `!b. MEM b blocks ==> MEM b l`) (concl th))) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
      EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `read (memory :> bytes(word_add conn (word 592),440)) s` THEN
      REWRITE_TAC[s2n_kssg_kept_gcc13_O2] THEN
      X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                   S2N_KSSKG_KEPT_BYTES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_CASES_TAC `read X0 s = word 0` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN REWRITE_TAC[S2N_KSSG_W0] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN FIRST
       [REWRITE_TAC[WORD_ADD; WORD_VAL] THEN NO_TAC;
        AP_TERM_TAC THEN ARITH_TAC;
        EXISTS_TAC `tls_key_share_server
                     (ciana,(pub:num->num->byte list) (val(cnid:int32))
                            (k:num))` THEN
        ASM_REWRITE_TAC[S2N_KSSG_LENGTH_ENTRY] THEN
        EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]];
    FIRST_ASSUM ACCEPT_TAC]);;
