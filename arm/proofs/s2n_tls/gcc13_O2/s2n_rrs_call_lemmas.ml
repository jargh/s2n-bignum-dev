(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* LEMMAS OF THE CALL OF s2n_read_full_record IN THE READ DRIVER FOR THE     *)
(* FRAME OF THE CALLEE OF THE PIECE S2N_RIO_RD_SPECIAL (the statement of     *)
(* s2n_read_full_record_prefix_spec.ml, whose frame, when the record is not  *)
(* an SSLv2 one, is the registers, the stack window of the callee below the  *)
(* frame of the driver, the thread-local block, the connection, the          *)
(* sequence number and the MAC state of the record parse, the region of      *)
(* AWS-LC, the region of the callbacks, the location of errno, the flag      *)
(* isSSLv2 on the stack of the driver and the regions of the allocator with  *)
(* the connection, the configuration and the crypto parameters carved out).  *)
(*                                                                           *)
(*  - S2N_RRS_ENVF: the apartness and the allocator facts of the hypotheses  *)
(*    of the driver;                                                         *)
(*  - S2N_RRS_AFTER: what the frame keeps of the state of the driver: the    *)
(*    loaded code, the library region, the data segment, the four words      *)
(*    saved on the stack of the driver and the registers x24 to x28;         *)
(*  - S2N_RRS_FRAME_INSIDE: the frame of the callee is inside the frame of   *)
(*    the driver;                                                            *)
(*  - S2N_RRS_PEND: the bytes pending in the connection when fewer than five *)
(*    are, as the header bytes and the unread bytes of the input buffer.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_glue_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_spec.ml";;

(* ----------------------------------------------------------------------- *)
(* The environment of the driver.                                          *)
(* ----------------------------------------------------------------------- *)

let rrs_env_hyp = hd(conjuncts s2n_rio_hyps);;

let rrs_envf_concl =
 `s2n_srv_apart_stack (pc:num) (sk:num) 130832 (stackpointer:int64)
    (tlsb:int64) (ea:int64) (el:num) (ka:int64) (kl:num) (blocked:int64)
    (io:int64) (iol:num) (eloc:int64) (regions:(int64#num)list) /\
  s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
  sk + 130832 <= val stackpointer /\
  allocator_model regions (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H) /\
  ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions`;;

let rrs_envf_stmt =
  list_mk_forall(frees rrs_env_hyp, mk_imp(rrs_env_hyp, rrs_envf_concl));;

let S2N_RRS_ENVF = prove(rrs_envf_stmt,
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_srv_env_stack] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;


let S2N_RRS_ZERO_APART = prove
 (`!pc (tlsb:int64) (ea:int64) el (ka:int64) kl (io:int64) iol (eloc:int64)
    (regions:(int64#num)list).
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions
     ==> ALL (nonoverlapping (word 0:int64,1)) regions`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_apart_fixed; ALLPAIRS; ALL] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_RRS_ALL_SUB THEN
  MAP_EVERY EXISTS_TAC [`word 0:int64`; `4096`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RRS_CONT_PREFIX THEN ARITH_TAC);;

(* the status of the record is 0 at the entry of the callee (the head        *)
(* invariant has it)                                                         *)

let s2n_rrs_isv0_stmt =
  list_mk_forall(s2n_rio_vars @ [`s:armstate`],
    mk_imp(s2n_rio_hyps, mk_imp(mk_conj(s2n_rrs_mid_t,s2n_rrs_case_t),
      `read (memory :> bytes32 (word_add conn (word 1792))) s = word 0`)));;

let S2N_RRS_ISV0 = prove(s2n_rrs_isv0_stmt,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "s2n_drv_head")) (concl th)
    then MP_TAC(MATCH_MP S2N_RRS_HEAD_TIES th) else NO_TAC) THEN
  REWRITE_TAC[s2n_srv_in_status] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* The bytes that the callee keeps (the region apart from its frame).      *)
(* ----------------------------------------------------------------------- *)

let S2N_RRS_APART_X = prove
 (`!(a:int64) k (w1:int64) w1n (tlsb:int64) (conn:int64) (p:int64)
    (seqp:int64) (mac:int64) (ka:int64) kl (io:int64) iol (eloc:int64)
    (ssl2:int64) (regions:(int64#num)list) (bl:(int64#num)list).
    nonoverlapping (a,k) (w1,w1n) /\ nonoverlapping (a,k) (ssl2,4) /\
    nonoverlapping (a,k) (tlsb,36) /\
    nonoverlapping (a,k) (ka,kl) /\ nonoverlapping (a,k) (io,iol) /\
    nonoverlapping (a,k) (eloc,4) /\ ALL (nonoverlapping (a,k)) regions /\
    EX (contained (conn,4280)) regions /\ EX (contained (p,952)) regions /\
    contained (seqp,8) (p,952) /\ contained (mac,432) (p,952) /\
    ALL (nonoverlapping (word 0,1)) regions /\ s2n_hsee_carves_ok bl
    ==> ALL (nonoverlapping (a,k))
          [w1,w1n; tlsb,36; conn,4280; seqp,8; mac,432; ka,kl; io,iol;
           eloc,4; ssl2,4] /\
        ALL (nonoverlapping (a,k)) (s2n_hsee_carves bl regions)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RRS_ALL_EX_NOV THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_RRS_NOV_SUB THEN EXISTS_TAC `p:int64` THEN
      EXISTS_TAC `952` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_RRS_ALL_EX_NOV THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_RRS_NOV_SUB THEN EXISTS_TAC `p:int64` THEN
      EXISTS_TAC `952` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_RRS_ALL_EX_NOV THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN ASM_REWRITE_TAC[]]);;

let S2N_RRS_KEEPS = prove
 (`!(a:int64) k (ga:int64) gk (sp2:int64) skh cbw (tlsb:int64) (conn:int64)
    (p:int64) (seqp:int64) (mac:int64) (ka:int64) kl (io:int64) iol
    (eloc:int64) (ssl2:int64) (regions:(int64#num)list)
    (bl:(int64#num)list).
    contained (a,k) (ga,gk) /\
    nonoverlapping (ga,gk)
      (word_sub sp2 (word (skh + 4368 + cbw)),skh + 4368 + cbw) /\
    nonoverlapping (ga,gk) (ssl2,4) /\ nonoverlapping (ga,gk) (tlsb,36) /\
    nonoverlapping (ga,gk) (ka,kl) /\ nonoverlapping (ga,gk) (io,iol) /\
    nonoverlapping (ga,gk) (eloc,4) /\ ALL (nonoverlapping (ga,gk)) regions /\
    EX (contained (conn,4280)) regions /\ EX (contained (p,952)) regions /\
    contained (seqp,8) (p,952) /\ contained (mac,432) (p,952) /\
    ALL (nonoverlapping (word 0,1)) regions /\ s2n_hsee_carves_ok bl
    ==> !(s:armstate) (s':armstate).
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r)
            [word_sub sp2 (word (skh + 4368 + cbw)),skh + 4368 + cbw;
             tlsb,36; conn,4280; seqp,8; mac,432; ka,kl; io,iol; eloc,4;
             ssl2,4])) ,,
          MAYCHANGE (MAP (\r. memory :> bytes r)
                         (s2n_hsee_carves bl regions))) s s'
         ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (nonoverlapping (a:int64,k)) regions` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_ALL_SUB THEN
    MAP_EVERY EXISTS_TAC [`ga:int64`; `gk:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (a:int64,k)
      (word_sub sp2 (word (skh + 4368 + cbw)),skh + 4368 + cbw) /\
    nonoverlapping (a:int64,k) (ssl2,4) /\
    nonoverlapping (a:int64,k) (tlsb,36) /\
    nonoverlapping (a:int64,k) (ka,kl) /\
    nonoverlapping (a:int64,k) (io,iol) /\
    nonoverlapping (a:int64,k) (eloc,4)`
   ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_RRS_NOV_VIA THEN
    MAP_EVERY EXISTS_TAC [`ga:int64`; `gk:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`;
                 `[word_sub (sp2:int64) (word (skh + 4368 + cbw)),
                   skh + 4368 + cbw;
                   tlsb:int64,36; conn:int64,4280; seqp:int64,8;
                   mac:int64,432; ka:int64,kl; io:int64,iol; eloc:int64,4;
                   ssl2:int64,4]`;
                 `s2n_hsee_carves bl (regions:(int64#num)list)`]
                S2N_RRS_K0G) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`a:int64`; `k:num`;
                  `word_sub sp2 (word (skh + 4368 + cbw)):int64`;
                  `skh + 4368 + cbw`; `tlsb:int64`; `conn:int64`; `p:int64`;
                  `seqp:int64`; `mac:int64`; `ka:int64`; `kl:num`; `io:int64`;
                  `iol:num`; `eloc:int64`; `ssl2:int64`;
                  `regions:(int64#num)list`; `bl:(int64#num)list`]
                 S2N_RRS_APART_X) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ----------------------------------------------------------------------- *)
(* What the frame keeps of the state of the driver.                        *)
(* ----------------------------------------------------------------------- *)

let s2n_rrs_c0_tm =
 `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r)
     [word_sub (word_sub (stackpointer:int64) (word 112))
        (word (sk + 4368 + cbw)),sk + 4368 + cbw;
      tlsb:int64,36; conn:int64,4280; seqp:int64,8; mac:int64,432;
      ka:int64,kl; io:int64,iol; eloc:int64,4;
      word_sub stackpointer (word 36),4])) ,,
   MAYCHANGE (MAP (\r. memory :> bytes r)
                   (s2n_hsee_carves bl (regions:(int64#num)list))))
   (s:armstate) (s':armstate)`;;

let s2n_rrs_keep_stmt a k =
  subst [a,`a:int64`; k,`k:num`]
   (mk_forall(`s:armstate`,mk_forall(`s':armstate`,
     mk_imp(s2n_rrs_c0_tm,
       `read (memory :> bytes(a:int64,k:num)) s' =
        read (memory :> bytes(a,k)) s`))));;

(* one target: ga,gk is its region, whose atoms are proved by MESON *)

let s2n_rrs_keep_tac a k ga gk =
  SUBGOAL_THEN (s2n_rrs_keep_stmt a k) ASSUME_TAC THENL
   [MP_TAC(SPECL [a; k; ga; gk; `word_sub (stackpointer:int64) (word 112)`;
                  `sk:num`; `cbw:num`; `tlsb:int64`; `conn:int64`;
                  `p:int64`; `seqp:int64`; `mac:int64`; `ka:int64`;
                  `kl:num`; `io:int64`; `iol:num`; `eloc:int64`;
                  `word_sub (stackpointer:int64) (word 36)`;
                  `regions:(int64#num)list`; `bl:(int64#num)list`]
                 S2N_RRS_KEEPS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             ASM_MESON_TAC[NONOVERLAPPING_SYM; S2N_RRS_NOV_VIA;
                           CONTAINED_REFL]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_RRS_AFTER_STMT =
 `!pc sk cbw (stackpointer:int64) (tlsb:int64) (ea:int64) el (ka:int64) kl
   (blocked:int64) (io:int64) iol (eloc:int64) (regions:(int64#num)list)
   (bl:(int64#num)list) (conn:int64) (p:int64) (seqp:int64) (mac:int64).
    s2n_srv_apart_stack pc sk 130832 stackpointer tlsb ea el ka kl blocked
      io iol eloc regions /\
    s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
    sk + 130832 <= val stackpointer /\ (256 <= cbw /\ cbw <= 120000) /\
    EX (contained (conn,4280)) regions /\ EX (contained (p,952)) regions /\
    contained (seqp,8) (p,952) /\ contained (mac,432) (p,952) /\
    s2n_hsee_carves_ok bl
    ==> !(s:armstate) (s':armstate).
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r)
            [word_sub (word_sub stackpointer (word 112))
               (word (sk + 4368 + cbw)),sk + 4368 + cbw;
             tlsb,36; conn,4280; seqp,8; mac,432; ka,kl; io,iol; eloc,4;
             word_sub stackpointer (word 36),4])) ,,
          MAYCHANGE (MAP (\r. memory :> bytes r)
                         (s2n_hsee_carves bl regions))) s s'
         ==> (aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc
              ==> aligned_bytes_loaded s' (word pc)
                    s2n_tls_libs2n_gcc13_O2_mc) /\
             read (memory :> bytes(ea,el)) s' =
             read (memory :> bytes(ea,el)) s /\
             read (memory :> bytes(word(pc + 1016080),205832)) s' =
             read (memory :> bytes(word(pc + 1016080),205832)) s /\
             read (memory :> bytes64 (word_sub stackpointer (word 112))) s' =
             read (memory :> bytes64 (word_sub stackpointer (word 112))) s /\
             read (memory :> bytes64 (word_sub stackpointer (word 104))) s' =
             read (memory :> bytes64 (word_sub stackpointer (word 104))) s /\
             read (memory :> bytes64 (word_sub stackpointer (word 96))) s' =
             read (memory :> bytes64 (word_sub stackpointer (word 96))) s /\
             read (memory :> bytes64 (word_sub stackpointer (word 88))) s' =
             read (memory :> bytes64 (word_sub stackpointer (word 88))) s /\
             read X24 s' = read X24 s /\ read X25 s' = read X25 s /\
             read X26 s' = read X26 s /\ read X27 s' = read X27 s /\
             read X28 s' = read X28 s`;;

let S2N_RRS_AFTER = prove(S2N_RRS_AFTER_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_apart_stack; s2n_srv_apart_fixed; ALL_APPEND; ALL;
              ALLPAIRS; APPEND] THEN
  STRIP_TAC THEN
  (* containments in the window of the function *)
  SUBGOAL_THEN
   `contained (word_sub (word_sub (stackpointer:int64) (word 112))
                 (word (sk + 4368 + cbw)),sk + 4368 + cbw)
      (word_sub stackpointer (word (sk + 130832)),sk + 130832)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_WIN_CONT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word 36),4)
      (word_sub stackpointer (word (sk + 130832)),sk + 130832)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word 112),32)
      (word_sub stackpointer (word (sk + 130832)),sk + 130832)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun j ->
    SUBGOAL_THEN
      (subst [mk_small_numeral j,`j:num`]
        `contained (word_sub (stackpointer:int64) (word j),8)
           (word_sub stackpointer (word 112),32)`)
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_RRS_WIN_CONT3 THEN ASM_ARITH_TAC; ALL_TAC])
    [112; 104; 96; 88] THEN
  (* the block G of the four saved words *)
  SUBGOAL_THEN
   `nonoverlapping (word_sub (stackpointer:int64) (word 112),32)
      (word_sub (word_sub stackpointer (word 112)) (word (sk + 4368 + cbw)),
       sk + 4368 + cbw)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_NOV_ADJ THEN
    MP_TAC(SPECL [`stackpointer:int64`; `112`] S2N_RRS_VAL_SUB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_sub (stackpointer:int64) (word 112),32)
      (word_sub stackpointer (word 36),4)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_NOV_STK THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word 0:int64,1)) regions` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_ALL_SUB THEN
    MAP_EVERY EXISTS_TAC [`word 0:int64`; `4096`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_RRS_CONT_PREFIX THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_sub (stackpointer:int64) (word 112),32))
      regions` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_ALL_SUB THEN
    EXISTS_TAC `word_sub (stackpointer:int64) (word (sk + 130832))` THEN
    EXISTS_TAC `sk + 130832` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the keep facts *)
  s2n_rrs_keep_tac `word pc:int64` `846976` `word pc:int64` `846976` THEN
  s2n_rrs_keep_tac `word(pc + 1016080):int64` `205832`
                   `word(pc + 1016080):int64` `205832` THEN
  s2n_rrs_keep_tac `ea:int64` `el:num` `ea:int64` `el:num` THEN
  MAP_EVERY (fun j ->
    s2n_rrs_keep_tac
      (subst [mk_small_numeral j,`j:num`]
        `word_sub (stackpointer:int64) (word j)`) `8`
      `word_sub (stackpointer:int64) (word 112)` `32`)
    [112; 104; 96; 88] THEN
  (* the registers X24 to X28 *)
  MAP_EVERY (fun c ->
    let th = ISPECL [c;
        `[word_sub (word_sub (stackpointer:int64) (word 112))
            (word (sk + 4368 + cbw)),sk + 4368 + cbw;
          tlsb:int64,36; conn:int64,4280; seqp:int64,8; mac:int64,432;
          ka:int64,kl; io:int64,iol; eloc:int64,4;
          word_sub stackpointer (word 36),4]`;
        `s2n_hsee_carves bl (regions:(int64#num)list)`] S2N_RRS_K0RG in
    let th' = MP th (prove(lhand(concl th),REWRITE_TAC[])) in
    ASSUME_TAC th')
    [`X24`; `X25`; `X26`; `X27`; `X28`] THEN
  X_GEN_TAC `s:armstate` THEN X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  W(fun (asl,w) ->
    let c0 = snd(hd asl) in
    let ths = mapfilter (fun (_,th) ->
      MP (SPECL [`s:armstate`; `s':armstate`] th) c0) (tl asl) in
    MAP_EVERY ASSUME_TAC ths) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC S2N_RRS_LOADED_KEPT THEN
    EXISTS_TAC `s:armstate` THEN
    ASM_REWRITE_TAC[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[S2N_RRS_B64]; ASM_REWRITE_TAC[S2N_RRS_B64];
    ASM_REWRITE_TAC[S2N_RRS_B64]; ASM_REWRITE_TAC[S2N_RRS_B64];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;


(* ----------------------------------------------------------------------- *)
(* The frame of the callee is inside the frame of the driver.              *)
(* ----------------------------------------------------------------------- *)

let S2N_RRS_MAP_SUBSUMED = prove
 (`!(l:(int64#num)list) (R:(int64#num)list).
     ALL (\r. EX (contained r) R) l
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) l) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) R)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ALL; MAP; MAYCHANGE_REGIONS_ID; ETA_AX] THEN
    GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE] THEN MATCH_ACCEPT_TAC MAYCHANGE_REGIONS_ID;
    X_GEN_TAC `R:(int64#num)list` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    REWRITE_TAC[MAP; MAYCHANGE] THEN
    MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
    REWRITE_TAC[MAYCHANGE_REGIONS_IDEMPOT] THEN CONJ_TAC THENL
     [UNDISCH_TAC `EX (contained (h:int64#num)) (R:(int64#num)list)` THEN
      SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
      MATCH_ACCEPT_TAC MAYCHANGE_REGIONS_SUBSUMED;
      FIRST_X_ASSUM(MP_TAC o SPEC `R:(int64#num)list`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[MAP; MAYCHANGE]]]]);;

(* the leaf for MAP regions2 subsumed by MAP regions *)
let S2N_RRS_C0_SUB_STMT =
 `!sp2 skh cbw tlsb conn seqp mac ka kl io iol eloc ssl2
    (regions2:(int64#num)list) (stackpointer:int64) sk
    (regions:(int64#num)list).
    EX (contained (conn:int64,4280)) regions /\
    EX (contained (seqp:int64,8)) regions /\
    EX (contained (mac:int64,432)) regions /\
    ALL (\r. EX (contained r) regions) regions2 /\
    contained (word_sub (sp2:int64) (word (skh + 4368 + cbw)),
               skh + 4368 + cbw)
              (word_sub stackpointer (word (sk + 130832)),sk + 130832) /\
    contained (ssl2:int64,4)
              (word_sub stackpointer (word (sk + 130832)),sk + 130832)
    ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
         (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r)
           [word_sub sp2 (word (skh + 4368 + cbw)),skh + 4368 + cbw;
            tlsb:int64,36; conn,4280; seqp,8; mac,432; ka:int64,kl;
            io:int64,iol; eloc:int64,4; ssl2,4])) ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) regions2))
        subsumed
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
         MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29;
                    X30; SP] ,,
         MAYCHANGE [memory :> bytes(word_sub stackpointer
                                      (word (sk + 130832)),sk + 130832);
                    memory :> bytes(tlsb,36); memory :> bytes(ka,kl);
                    memory :> bytes(io,iol); memory :> bytes(eloc,4)] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;
let S2N_RRS_SUBSUMED_LEAF_TAC3 =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ALLOC_CONTAINED_TAC ORELSE
     S2N_RRS_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC S2N_RRS_MAP_SUBSUMED THEN ASM_REWRITE_TAC[] THEN
     NO_TAC) ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;
let S2N_RRS_ALLOC_SUBSUMED_TAC3 idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RRS_SUBSUMED_LEAF_TAC3 g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RRS_C0_SUB = prove(S2N_RRS_C0_SUB_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID])) THEN
  W(fun (asl,w) ->
    S2N_RRS_ALLOC_SUBSUMED_TAC3 (S2N_HSL_FRAME_IDEMPOT_RULE (rand w))));;

let S2N_RRS_FRAME_INSIDE_STMT =
 `!sk cbw (stackpointer:int64) (tlsb:int64) (ka:int64) kl (io:int64) iol
   (eloc:int64) (regions:(int64#num)list) (bl:(int64#num)list)
   (conn:int64) (p:int64) (seqp:int64) (mac:int64).
    sk + 130832 <= val stackpointer /\ (256 <= cbw /\ cbw <= 120000) /\
    ALL (nonoverlapping (word 0:int64,1)) regions /\
    EX (contained (conn,4280)) regions /\ EX (contained (p,952)) regions /\
    contained (seqp,8) (p,952) /\ contained (mac,432) (p,952) /\
    s2n_hsee_carves_ok bl
    ==> !(s:armstate) (s':armstate).
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r)
            [word_sub (word_sub stackpointer (word 112))
               (word (sk + 4368 + cbw)),sk + 4368 + cbw;
             tlsb,36; conn,4280; seqp,8; mac,432; ka,kl; io,iol; eloc,4;
             word_sub stackpointer (word 36),4])) ,,
          MAYCHANGE (MAP (\r. memory :> bytes r)
                         (s2n_hsee_carves bl regions))) s s'
         ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18] ,,
              MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                         X29; X30; SP] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer
                                           (word (sk + 130832)),
                                         sk + 130832);
                         memory :> bytes(tlsb,36); memory :> bytes(ka,kl);
                         memory :> bytes(io,iol); memory :> bytes(eloc,4)] ,,
              MAYCHANGE (MAP (\r. memory :> bytes r) regions)) s s'`;;

let S2N_RRS_FRAME_INSIDE = prove(S2N_RRS_FRAME_INSIDE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_sub (stackpointer:int64) (word 112)`; `sk:num`;
                `cbw:num`; `tlsb:int64`; `conn:int64`; `seqp:int64`;
                `mac:int64`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `eloc:int64`; `word_sub (stackpointer:int64) (word 36)`;
                `s2n_hsee_carves bl (regions:(int64#num)list)`;
                `stackpointer:int64`; `sk:num`;
                `regions:(int64#num)list`] S2N_RRS_C0_SUB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_RRS_EX_TRANS THEN
      MAP_EVERY EXISTS_TAC [`p:int64`; `952`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_RRS_EX_TRANS THEN
      MAP_EVERY EXISTS_TAC [`p:int64`; `952`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_HSEE_CARVES_ALL_EX THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_RRS_WIN_CONT THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[subsumed] THEN DISCH_THEN ACCEPT_TAC);;


(* ----------------------------------------------------------------------- *)
(* The pending input of the connection.                                    *)
(* ----------------------------------------------------------------------- *)

let S2N_RRS_PEND_PURE = prove
 (`!(a:byte list) (b:byte list) (c:byte list) (hw:num) (rest:byte list).
     LENGTH a = hw /\ APPEND a (if hw = 5 then b else c) = rest /\
     LENGTH rest < 5
     ==> hw < 5 /\ rest = APPEND a c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) &&
                     rand(concl th) = `rest:byte list`)) THEN
  SUBGOAL_THEN `hw < 5` ASSUME_TAC THENL
   [UNDISCH_TAC
      `LENGTH(APPEND (a:byte list) (if hw = 5 then b else c)) < 5` THEN
    REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(hw = 5)` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let s2n_rrs_pend_stmt =
 `!(conn:int64) (rest:byte list) (s:armstate) (hwc:int32) (bdata:int64)
    (brc:int32) (bwc:int32) (hb:byte list) (ub:byte list).
     s2n_srv_pending_in conn s = rest /\ LENGTH rest < 5 /\
     hwc = read (memory :> bytes32 (word_add conn (word 1660))) s /\
     bdata = read (memory :> bytes64 (word_add conn (word 1672))) s /\
     brc = read (memory :> bytes32 (word_add conn (word 1696))) s /\
     bwc = read (memory :> bytes32 (word_add conn (word 1700))) s /\
     hb = read (memory :> bytelist (word_add conn (word 1624),val hwc)) s /\
     ub = read (memory :> bytelist (word_add bdata (word (val brc)),
                                    val bwc - val brc)) s
     ==> val hwc < 5 /\ rest = APPEND hb ub /\
         LENGTH rest = val hwc + (val bwc - val brc)`;;

let S2N_RRS_PEND = prove(s2n_rrs_pend_stmt,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) && not(lhs(concl th) = `rest:byte list`)))) THEN
  W(fun (asl,w) ->
    let th0 = snd(find (fun (_,th) ->
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "s2n_srv_pending_in"))
          (concl th)) asl) in
    let th1 = REWRITE_RULE[s2n_srv_pending_in; LET_DEF; LET_END_DEF] th0 in
    let (app,rest) = dest_eq(concl th1) in
    let (_,[a;ite]) = strip_comb app in
    let (c,(b,cc)) = dest_cond ite in
    let hw = lhand c in
    let (ad,n) = dest_pair(rand(rand(rand(rator a)))) in
    let lena = SPECL [ad; n; rand a] S2N_RRS_LENGTH_BYTELIST in
    ASSUME_TAC th1 THEN
    STRIP_ASSUME_TAC(MP (ISPECL [a;b;cc;hw;rest] S2N_RRS_PEND_PURE)
              (CONJ lena
                (CONJ th1 (ASSUME `LENGTH(rest:byte list) < 5`))))) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; S2N_RRS_LENGTH_BYTELIST]);;
