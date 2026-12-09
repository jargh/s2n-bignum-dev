(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF THE TIMING CHECKPOINT AFTER A SEND HANDLER, shared by the     *)
(* proofs of the label lemmas S2N_IMW_L848 and S2N_IMW_L848C of              *)
(* s2n_negotiate_impl_write_spec.ml (offsets 848 to 916 of                   *)
(* s2n_negotiate_impl).                                                      *)
(*                                                                           *)
(* The code tests the result of the send handler (not negative), loads the   *)
(* state machine, the handshake type and the message number of the           *)
(* connection, takes the message type of the entry of the table of           *)
(* handshakes at the position (the TLS 1.3 table: the state machine is 2),   *)
(* the pointer to the name of that message type in the table of names, and   *)
(* the mode byte of the connection, and calls s2n_event_checkpoint_send(conn,*)
(* name, mode). The callback of the configuration is NULL by the invariant,  *)
(* so that the call returns 0 and writes only its stack frame; the name is   *)
(* not NULL because the loader sets all the slots of the table of names.     *)
(* The facts that the call needs are derived at the entry state:             *)
(*  - from the invariant inside a call (s2n_srv_inv_send_in): the parts, the *)
(*    fields (the position), the configuration, the environment;             *)
(*  - the slot of the table of names: not NULL (S2N_IMX_NAMES_AT, from the   *)
(*    relocations of the environment), as a fact about a ghost, so that the  *)
(*    load has a register fact;                                              *)
(*  - the kept values of out (S2N_IMX_KEEPO_TAC): its cursors are 0.         *)
(*                                                                           *)
(* The invariant between calls (s2n_drv_inv) has four parts that the         *)
(* invariant inside a call (s2n_srv_inv_send_in) does not: the head          *)
(* condition of the abstract state, the pending input as the invariant       *)
(* between calls states it, the relation of the cursors of the input and the *)
(* position after the first hello. They are the conjunct s2n_imw_drvonly of  *)
(* the spec file, which the preconditions of the label lemmas and of the     *)
(* lift of s2n_handshake_finish_header have after s2n_srv_inv_send_in;       *)
(* S2N_IMX_SINV_DRV is the pure bridge from the invariant inside a call to   *)
(* the invariant between calls.                                              *)
(*                                                                           *)
(* ASSUMED here: S2N_IMX_ENV_BLIND_AUX, the blindness of the extra conjunct, *)
(* the message in handshake.io and the kept values of out to the stack       *)
(* window of the pass, the TLS block, *blocked and errno (the statement of   *)
(* S2N_IMW_ENV_BLIND_SINV for those three predicates): the call of the       *)
(* checkpoint sits between the entry of a label lemma and the call of the    *)
(* lift, whose precondition needs them at the call state; and             *)
(* S2N_IMX_FLIGHT_LEN, the legality of the message in flight (its body fits  *)
(* the 24-bit length field), a premise of the first.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_checkpoint_send_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* THE PARTS OF s2n_drv_inv THAT s2n_srv_inv_send_in DOES NOT HAVE (the      *)
(* head condition of the abstract state, the pending input as the invariant  *)
(* between calls states it, the relation of the cursors of the input and the *)
(* position after the first hello) as one conjunct, and the bridge from the  *)
(* invariant inside a call to the invariant between calls.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_IMX_SINV_DRV = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_imw_drvonly P cfg conn g s /\
     s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s /\
     (tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs conn s) /\
     s2n_srv_fl_pos conn (tls_g_tr g) (tls_g_fl g) s
     ==> s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
           cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_inv_send_in; s2n_imw_drvonly; s2n_drv_inv; s2n_drv_core;
              s2n_drv_mem; s2n_srv_mem_in; s2n_drv_int_core; s2n_srv_int_core;
              s2n_drv_secrets] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The invariant inside a call (s2n_srv_inv_send_in): the parts that the     *)
(* call of the checkpoint needs.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_IMX_SINV_PARTS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> tls_inv_abs P cfg g /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
         s2n_srv_env pc imp hs12 sm12 s /\
         s2n_srv_fields_in conn (tls_g_tr g) s /\
         s2n_cfg_ok pc conn s /\
         s2n_srv_heap conn live h s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_inv_send_in; s2n_srv_mem_in] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMX_SINV_CONFIG = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g (s:armstate).
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s,
              s2n_config_size) (live h) /\
         read (memory :> bytes64
           (word_add (read (memory :> bytes64
                       (word_add conn (word s2n_connection__config))) s)
                     (word s2n_config__on_timing_checkpoint_cb))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_inv_send_in; s2n_srv_mem_in; s2n_srv_int_core;
              s2n_int_heap; s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the names of the message types (the table message_names of the image at   *)
(* offset 0xf99e0, 21 pointers set by the loader) are not NULL               *)
let S2N_IMX_NAMES_NONNULL = prove
 (`!pc imp hs12 sm12 (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s /\ pc + 846976 <= 2 EXP 64
     ==> !e. e < 21
             ==> ~(read (memory :> bytes64 (word(pc + 1022432 + 8 * e))) s =
                   word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at
             [0xf99e0; 0xf99e8; 0xf99f0; 0xf99f8; 0xf9a00; 0xf9a08; 0xf9a10;
              0xf9a18; 0xf9a20; 0xf9a28; 0xf9a30; 0xf9a38; 0xf9a40; 0xf9a48;
              0xf9a50; 0xf9a58; 0xf9a60; 0xf9a68; 0xf9a70; 0xf9a78; 0xf9a80])
           th))
    else NO_TAC) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_IMW_WORD_NONNULL THEN ASM_ARITH_TAC);;

(* the facts of the invariant inside a call at the entry state: the parts,  *)
(* the facts of the fields, the configuration and the environment            *)
let S2N_IMX_SFACTS_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_srv_inv_send_in" (concl th) &&
      rand(concl th) = `s0:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMX_SINV_PARTS inv) in
    let absth = el 0 parts and inpth = el 1 parts and outth = el 2 parts
    and envth = el 3 parts and fieldsth = el 4 parts and cfgth = el 5 parts
    and heapth = el 6 parts in
    let facts = CONJUNCTS(MATCH_MP S2N_IMW_FIELDS_FACTS fieldsth) @
                CONJUNCTS(MATCH_MP S2N_IMW_CFG_FACTS cfgth) @
                CONJUNCTS(MATCH_MP S2N_IMW_ENV_FACTS envth) @
                CONJUNCTS(MATCH_MP S2N_IMW_ENV_GOT envth) in
    MAP_EVERY ASSUME_TAC ([absth; inpth; outth; envth; heapth] @ facts));;

let S2N_IMX_SCONFIG_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_srv_inv_send_in" (concl th) &&
      rand(concl th) = `s0:armstate`) asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP S2N_IMX_SINV_CONFIG inv)));;

let S2N_IMX_SGOT_CLOCK_TAC =
  W(fun (asl,w) ->
    let envth = snd(find (fun (_,th) ->
      concl th = `s2n_srv_env pc imp hs12 sm12 s0`) asl) in
    ASSUME_TAC(MATCH_MP S2N_IMW_ENV_GOT_CLOCK envth)) THEN
  S2N_PCREL_MEMORY_TAC;;

let S2N_IMX_VALW32 = prove
 (`!n. n < 4294967296 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

(* the entry of the table of handshakes at the position of the connection:  *)
(* the memory fact for the load of the message type (offset 904) at the      *)
(* state st, in the form of the address that the code computes               *)
let S2N_IMX_ENTRY_TAC (st:term) =
  let sub tm = vsubst [st,`s:armstate`] tm in
  let bound_tac (tm,eqtm) =
    FIRST_ASSUM(fun th ->
      if concl th = tm then
        FIRST_ASSUM(fun e ->
          if concl e = eqtm then MP_TAC(REWRITE_RULE[e] th) else NO_TAC)
      else NO_TAC) THEN
    ARITH_TAC in
  SUBGOAL_THEN `val(word t0:int32) < 256 /\ val(word m0:int32) < 32`
    ASSUME_TAC THENL
   [CONJ_TAC THENL
     [bound_tac (sub `val(read (memory :> bytes32 (word_add conn
                               (word 2028))) s) < 256`,
                 sub `read (memory :> bytes32 (word_add conn
                               (word 2028))) s = word t0`);
      bound_tac (sub `val(read (memory :> bytes32 (word_add conn
                               (word 2032))) s) < 30`,
                 sub `read (memory :> bytes32 (word_add conn
                               (word 2032))) s = word m0`)];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `word m0:int32`; `word t0:int32`; st]
               S2N_IMW_ENTRY) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let ths = map (fun v -> MP (SPEC v S2N_IMX_VALW32)
                              (snd(find (fun (_,th) ->
                                 concl th = mk_binop `(<):num->num->bool` v
                                   `4294967296`) asl))) [`m0:num`; `t0:num`] in
    DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE ths th)));;


let S2N_IMX_ZXVAL = prove
 (`!e. e < 4294967296 ==> val(word_zx (word e:int32):int64) = e`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  MATCH_MP_TAC S2N_IMX_VALW32 THEN ASM_REWRITE_TAC[]);;

let S2N_IMX_NAMES_AT = prove
 (`!pc imp hs12 sm12 (s:armstate) e.
     s2n_srv_env pc imp hs12 sm12 s /\ pc + 846976 <= 2 EXP 64 /\ e < 21
     ==> ~(read (memory :> bytes64
             (word_add (word pc)
               (word (1022432 + 8 * val(word_zx (word e:int32):int64)))))
             s = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN `e < 4294967296` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_IMX_ZXVAL] THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `s:armstate`] S2N_IMX_NAMES_NONNULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]);;

(* the bounds of the position at the entry, as numbers *)
let S2N_IMX_BOUNDS_TAC =
  let bound_tac (tm,eqtm,vth) =
    FIRST_ASSUM(fun th ->
      if concl th = tm then
        FIRST_ASSUM(fun e ->
          if concl e = eqtm then MP_TAC(REWRITE_RULE[e; vth] th) else NO_TAC)
      else NO_TAC) THEN
    ARITH_TAC in
  W(fun (asl,w) ->
    let lt v = snd(find (fun (_,th) ->
      concl th = mk_binop `(<):num->num->bool` v `4294967296`) asl) in
    let vt = MP (SPEC `t0:num` S2N_IMX_VALW32) (lt `t0:num`)
    and vm = MP (SPEC `m0:num` S2N_IMX_VALW32) (lt `m0:num`) in
    SUBGOAL_THEN `t0 < 256 /\ m0 < 30` ASSUME_TAC THENL
     [CONJ_TAC THENL
       [bound_tac (`val(read (memory :> bytes32 (word_add conn
                               (word 2028))) s0) < 256`,
                   `read (memory :> bytes32 (word_add conn
                               (word 2028))) s0 = word t0`, vt);
        bound_tac (`val(read (memory :> bytes32 (word_add conn
                               (word 2032))) s0) < 30`,
                   `read (memory :> bytes32 (word_add conn
                               (word 2032))) s0 = word m0`, vm)];
      ALL_TAC]);;

(* the pointer to the name of the message type (the entry of the table of   *)
(* handshakes at the position) in the table of names: not NULL, and the     *)
(* memory fact for the load at offset 908 (the address in the form that     *)
(* the code computes), as a fact about a ghost nm                            *)
let S2N_IMX_NAME_TAC =
  SUBGOAL_THEN `EL m0 (tls13_handshake_row_gcc13_O2 t0) < 21` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `s0:armstate`; `EL m0 (tls13_handshake_row_gcc13_O2 t0)`]
               S2N_IMX_NAMES_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ABBREV_TAC `nm:int64 = read (memory :> bytes64
    (word_add (word pc)
      (word (1022432 + 8 * val(word_zx (word (EL m0
        (tls13_handshake_row_gcc13_O2 t0)):int32):int64)))))
    s0`;;

(* the mode byte of the connection (the argument of the checkpoint) *)
let S2N_IMX_MODE_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes32 (word_add conn (word 92))) s0 =
                   word 0`
    then ASSUME_TAC(MATCH_MP S2N_IMW_BYTE_OF_WORD0 th) else NO_TAC);;

(* the call of the checkpoint with the callback of the configuration NULL   *)
(* at step 17 (the arguments: the connection, the name from the table, the  *)
(* mode byte 0)                                                             *)
let S2N_IMX_CKPT_TAC =
  SUBGOAL_THEN
   `nonoverlapping (conn:int64,4280)
      (word_sub (word_sub stackpointer (word 128)) (word 336):int64,336)`
   ASSUME_TAC THENL [S2N_IMW_WIN_APART_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (cfgp:int64,552)
      (word_sub (word_sub stackpointer (word 128)) (word 336):int64,336)`
   ASSUME_TAC THENL [S2N_IMW_WIN_APART_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(cfgp:int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_NONNULL_MOD THEN EXISTS_TAC `552` THEN
    CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (W2 :> bottom_16 :> bottom_8) s17 = word 0:byte`
    ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                bottom_16; bottom_8; bottomhalf; READ_SUBWORD; DIMINDEX_16;
                DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `read X1 s`; `word 0:byte`; `cfgp:int64`; `word 0:int64`;
     `read (memory :> bytes64
        (word_add cfgp (word s2n_config__subscriber))) s`;
     `pc:num`; `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`;
     `tlsb:int64`; `imp "clock_gettime":int64`; `eloc:int64`; `ea:int64`;
     `el:num`; `ev:num`; `blocked:int64`; `4`] 18;;

(* the measure in numeric form, before the steps *)
let S2N_IMX_MEAS_TAC =
  SUBGOAL_THEN `32 * LENGTH(tls_g_inp g1) + (32 - val(word m0:int32)) = n`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_drv_measure conn g1 (s0:armstate) = n` then MP_TAC th
      else NO_TAC) THEN
    REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s0 =
                    word m0` then REWRITE_TAC[e] else NO_TAC) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC];;

(* the cursors of out from the kept values of its fields *)
(* the first eight elements of the list of the kept values (the fields of   *)
(* out); the list may have more                                              *)
let S2N_IMX_EL4 = prove
 (`!a b c d e (r:num list). EL 4 (CONS a (CONS b (CONS c (CONS d (CONS e r)))))
                            = e`,
  REWRITE_TAC[ARITH_RULE `4 = SUC(SUC(SUC(SUC 0)))`; EL; HD; TL]);;

let S2N_IMX_EL5 = prove
 (`!a b c d e f (r:num list).
     EL 5 (CONS a (CONS b (CONS c (CONS d (CONS e (CONS f r)))))) = f`,
  REWRITE_TAC[ARITH_RULE `5 = SUC(SUC(SUC(SUC(SUC 0))))`; EL; HD; TL]);;

let S2N_IMX_KEEPO_CURSORS = prove
 (`!conn (s:armstate) kepto.
     s2n_hsl_keepo conn s = kepto /\ EL 4 kepto = 0 /\ EL 5 kepto = 0
     ==> read (memory :> bytes32 (word_add conn
                (word s2n_connection__out__read_cursor))) s = word 0 /\
         read (memory :> bytes32 (word_add conn
                (word s2n_connection__out__write_cursor))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hsl_keepo] THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(SYM(CONJUNCT1 th))) THEN
  REWRITE_TAC[S2N_IMX_EL4; S2N_IMX_EL5; VAL_EQ_0]);;

let S2N_IMX_KEEPO_AT_TAC (st:term) =
  let kp = vsubst [st,`s:armstate`] `s2n_hsl_keepo conn s` in
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = kp &&
       rand(concl th) = `kepto:num list` then
      MP_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `EL 4 kepto = 0` then MP_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `EL 5 kepto = 0` then MP_TAC th else NO_TAC) THEN
  DISCH_THEN(fun e5 -> DISCH_THEN(fun e4 -> DISCH_THEN(fun k ->
    STRIP_ASSUME_TAC(MATCH_MP S2N_IMX_KEEPO_CURSORS (CONJ k (CONJ e4 e5))))));;

let S2N_IMX_KEEPO_TAC = S2N_IMX_KEEPO_AT_TAC `s0:armstate`;;

(* the measure at the state st from the numeric form and the message number *)
let S2N_IMX_MEAS_END_TAC (st:term) =
  let sub tm = vsubst [st,`s:armstate`] tm in
  SUBGOAL_THEN (sub `s2n_drv_measure conn g1 (s:armstate) = n`) ASSUME_TAC
   THENL
   [REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = sub `read (memory :> bytes32 (word_add conn (word 2032))) s
                        = word m0` then REWRITE_TAC[e] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `32 * LENGTH(tls_g_inp g1) + (32 - val(word m0:int32)) = n`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC];;

(* steps 1 to 17 of the code from 848 to the call of the checkpoint *)
let S2N_IMX_STEPS_TAC =
  ARM_STEPS_TAC ex (1--2) THEN ARM_STEPS_TAC ex [3] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (4--8) THEN ARM_STEPS_TAC ex [9] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (10--14) THEN S2N_IMX_ENTRY_TAC `s14:armstate` THEN
  ARM_STEPS_TAC ex (15--17);;

(* ------------------------------------------------------------------------- *)
(* The local word at sp + 120 of the frame of the iteration (the argument of *)
(* s2n_handshake_message_send) lies in the window of the pass: it is apart   *)
(* from the regions that the window is apart from, so that the simulation    *)
(* carries the fact about it across the calls.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_IMX_LOC_IN_PWIN =
  prove(`!(sp:int64) sk.
          sk + 130960 <= val sp
          ==> contained (word_add (word_sub sp (word 128)) (word 120):int64,4)
                        (word_sub sp (word(sk + 130960)),sk + 130960)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 128)) (word 120):int64 =
                         word_sub sp (word 8)`] THEN
  MATCH_MP_TAC S2N_IMW_G_CONTAINED_SUB THEN REPEAT CONJ_TAC THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  ASM_ARITH_TAC);;

let S2N_IMX_LOCAL_APART_TAC =
  MAP_EVERY (fun x ->
    SUBGOAL_THEN
      (mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
        `(word_add (word_sub stackpointer (word 128)) (word 120):int64),4`),x))
      ASSUME_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC S2N_IMW_PWIN THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_IMX_LOC_IN_PWIN THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC])
   [`(tlsb:int64),(libs2n_tls_size:num)`; `(blocked:int64),4`;
    `(eloc:int64),4`; `(ka:int64),(kl:num)`; `(io:int64),(iol:num)`;
    `(word pc:int64),(libs2n_size:num)`; `(ea:int64),(el:num)`];;

let S2N_IMX_LOCAL_REGIONS_TAC =
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_add (word_sub stackpointer (word 128))
                                  (word 120):int64,4)) regions`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_ALL_NONOV_SUB THEN EXISTS_TAC S2N_IMW_PWIN THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMX_LOC_IN_PWIN THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* ASSUMED: the message in flight is a legal message of the server, so that *)
(* its body fits the 24-bit length field of the header (a pure fact of the   *)
(* abstract machine, of the kind of S2N_IMW_FLIGHT_NONNIL)                   *)
let S2N_IMX_FLIGHT_LEN_STMT =
 `!P cfg (g:tls_ghost) (mt:byte) (body:byte list).
    tls_inv_abs P cfg g /\ tls_g_fl g = [EvMsg F (tls_handshake (mt,body))]
    ==> LENGTH body < 2 EXP 24`;;

let () = if frees S2N_IMX_FLIGHT_LEN_STMT <> []
         then failwith "S2N_IMX_FLIGHT_LEN_STMT: free variables";;

let S2N_IMX_FLIGHT_LEN = assume_spec S2N_IMX_FLIGHT_LEN_STMT;;

(* ASSUMED: the blindness of the extra conjunct, the message in handshake.io *)
(* and the kept values of out to the stack window of the pass, the TLS       *)
(* block, *blocked and errno: the statement of S2N_IMW_ENV_BLIND_SINV with   *)
(* the three predicates added to the hypotheses and made the blind           *)
(* predicate, and the length of the body (the write cursor of handshake.io   *)
(* is the 32-bit word of the length of the message) bounded                  *)
let S2N_IMX_ENV_BLIND_AUX_STMT =
  let vs,body = strip_forall S2N_IMW_ENV_BLIND_SINV_STMT in
  let ant,conc = dest_imp body in
  let bl,args = strip_comb conc in
  let w = el 1 args and s = el 2 args in
  let v name = find (fun x -> fst(dest_var x) = name) vs in
  let mt = `mt:byte` and bd = `body:byte list` and kp = `kepto:num list` in
  let sp = mk_var("s'",`:armstate`) in
  let drv t = list_mk_comb(`s2n_imw_drvonly`,
                [v "P"; v "cfg"; v "conn"; v "g"; t]) in
  let hm t = list_mk_comb(`s2n_srv_io_hmsg`,[v "conn"; mt; bd; t]) in
  let ko t = mk_eq(list_mk_comb(`s2n_hsl_keepo`,[v "conn"; t]),kp) in
  let ln = `LENGTH(body:byte list) < 2 EXP 24` in
  let ant' = list_mk_conj (conjuncts ant @ [ln; drv s; hm s; ko s]) in
  let conc' = list_mk_comb(bl,
    [mk_abs(sp,list_mk_conj [drv sp; hm sp; ko sp]); w; s]) in
  let vs' = butlast vs @ [mt; bd; kp; last vs] in
  list_mk_forall(vs',mk_imp(ant',conc'));;

let () = if frees S2N_IMX_ENV_BLIND_AUX_STMT <> []
         then failwith "S2N_IMX_ENV_BLIND_AUX_STMT: free variables";;

let S2N_IMX_ENV_BLIND_AUX = assume_spec S2N_IMX_ENV_BLIND_AUX_STMT;;
