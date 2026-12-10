(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 8 of 10 of the tactics and the lemmas for the proofs of the paths of *)
(* the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_07.ml";;

(* ------------------------------------------------------------------------- *)
(* The names of the messages: the table at pc + 0xf99e0 (one relocated       *)
(* pointer for each of the 21 states of the state machine of TLS 1.3, all    *)
(* of them to strings in the image), read for the event checkpoint.          *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_name_offs_tm =
 `[767512; 767528; 767544; 767560; 767592; 767616; 767632; 767648; 683416;
   767672; 767688; 767712; 767744; 767760; 767776; 767808; 767824; 767848;
   767872; 767888; 767912]`;;

let S2N_MP_NAMEADDR = prove
 (`!pc st. st < 2 EXP 32
           ==> word_add (word_add (word pc:int64) (word 1022432))
                        (word_shl (word_zx (word st:int32):int64) 3) =
               word(pc + 1022432 + 8 * st)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_MP_ZX] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_MP_ENV_NAMES = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate) (st:num).
     s2n_srv_env pc imp hs12 sm12 s /\ st < 21
     ==> read (memory :> bytes64
           (word_add (word_add (word pc:int64) (word 1022432))
                     (word_shl (word_zx (word st:int32):int64) 3))) s =
         word(pc + EL st [767512; 767528; 767544; 767560; 767592; 767616;
                          767632; 767648; 683416; 767672; 767688; 767712;
                          767744; 767760; 767776; 767808; 767824; 767848;
                          767872; 767888; 767912])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st < 2 EXP 32` (fun th -> REWRITE_TAC[MATCH_MP S2N_MP_NAMEADDR
    th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MAP_EVERY ASSUME_TAC
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at
             [0xf99e0; 0xf99e8; 0xf99f0; 0xf99f8; 0xf9a00; 0xf9a08; 0xf9a10;
              0xf9a18; 0xf9a20; 0xf9a28; 0xf9a30; 0xf9a38; 0xf9a40; 0xf9a48;
              0xf9a50; 0xf9a58; 0xf9a60; 0xf9a68; 0xf9a70; 0xf9a78; 0xf9a80])
           th)
    else NO_TAC) THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "bytes64" (concl th) && is_eq(concl th)
    then REWRITE_RULE[GSYM WORD_ADD] th else th) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `st < 21`)) THEN
  SPEC_TAC(`st:num`,`st:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REPEAT CONJ_TAC THEN
  CONV_TAC(DEPTH_CONV (EL_CONV ORELSEC NUM_RED_CONV)) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* the 21 slots of the table of names as facts about the state sname *)

let s2n_mp_name_slots =
  [0xf99e0; 0xf99e8; 0xf99f0; 0xf99f8; 0xf9a00; 0xf9a08; 0xf9a10; 0xf9a18;
   0xf9a20; 0xf9a28; 0xf9a30; 0xf9a38; 0xf9a40; 0xf9a48; 0xf9a50; 0xf9a58;
   0xf9a60; 0xf9a68; 0xf9a70; 0xf9a78; 0xf9a80];;

let s2n_mp_name_offs =
  [767512; 767528; 767544; 767560; 767592; 767616; 767632; 767648; 683416;
   767672; 767688; 767712; 767744; 767760; 767776; 767808; 767824; 767848;
   767872; 767888; 767912];;

let s2n_mp_name_slot_tm (sname:string) a off =
  parse_term (Printf.sprintf
    "read (memory :> bytes64 (word_add (word (pc:num)) (word %d))) \
      (%s:armstate) = (word (pc + %d):int64)"
    a sname off);;

let s2n_mp_name_slots_tm sname =
  list_mk_conj(map2 (s2n_mp_name_slot_tm sname) s2n_mp_name_slots
                    s2n_mp_name_offs);;

(* the facts of the slots from the environment, and the read of the name of *)
(* the entry st of the table from them                                       *)

let S2N_MP_ENV_NAME_SLOTS = prove
 (mk_forall(`pc:num`, mk_forall(`imp:string->int64`, mk_forall(`hs12:num`,
    mk_forall(`sm12:num`, mk_forall(`s:armstate`,
      mk_imp(`s2n_srv_env pc imp hs12 sm12 s`,
             s2n_mp_name_slots_tm "s")))))),
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at s2n_mp_name_slots) th))
    else NO_TAC) THEN
  REWRITE_TAC[]);;

let S2N_MP_NAMES_READ = prove
 (mk_forall(`pc:num`, mk_forall(`s:armstate`, mk_forall(`st:num`,
    mk_imp(mk_conj(s2n_mp_name_slots_tm "s",`st < 21`),
      `read (memory :> bytes64
           (word_add (word_add (word pc:int64) (word 1022432))
                     (word_shl (word_zx (word st:int32):int64) 3))) s =
         word(pc + EL st [767512; 767528; 767544; 767560; 767592; 767616;
                          767632; 767648; 683416; 767672; 767688; 767712;
                          767744; 767760; 767776; 767808; 767824; 767848;
                          767872; 767888; 767912])`)))),
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
                             ASSUME_TAC) THEN
  SUBGOAL_THEN `st < 2 EXP 32` (fun th -> REWRITE_TAC[MATCH_MP S2N_MP_NAMEADDR
    th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "bytes64" (concl th) && is_eq(concl th)
    then REWRITE_RULE[GSYM WORD_ADD] th else th) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `st < 21`)) THEN
  SPEC_TAC(`st:num`,`st:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REPEAT CONJ_TAC THEN
  CONV_TAC(DEPTH_CONV (EL_CONV ORELSEC NUM_RED_CONV)) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* the name of an entry is not NULL *)

let S2N_MP_NAME_NZ = prove
 (`!pc st. pc + 1048576 <= 2 EXP 64 /\ st < 21
           ==> ~(word(pc + EL st [767512; 767528; 767544; 767560; 767592;
                                  767616; 767632; 767648; 683416; 767672;
                                  767688; 767712; 767744; 767760; 767776;
                                  767808; 767824; 767848; 767872; 767888;
                                  767912]):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `0 < EL st [767512; 767528; 767544; 767560; 767592; 767616; 767632;
               767648; 683416; 767672; 767688; 767712; 767744; 767760;
               767776; 767808; 767824; 767848; 767872; 767888; 767912] /\ EL st
                 [767512; 767528; 767544; 767560; 767592; 767616; 767632;
                 767648;
           683416; 767672; 767688; 767712; 767744; 767760; 767776; 767808;
           767824; 767848; 767872; 767888; 767912] < 1048576`
   STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN SPEC_TAC(`st:num`,`st:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV (EL_CONV ORELSEC NUM_RED_CONV));
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(pc + EL st [767512; 767528; 767544; 767560; 767592; 767616;
                             767632; 767648; 683416; 767672; 767688; 767712;
                             767744; 767760; 767776; 767808; 767824; 767848;
                             767872; 767888; 767912]) MOD 2 EXP 64 =
                pc + EL st [767512; 767528; 767544; 767560; 767592; 767616;
                            767632; 767648; 683416; 767672; 767688; 767712;
                            767744; 767760; 767776; 767808; 767824; 767848;
                            767872; 767888; 767912]` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* at the state sh after the handler: the facts of the environment that the  *)
(* name of the message needs, from the invariant of the post state: the 21   *)
(* slots of the table of names and the table of handshakes *)

let S2N_MP_ENV_AT_TAC =
  W(fun (asl,w) ->
    let sh = s2n_mp_cur_s w in
    let sendin = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sh (concl th))
      asl) in
    let split = CONJUNCTS(REWRITE_RULE[S2N_HSL_INV_SPLIT] sendin) in
    let rest = REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in] (el 1 split) in
    let env = find (fun th -> s2n_mp_hd (concl th) = "s2n_srv_env")
                   (CONJUNCTS rest) in
    let envl = CONJUNCTS(REWRITE_RULE[s2n_srv_env] env) in
    let hs = find (fun th ->
      try rand(concl th) = `num_of_wordlist tls13_handshakes_gcc13_O2`
      with Failure _ -> false) envl in
    MAP_EVERY ASSUME_TAC (hs :: CONJUNCTS (MATCH_MP S2N_MP_ENV_NAME_SLOTS
      env)));;

(* at the state of the load of the name (offset 660): the entry of the      *)
(* table of names at the entry st of the position of the connection *)

let S2N_MP_NAME_READ_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    MP_TAC(SPECL [`pc:num`; s;
                  `EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
                      (val(ht32:int32)))`] S2N_MP_NAMES_READ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_MP_ROW_BOUND THEN
        FIRST_ASSUM(fun th ->
          if concl th = `val (mn32:int32) < 30` then MP_TAC th
          else NO_TAC) THEN ARITH_TAC];
      DISCH_THEN ASSUME_TAC]);;

(* the name loaded is not NULL: at the state of the call of the checkpoint   *)

let S2N_MP_NAME_NZ_TAC =
  W(fun (asl,w) ->
    let sck = s2n_mp_cur_s w in
    let x1 = mk_comb(`read X1:armstate->int64`,sck) in
    SUBGOAL_THEN (mk_neg(mk_eq(x1,`word 0:int64`))) ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = x1
        then REWRITE_TAC[th] else NO_TAC) THEN
      MATCH_MP_TAC S2N_MP_NAME_NZ THEN CONJ_TAC THENL
       [S2N_MP_ARITH_WITH [`pc + 1221912 <= 2 EXP 64`];
        MATCH_MP_TAC S2N_MP_ROW_BOUND THEN
        FIRST_ASSUM(fun th ->
          if concl th = `val (mn32:int32) < 30` then MP_TAC th
          else NO_TAC) THEN ARITH_TAC];
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* T2b: the header is completed by a copy of the bytes it lacks from `in`    *)
(* (usually hb = [] and 4 bytes are copied), then the body of the message    *)
(* is handled as in T1 (parse the header, copy the rest of the message).     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Speed of the calls: the natural subtraction of the numeric facts that *)
(* mention no state makes the arithmetic of the nonoverlapping rule slow (a *)
(* case split for each of them). For the duration of a call such facts are *)
(* hidden (T ==> fact is not a numeric fact for the filter of the rule). *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_is_numrel tm =
  let tm = if is_neg tm then rand tm else tm in
  is_comb tm && (try
    let (op,args) = strip_comb tm in
    (match op with
       Const(n,_) -> mem n ["="; "<"; "<="; ">"; ">="] &&
                     type_of (hd args) = `:num`
     | _ -> false)
    with Failure _ -> false);;

let s2n_mp_has_nsub tm =
  can (find_term (fun t ->
    try (let (op,args) = strip_comb t in
         fst(dest_const op) = "-" && type_of t = `:num`)
    with Failure _ -> false)) tm;;

let s2n_mp_no_state tm =
  not (can (find_term (fun t -> is_var t && type_of t = `:armstate`)) tm);;

let s2n_mp_hideable tm =
  is_eq tm && s2n_mp_is_numrel tm && s2n_mp_has_nsub tm &&
  s2n_mp_no_state tm;;

let S2N_MP_HIDE_TAC =
  RULE_ASSUM_TAC(fun th ->
    if s2n_mp_hideable (concl th) then DISCH `T` th else th);;

let S2N_MP_UNHIDE_TAC =
  RULE_ASSUM_TAC(fun th ->
    match concl th with
      Comb(Comb(Const("==>",_),Const("T",_)),_) -> MP th TRUTH
    | _ -> th);;

let S2N_MP_SPLIT_LIST = prove
 (`!k (d:byte list). k <= LENGTH d
     ==> ?d1 d2. APPEND d1 d2 = d /\ LENGTH d1 = k`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:byte list`; `d:byte list`] THEN
    REWRITE_TAC[APPEND; LENGTH];
    GEN_TAC THEN MP_TAC(ISPEC `d:byte list` list_CASES) THEN
    STRIP_TAC THENL
     [ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ASM_REWRITE_TAC[LENGTH; LE_SUC] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:byte list`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d1:byte list` (X_CHOOSE_THEN `d2:byte list`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`CONS (h:byte) d1`; `d2:byte list`] THEN
      ASM_REWRITE_TAC[APPEND; LENGTH]]]);;

(* the bytes of d split in d = d1 ++ d2: d1 are the bytes that the header *)
(* lacks (copied first), d2 the rest *)

(* the facts about the bytes of d1 and d2 in `in` at the current state      *)

let S2N_MP_T2B_D12_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let get tm = s2n_mp_asm asl tm in
    let dsplit = get `APPEND (d1:byte list) d2 = d` in
    let lend = get `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)` in
    let fd = get (subst [s,`s0:armstate`]
      `read (memory :> bytelist (word_add (idata:int64) (word(val(irc:int32))),
                                  val(iwc:int32) - val(irc:int32))) s0 = d`) in
    SUBGOAL_THEN
      (subst [s,`s0:armstate`]
       `read (memory :> bytelist (word_add (idata:int64)
                (word(val(irc:int32))),LENGTH (d1:byte list))) s0 = d1 /\
        read (memory :> bytelist (word_add (word_add (idata:int64)
                (word(val(irc:int32)))) (word(LENGTH (d1:byte list))),
                LENGTH (d2:byte list))) s0 = d2`)
      STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`word_add (idata:int64) (word(val(irc:int32)))`;
                     `d1:byte list`; `d2:byte list`; s]
                    S2N_MP_BYTELIST_APPEND) THEN
      REWRITE_TAC[dsplit; lend; fd];
      ALL_TAC]);;

(* the bytes of d split in d = d1 ++ d2: d1 are the bytes that the header *)
(* lacks (copied first), d2 the rest *)

let S2N_MP_T2B_SPLIT_TAC =
  MP_TAC(SPECL [`4 - val(iowc:int32)`; `d:byte list`] S2N_MP_SPLIT_LIST) THEN
  ANTS_TAC THENL
   [S2N_MP_ARITH_WITH [`4 - val(iowc:int32) <= val(iwc:int32) - 0`;
                       `LENGTH (d:byte list) = val(iwc:int32) -
                         val(irc:int32)`;
                       `val(irc:int32) = 0`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:byte list` (X_CHOOSE_THEN `d2:byte list`
    STRIP_ASSUME_TAC)) THEN
  S2N_MP_T2B_D12_TAC;;

(* the copy of the bytes that the header lacks: the facts at the state of    *)
(* its entry *)

let S2N_MP_T2B_CPFACTS_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,s),
                        `word_sub (word 4:int32) (iowc:int32)`)) ASSUME_TAC
                          THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
      ALL_TAC]) THEN
  SUBGOAL_THEN `~(word_add (conn:int64) (word 1712) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_NONNULL_OFF THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (conn:int64) (word 1872) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_NONNULL_OFF THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(iowc:int32) <= val(iosz:int32)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iosz:int32) < val(iowc:int32) +
                  val(word_sub (word 4:int32) (iowc:int32)))` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc`;
       `~(3 < val(iowc:int32))`; `17413 <= val(iosz:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(idata:int64) + val(iwc:int32) <= 2 EXP 64` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(idata:int64) + val(isize:int32) < 2 EXP 64`;
       `val(iwc:int32) <= val(ihwm:int32)`;
       `val(ihwm:int32) <= val(isize:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iwc:int32) < val(irc:int32) +
                  val(word_sub (word 4:int32) (iowc:int32)))` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc`;
       `4 - val(iowc:int32) <= val(iwc:int32) - 0`; `val(irc:int32) = 0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_sub (word 4:int32) (iowc:int32) = word 0)` ASSUME_TAC
    THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN
    S2N_MP_ARITH_WITH
      [`val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc`;
       `~(3 < val(iowc:int32))`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((idata:int64) = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `isize:int32 = word 0` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `(idata:int64) = word 0 ==> (isize:int32) = word 0`
        then MATCH_MP_TAC th else NO_TAC) THEN
      FIRST_ASSUM(fun th ->
        if concl th = `(idata:int64) = word 0` then ACCEPT_TAC th
        else NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN `val(isize:int32) = 0` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `(isize:int32) = word 0` then
          REWRITE_TAC[th; VAL_WORD_0]
        else NO_TAC);
      ALL_TAC] THEN
    S2N_MP_ARITH_WITH
      [`val(isize:int32) = 0`; `val(ihwm:int32) <= val(isize:int32)`;
       `val(iwc:int32) <= val(ihwm:int32)`;
       `4 - val(iowc:int32) <= val(iwc:int32) - 0`;
       `~(3 < val(iowc:int32))`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(~(word_sub (word 4:int32) (iowc:int32) = word 0) /\
                  (idata:int64) = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `~((idata:int64) = word 0)` then MP_TAC th else NO_TAC)
        THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let get tm = s2n_mp_asm asl tm in
    let p1 = get (subst [s,`s0:armstate`]
      `read (memory :> bytelist (word_add (idata:int64) (word(val(irc:int32))),
                                  LENGTH (d1:byte list))) s0 = d1`) in
    let l1 = get `LENGTH (d1:byte list) = 4 - val(iowc:int32)` in
    let vs = get `val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc` in
    SUBGOAL_THEN
      (subst [s,`s0:armstate`]
       `read (memory :> bytes (word_add (idata:int64) (word(val(irc:int32))),
                               val(word_sub (word 4:int32) (iowc:int32)))) s0 =
        num_of_bytelist (d1:byte list)`) ASSUME_TAC THENL
     [REWRITE_TAC[vs; GSYM l1] THEN
      MP_TAC p1 THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
      DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT2 th));
      ALL_TAC]) THEN
  (* the form that the instance of the copy has (the read cursor is 0) *)
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let get tm = s2n_mp_asm asl tm in
    let irc0 = get `val(irc:int32) = 0` in
    let vs = get `val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc` in
    let f10 = get (subst [s,`s0:armstate`]
      `read (memory :> bytes (word_add (idata:int64) (word(val(irc:int32))),
                              val(word_sub (word 4:int32) (iowc:int32)))) s0 =
       num_of_bytelist (d1:byte list)`) in
    ASSUME_TAC(REWRITE_RULE[irc0; vs] f10));;

let S2N_MP_CP_ARGS_T2B =
     [`read X0 s`; `read X1 s`; `word_sub (word 4:int32) (iowc:int32)`;
      `idata:int64`; `irc:int32`; `iwc:int32`;
      `num_of_bytelist (d1:byte list)`;
      `iodata:int64`; `iosz:int32`; `iowc:int32`; `iohwm:int32`; `iofl:byte`;
      `pc:num`; `read X30 s`; `read SP s`;
      `(imp:string->int64) "__tls_get_addr"`; `(imp:string->int64) "memmove"`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_MP_CP_BASE_T2B =
    [`~(val(iwc:int32) < val(irc:int32) +
        val(word_sub (word 4:int32) (iowc:int32)))`;
     `~(val(iosz:int32) < val(iowc:int32) +
        val(word_sub (word 4:int32) (iowc:int32)))`;
     `~(iodata:int64 = word 0)`;
     `~(~(word_sub (word 4:int32) (iowc:int32) = word 0) /\
        (idata:int64) = word 0)`;
     `~(word_sub (word 4:int32) (iowc:int32) = word 0)`;
     `~((idata:int64) = word 0)`];;

let S2N_MP_CP_T2B k = S2N_MP_CP_RW S2N_MP_CP_ARGS_T2B S2N_MP_CP_BASE_T2B k;;

let S2N_MP_SUBS_CPT2B =
  S2N_MP_SUBS_PH_OK @ [layout "s2n_stuffer_copy", S2N_MP_CP_T2B];;

(* the header fields of hb ++ d are those of the first four bytes hb ++ d1   *)

let S2N_MP_T2B_EL = prove
 (`!(hb:byte list) (d1:byte list) (d2:byte list) (d:byte list).
     APPEND d1 d2 = d /\ 4 <= LENGTH (APPEND hb d1)
     ==> APPEND hb d = APPEND (APPEND hb d1) d2 /\
         HD (APPEND hb d) = HD (APPEND hb d1) /\
         EL 1 (APPEND hb d) = EL 1 (APPEND hb d1) /\
         EL 2 (APPEND hb d) = EL 2 (APPEND hb d1) /\
         EL 3 (APPEND hb d) = EL 3 (APPEND hb d1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `APPEND (hb:byte list) (APPEND (d1:byte list) (d2:byte list)) =
                APPEND (APPEND hb d1) d2`
    ASSUME_TAC THENL [REWRITE_TAC[APPEND_ASSOC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_MP_EL_APPEND4 THEN ASM_REWRITE_TAC[]);;

(* after the copy of the bytes that the header lacks (offset 268): the facts *)
(* at the cursors and the bytes of handshake.io and `in` in the form that   *)
(* the body of the message needs: the write cursor and the high water mark   *)
(* of handshake.io are 4, the read cursor of `in` is the lack, the bytes of  *)
(* handshake.io are hb ++ d1 and those left in `in` are d2                   *)

let S2N_MP_T2B_POST1_TAC =
  S2N_MP_T2B_D12_TAC THEN
  SUBGOAL_THEN `~(4 <= val(iowc:int32))` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH [`~(3 < val(iowc:int32))`]; ALL_TAC] THEN
  SUBGOAL_THEN `irc:int32 = word 0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (APPEND (hb:byte list) d1) = 4` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN
    S2N_MP_ARITH_WITH
      [`LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`;
       `val(iorc:int32) = 0`; `LENGTH (d1:byte list) = 4 - val(iowc:int32)`;
       `~(3 < val(iowc:int32))`];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (d2:byte list) = val(iwc:int32) - (4 - val(iowc:int32))`
   ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:byte list->num`
             (ASSUME `APPEND (d1:byte list) d2 = d`)) THEN
    REWRITE_TAC[LENGTH_APPEND] THEN
    S2N_MP_ARITH_WITH
      [`LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`;
       `val(irc:int32) = 0`; `LENGTH (d1:byte list) = 4 - val(iowc:int32)`;
       `4 - val(iowc:int32) <= val(iwc:int32) - 0`];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let at tm = subst [s,`s0:armstate`] tm in
    let get tm = s2n_mp_asm asl tm in
    let wadd = WORD_RULE `word_add (x:int32) (word_sub y x) = y` in
    let n4 = get `~(4 <= val(iowc:int32))` in
    let irc_w = get `irc:int32 = word 0` in
    let l1 = get `LENGTH (d1:byte list) = 4 - val(iowc:int32)` in
    let fwc = get (at `read (memory :> bytes32 (word_add conn (word 1900))) s0
      =
                       word_add (iowc:int32) (word_sub (word 4:int32) iowc)`)
                         in
    let fhw = get (at `read (memory :> bytes32 (word_add conn (word 1904))) s0
      =
        (if val(word_add (iowc:int32) (word_sub (word 4:int32) iowc)) <=
            val iowc
         then iohwm
         else word_add iowc (word_sub (word 4:int32) iowc)):int32`) in
    let frc = get (at `read (memory :> bytes32 (word_add conn (word 1736))) s0
      =
                       word_add (irc:int32) (word_sub (word 4:int32) iowc)`) in
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1900))) s0 =
                      word 4:int32`) ASSUME_TAC THENL
     [REWRITE_TAC[fwc; wadd]; ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1904))) s0 =
                      word 4:int32`) ASSUME_TAC THENL
     [REWRITE_TAC[fhw; wadd; S2N_MP_VAL_WORD4; n4; COND_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1736))) s0 =
                      word_sub (word 4:int32) (iowc:int32)`) ASSUME_TAC THENL
     [REWRITE_TAC[frc; irc_w] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    (* the copy's own forms of these facts are no longer needed: with them *)
    (* the instances of the callees would rewrite the new ones back        *)
    MAP_EVERY (fun th -> FIRST_X_ASSUM(fun x ->
        if concl x = concl th then ALL_TAC else NO_TAC)) [fwc; fhw; frc] THEN
    (* the bytes of hb ++ d1 in handshake.io *)
    let hb_f = get (at `read (memory :> bytelist (word_add (iodata:int64)
                         (word 0),val(iowc:int32) - 0)) s0 = hb`) in
    let fx = get (at `read (memory :> bytes (word_add (iodata:int64)
                         (word(val(iowc:int32))),4 - val iowc)) s0 =
                      num_of_bytelist (d1:byte list)`) in
    SUBGOAL_THEN (at `read (memory :> bytelist (word_add (iodata:int64) (word
      0),
                         LENGTH (APPEND (hb:byte list) d1))) s0 =
                      APPEND hb d1`) ASSUME_TAC THENL
     [REWRITE_TAC[WORD_ADD_0] THEN
      MP_TAC(ISPECL [`iodata:int64`; `iowc:int32`; `hb:byte list`;
                     `d1:byte list`; s; `num_of_bytelist (d1:byte list)`]
                    S2N_MP_HIO_CONTENT) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ACCEPT_TAC hb_f; REFL_TAC; REWRITE_TAC[l1] THEN ACCEPT_TAC fx];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    (* the bytes left in `in`: d2 at the read cursor 4 - iowc *)
    let d2_f = get (at `read (memory :> bytelist (word_add (word_add
                          (idata:int64) (word(val(irc:int32))))
                          (word(LENGTH (d1:byte list))),
                          LENGTH (d2:byte list))) s0 = d2`) in
    let irc0 = get `val(irc:int32) = 0` in
    SUBGOAL_THEN (at `read (memory :> bytelist (word_add (idata:int64)
                         (word(4 - val(iowc:int32))),
                         LENGTH (d2:byte list))) s0 = d2`) ASSUME_TAC THENL
     [MP_TAC d2_f THEN REWRITE_TAC[irc0; WORD_ADD_0; l1] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes (word_add (idata:int64)
                         (word(4 - val(iowc:int32))),
                         LENGTH (d2:byte list))) s0 = num_of_bytelist (d2:byte
                           list)`)
      ASSUME_TAC THENL
     [MP_TAC(ASSUME(at `read (memory :> bytelist (word_add (idata:int64)
                         (word(4 - val(iowc:int32))),
                         LENGTH (d2:byte list))) s0 = d2`)) THEN
      REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
      DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT2 th));
      ALL_TAC]);;

(* the header of hb ++ d1 (4 bytes in handshake.io): the first four bytes in *)
(* the form of s2n_handshake_parse_header *)

let S2N_MP_T2B_HDR_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let get tm = s2n_mp_asm asl tm in
    let len4 = get `LENGTH (APPEND (hb:byte list) d1) = 4` in
    let hq_f = get (subst [s,`s0:armstate`]
      `read (memory :> bytelist (word_add (iodata:int64) (word 0),
               LENGTH (APPEND (hb:byte list) d1))) s0 = APPEND hb d1`) in
    MP_TAC(SPECL [`APPEND (hb:byte list) d1`;
                  `word_add (iodata:int64) (word 0)`; s] S2N_MP_HDR4) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[len4] THEN ARITH_TAC; ACCEPT_TAC hq_f];
      DISCH_THEN STRIP_ASSUME_TAC]);;

(* the facts of the precondition of the call of s2n_handshake_parse_header   *)
(* on handshake.io that are about addresses and sizes *)

let S2N_MP_T2B_PHPRE_TAC =
  SUBGOAL_THEN `~(word_add (word_sub (stackpointer:int64) (word 96)) (word 87)
    =
                  word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_NONNULL_SP THEN CONJ_TAC THENL
     [ARITH_TAC; S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (word_sub (stackpointer:int64) (word 96)) (word 88)
    =
                  word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_NONNULL_SP THEN CONJ_TAC THENL
     [ARITH_TAC; S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word 4:int32) <= val(iosz:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_MP_VAL_WORD4] THEN
    S2N_MP_ARITH_WITH [`17413 <= val(iosz:int32)`]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word 4:int32) < val(iorc:int32) + 4)` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_MP_VAL_WORD4] THEN
    S2N_MP_ARITH_WITH [`val(iorc:int32) = 0`]; ALL_TAC];;

let S2N_MP_PH_ARGS_T2B =
     [`read X0 s`; `read X1 s`; `read X2 s`; `iodata:int64`; `iosz:int32`;
      `iorc:int32`; `word 4:int32`; `HD (APPEND (hb:byte list) d1)`;
      `tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
                EL 3 (APPEND hb d1)]`; `pc:num`;
      `read X30 s`; `read SP s`; `(imp:string->int64) "__tls_get_addr"`;
      `(imp:string->int64) "memmove"`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`];;

let S2N_MP_PH_T2B k =
  S2N_MP_PH_RW S2N_MP_PH_ARGS_T2B
    [`~(val(word 4:int32) < val(iorc:int32) + 4)`; `~(iodata:int64 = word 0)`]
    k;;

let S2N_MP_SUBS_PH_T2B =
  S2N_MP_SUBS @ [layout "s2n_handshake_parse_header", S2N_MP_PH_T2B];;

(* the room: the message that hb ++ d starts fits the capacity of            *)
(* handshake.io, with the header of its first four bytes hb ++ d1 *)

let S2N_MP_T2B_ROOM_TAC =
  SUBGOAL_THEN `4 <= LENGTH (APPEND (hb:byte list) d1)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d1) = 4`
      then REWRITE_TAC[th] THEN ARITH_TAC else NO_TAC);
    ALL_TAC] THEN
  MP_TAC(SPECL [`hb:byte list`; `d1:byte list`; `d2:byte list`; `d:byte list`]
              S2N_MP_T2B_EL) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `4 + tls_num [EL 1 (APPEND (hb:byte list) d1);
                             EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]
                <= 17413` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      has_const_named "s2n_mp_room" (concl th))) THEN
    REWRITE_TAC[s2n_mp_room] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = `APPEND (hb:byte list) d =
                     APPEND (APPEND hb d1) d2`
      then REWRITE_TAC[th; LENGTH_APPEND] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d1) = 4`
      then MP_TAC(REWRITE_RULE[LENGTH_APPEND] th) else NO_TAC) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(65536 < tls_num [EL 1 (APPEND (hb:byte list) d1);
                                   EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)])`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `4 + tls_num [EL 1 (APPEND (hb:byte list) d1);
                                  EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]
                     <= 17413`
      then MP_TAC th THEN ARITH_TAC else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(tls_num [EL 1 (APPEND (hb:byte list) d1);
                                  EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)])
                  :int32) =
                tls_num [EL 1 (APPEND hb d1); EL 2 (APPEND hb d1);
                         EL 3 (APPEND hb d1)]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_VAL_WORD32 THEN
    FIRST_ASSUM(fun th ->
      if concl th = `tls_num [EL 1 (APPEND (hb:byte list) d1);
                              EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]
                     < 2 EXP 24`
      then MP_TAC th THEN ARITH_TAC else NO_TAC);
    ALL_TAC];;

(* the numbers of the second copy: the bytes left in `in` after the first    *)
(* copy are at most those that the message lacks (the class X9 is excluded)  *)

let S2N_MP_T2B_NUM_TAC =
  SUBGOAL_THEN `4 <= LENGTH (APPEND (hb:byte list) d)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `APPEND (hb:byte list) d = APPEND (APPEND hb d1) d2`
      then REWRITE_TAC[th] THEN REWRITE_TAC[LENGTH_APPEND] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d1) = 4`
      then MP_TAC(REWRITE_RULE[LENGTH_APPEND] th) else NO_TAC) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  S2N_MP_NO_X9_TAC THEN
  W(fun (asl,w) ->
    let get tm = s2n_mp_asm asl tm in
    let x9 = get `LENGTH (APPEND (hb:byte list) d) <=
                  4 + tls_num [EL 1 (APPEND hb d); EL 2 (APPEND hb d);
                               EL 3 (APPEND hb d)]` in
    let el1 = get `EL 1 (APPEND (hb:byte list) d) = EL 1 (APPEND hb d1)` in
    let el2 = get `EL 2 (APPEND (hb:byte list) d) = EL 2 (APPEND hb d1)` in
    let el3 = get `EL 3 (APPEND (hb:byte list) d) = EL 3 (APPEND hb d1)` in
    let apeq = get `APPEND (hb:byte list) d = APPEND (APPEND hb d1) d2` in
    let len4 = REWRITE_RULE[LENGTH_APPEND]
      (get `LENGTH (APPEND (hb:byte list) d1) = 4`) in
    SUBGOAL_THEN `LENGTH (d2:byte list) <=
                  tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb
                    d1);
                           EL 3 (APPEND hb d1)]` ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[LENGTH_APPEND]
               (REWRITE_RULE[apeq] (REWRITE_RULE[el1; el2; el3] x9))) THEN
      MP_TAC len4 THEN ARITH_TAC;
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let get tm = s2n_mp_asm asl tm in
    let vs = get `val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc` in
    let le = get `4 - val(iowc:int32) <= val(iwc:int32) - 0` in
    SUBGOAL_THEN `val(word_sub (iwc:int32) (word_sub (word 4:int32)
      (iowc:int32)))
                  = val iwc - (4 - val iowc)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`iwc:int32`; `word_sub (word 4:int32) (iowc:int32)`]
                    S2N_MP_VAL_SUB32) THEN
      ANTS_TAC THENL [REWRITE_TAC[vs] THEN MP_TAC le THEN ARITH_TAC; ALL_TAC]
        THEN
      REWRITE_TAC[vs] THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word_sub (word_add (word(tls_num
                    [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
                     EL 3 (APPEND hb d1)]):int32) (word 4)) (word 4):int32) =
                  tls_num [EL 1 (APPEND hb d1); EL 2 (APPEND hb d1);
                           EL 3 (APPEND hb d1)]` ASSUME_TAC THENL
     [MP_TAC(SPEC `tls_num [EL 1 (APPEND (hb:byte list) d1);
                            EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]`
                  S2N_MP_VAL_ADD4) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM(fun th ->
          if concl th = `tls_num [EL 1 (APPEND (hb:byte list) d1);
                                  EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]
                         < 2 EXP 24`
          then MP_TAC th THEN ARITH_TAC else NO_TAC);
        ALL_TAC] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`word_add (word(tls_num [EL 1 (APPEND (hb:byte list) d1);
                                EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)])
                      :int32) (word 4)`; `word 4:int32`] S2N_MP_VAL_SUB32) THEN
      REWRITE_TAC[S2N_MP_VAL_WORD4] THEN ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
      ALL_TAC]);;

(* the register facts of the csel at the second copy: the length is the     *)
(* bytes left in `in` (the other one, the bytes that the message lacks, is   *)
(* the class X9) *)

(* positive facts that the subsumption of the frames and the rule of *)
(* disjointness use (they ignore the negated facts and the equations) *)

let S2N_MP_T2B_POS_TAC =
  SUBGOAL_THEN `val(iowc:int32) <= 3` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH [`~(3 < val(iowc:int32))`]; ALL_TAC] THEN
  SUBGOAL_THEN `4 + (val(iwc:int32) - (4 - val(iowc:int32))) <=
                val(iosz:int32)` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`LENGTH (d2:byte list) = val(iwc:int32) - (4 - val(iowc:int32))`;
       `LENGTH (d2:byte list) <= tls_num [EL 1 (APPEND (hb:byte list) d1);
          EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]`;
       `4 + tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
                     EL 3 (APPEND hb d1)] <= 17413`;
       `17413 <= val(iosz:int32)`];
    ALL_TAC];;

let S2N_MP_T2B_CASE_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let x2 = mk_comb(`read X2:armstate->int64`,s) in
    RULE_ASSUM_TAC(fun th ->
      let c = concl th in
      if is_eq c && lhand c = x2
      then REWRITE_RULE[WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA] th else th) THEN
    ASM_CASES_TAC
      `val(word_sub (word_add (word(tls_num [EL 1 (APPEND (hb:byte list) d1);
            EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]):int32) (word 4))
            (word 4):int32) <
       val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32)))` THENL
     [SUBGOAL_THEN `F` CONTR_TAC THEN
      S2N_MP_ARITH_WITH
        [`val(word_sub (word_add (word(tls_num [EL 1 (APPEND (hb:byte list)
          d1);
            EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]):int32) (word 4))
            (word 4):int32) =
          tls_num [EL 1 (APPEND hb d1); EL 2 (APPEND hb d1);
                   EL 3 (APPEND hb d1)]`;
         `val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))) =
          val iwc - (4 - val iowc)`;
         `LENGTH (d2:byte list) = val(iwc:int32) - (4 - val(iowc:int32))`;
         `LENGTH (d2:byte list) <= tls_num [EL 1 (APPEND (hb:byte list) d1);
            EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]`;
         `val(word_sub (word_add (word(tls_num [EL 1 (APPEND (hb:byte list)
           d1);
            EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]):int32) (word 4))
            (word 4):int32) <
          val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32)))`];
      FIRST_ASSUM(fun nlt ->
        if concl nlt = `~(val(word_sub (word_add (word(tls_num
              [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
               EL 3 (APPEND hb d1)]):int32) (word 4)) (word 4):int32) <
            val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))))`
        then
          RULE_ASSUM_TAC(fun th ->
            let c = concl th in
            if is_eq c && lhand c = x2
            then REWRITE_RULE[nlt] th else th) THEN
          SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,s),
                  `word_sub (iwc:int32) (word_sub (word 4:int32)
                                                   (iowc:int32))`))
            ASSUME_TAC THENL
           [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                        READ_ZEROTOP_32] THEN
            ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
            ALL_TAC]
        else NO_TAC)]);;

(* the copy of the bytes of `in` that are left: the facts at the state of    *)
(* its entry *)

let S2N_MP_T2B_CPFACTS2_TAC =
  SUBGOAL_THEN `~(val(iosz:int32) < val(word 4:int32) +
        val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))))`
   ASSUME_TAC THENL
   [REWRITE_TAC[S2N_MP_VAL_WORD4] THEN
    S2N_MP_ARITH_WITH
      [`val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))) =
        val iwc - (4 - val iowc)`;
       `LENGTH (d2:byte list) = val(iwc:int32) - (4 - val(iowc:int32))`;
       `LENGTH (d2:byte list) <= tls_num [EL 1 (APPEND (hb:byte list) d1);
          EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]`;
       `4 + tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
                     EL 3 (APPEND hb d1)] <= 17413`;
       `17413 <= val(iosz:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iwc:int32) < val(word_sub (word 4:int32) (iowc:int32)) +
        val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))))`
   ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))) =
        val iwc - (4 - val iowc)`;
       `val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc`;
       `4 - val(iowc:int32) <= val(iwc:int32) - 0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word 4:int32) (iowc:int32)) <= val(iwc:int32)`
   ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(word_sub (word 4:int32) (iowc:int32)) = 4 - val iowc`;
       `4 - val(iowc:int32) <= val(iwc:int32) - 0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(~(word_sub (iwc:int32) (word_sub (word 4:int32)
                                                   (iowc:int32)) = word 0) /\
                  (idata:int64) = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `~((idata:int64) = word 0)` then MP_TAC th else NO_TAC)
        THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let get tm = s2n_mp_asm asl tm in
    let n5b = get (subst [s,`s0:armstate`]
      `read (memory :> bytes (word_add (idata:int64) (word(4 -
        val(iowc:int32))),
                              LENGTH (d2:byte list))) s0 =
       num_of_bytelist (d2:byte list)`) in
    let l2 = get `LENGTH (d2:byte list) = val(iwc:int32) - (4 -
      val(iowc:int32))` in
    ASSUME_TAC(REWRITE_RULE[l2] n5b));;

let S2N_MP_CP_ARGS_T2B2 =
     [`read X0 s`; `read X1 s`;
      `word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))`;
      `idata:int64`; `word_sub (word 4:int32) (iowc:int32)`; `iwc:int32`;
      `num_of_bytelist (d2:byte list)`;
      `iodata:int64`; `iosz:int32`; `word 4:int32`; `word 4:int32`;
      `iofl:byte`; `pc:num`; `read X30 s`; `read SP s`;
      `(imp:string->int64) "__tls_get_addr"`; `(imp:string->int64) "memmove"`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_MP_CP_BASE_T2B2 =
    [`~(val(iwc:int32) < val(word_sub (word 4:int32) (iowc:int32)) +
        val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))))`;
     `~(val(iosz:int32) < val(word 4:int32) +
        val(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))))`;
     `~(iodata:int64 = word 0)`;
     `~(~(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32)) =
          word 0) /\ (idata:int64) = word 0)`];;

(* the copy of nothing (d2 = []) and of the bytes d2 (not empty) *)
let S2N_MP_CP_T2B2A k =
  S2N_MP_CP_RW S2N_MP_CP_ARGS_T2B2
    (S2N_MP_CP_BASE_T2B2 @
     [`word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32)) = word 0`])
    k;;

let S2N_MP_CP_T2B2B k =
  S2N_MP_CP_RW S2N_MP_CP_ARGS_T2B2
    (S2N_MP_CP_BASE_T2B2 @
     [`~(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32)) = word
       0)`;
      `~((idata:int64) = word 0)`]) k;;

let S2N_MP_SUBS_CPT2B2B =
  S2N_MP_SUBS_PH_T2B @ [layout "s2n_stuffer_copy", S2N_MP_CP_T2B2B];;

let S2N_MP_T2B_SPLIT2_TAC =
  ASM_CASES_TAC `word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32)) =
                 word 0`;;

(* val (word 4) is 4 in every fact (the address of the bytes of the second   *)
(* copy and the frame of the call have it): the arithmetic of the rules of   *)
(* disjointness and of the subsumption of frames ignores facts with word     *)

let S2N_MP_T2B_NORM4_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_MP_VAL_WORD4]);;

(* the completeness test of the message after the second copy                *)

let s2n_mp_complete_eq_t2b =
  `word_sub (word_add (word 4:int32) (word_sub (iwc:int32)
              (word_sub (word 4:int32) (iowc:int32)))) (word 4) =
   word(tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
                 EL 3 (APPEND hb d1)])`;;

let S2N_MP_T2B_COMPLETE_SPLIT_TAC =
  ASM_CASES_TAC s2n_mp_complete_eq_t2b THENL
   [S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]];;

(* INC2: the message is still incomplete after the second copy: hb ++ d is   *)
(* shorter than the message *)

let S2N_MP_T2B_INC_INCOMPLETE_TAC =
  W(fun (asl,w) ->
    let get tm = s2n_mp_asm asl tm in
    let el1 = get `EL 1 (APPEND (hb:byte list) d) = EL 1 (APPEND hb d1)` in
    let el2 = get `EL 2 (APPEND (hb:byte list) d) = EL 2 (APPEND hb d1)` in
    let el3 = get `EL 3 (APPEND (hb:byte list) d) = EL 3 (APPEND hb d1)` in
    let apeq = get `APPEND (hb:byte list) d = APPEND (APPEND hb d1) d2` in
    let len4 = REWRITE_RULE[LENGTH_APPEND]
      (get `LENGTH (APPEND (hb:byte list) d1) = 4`) in
    let cmp = get `~(word_sub (word_add (word 4:int32) (word_sub (iwc:int32)
                  (word_sub (word 4:int32) (iowc:int32)))) (word 4) =
                  word(tls_num [EL 1 (APPEND (hb:byte list) d1);
                                EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]))` in
    let x9 = get `LENGTH (d2:byte list) <= tls_num [EL 1 (APPEND (hb:byte list)
      d1);
                    EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]` in
    let l2 = get `LENGTH (d2:byte list) = val(iwc:int32) - (4 -
      val(iowc:int32))` in
    let va = get `val(word_sub (iwc:int32) (word_sub (word 4:int32)
      (iowc:int32))) =
                  val iwc - (4 - val iowc)` in
    let bnd = get `tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb
      d1);
                    EL 3 (APPEND hb d1)] < 2 EXP 24` in
    let vb = REWRITE_RULE[DIMINDEX_32] (ISPEC `iwc:int32` VAL_BOUND) in
    SUBGOAL_THEN `tls_hs_incomplete (APPEND (hb:byte list) d)` ASSUME_TAC THENL
     [REWRITE_TAC[tls_hs_incomplete] THEN DISJ2_TAC THEN
      REWRITE_TAC[el1; el2; el3] THEN
      REWRITE_TAC[apeq] THEN REWRITE_TAC[LENGTH_APPEND] THEN
      SUBGOAL_THEN `~(LENGTH (d2:byte list) =
                      tls_num [EL 1 (APPEND (hb:byte list) d1);
                               EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)])`
        MP_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`word 4:int32`;
                       `word_sub (iwc:int32) (word_sub (word 4:int32)
                                                       (iowc:int32))`;
                       `tls_num [EL 1 (APPEND (hb:byte list) d1);
                                 EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]`]
                      S2N_MP_COMPLETE_WORD) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[S2N_MP_VAL_WORD4] THEN REPEAT CONJ_TAC THENL
           [MAP_EVERY MP_TAC [va; l2]  THEN FIRST_ASSUM(fun th ->
              if concl th = `LENGTH (d2:byte list) =
                  tls_num [EL 1 (APPEND (hb:byte list) d1);
                           EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]`
              then MP_TAC th else NO_TAC) THEN ARITH_TAC;
            MP_TAC bnd THEN ARITH_TAC; ARITH_TAC;
            MAP_EVERY MP_TAC [va; l2; x9; bnd] THEN ARITH_TAC];
          ALL_TAC] THEN
        DISCH_THEN(fun wth -> MP_TAC cmp THEN REWRITE_TAC[wth]);
        ALL_TAC] THEN
      MAP_EVERY MP_TAC [len4; x9] THEN ARITH_TAC;
      ALL_TAC]);;

(* the facts about handshake.io at the end state se of the path INC2 (the    *)
(* two copies, the reread and the wipe): the cursors 0, |u|, |u| and the     *)
(* bytes u = hb ++ d, in the form of s2n_mp_after (the facts have val (word  *)
(* 4) = 4: S2N_MP_T2B_NORM4_TAC) *)

let S2N_MP_T2B_INC_HIO_TAC se =
  let at = s2n_mp_at se in
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let apeq = get `APPEND (hb:byte list) d = APPEND (APPEND hb d1) d2` in
    let len4 = REWRITE_RULE[LENGTH_APPEND]
      (get `LENGTH (APPEND (hb:byte list) d1) = 4`) in
    let l2 = get `LENGTH (d2:byte list) = val(iwc:int32) - (4 -
      val(iowc:int32))` in
    let va = get `val(word_sub (iwc:int32) (word_sub (word 4:int32)
      (iowc:int32))) =
                  val iwc - (4 - val iowc)` in
    SUBGOAL_THEN `LENGTH (APPEND (hb:byte list) d) =
                  4 + val(word_sub (iwc:int32) (word_sub (word 4:int32)
                                                          (iowc:int32)))`
      ASSUME_TAC THENL
     [REWRITE_TAC[apeq] THEN REWRITE_TAC[LENGTH_APPEND] THEN
      MAP_EVERY MP_TAC [len4; l2; va] THEN ARITH_TAC;
      ALL_TAC]) THEN
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let ulen = get `LENGTH (APPEND (hb:byte list) d) =
                    4 + val(word_sub (iwc:int32) (word_sub (word 4:int32)
                                                            (iowc:int32)))` in
    SUBGOAL_THEN `word(LENGTH (APPEND (hb:byte list) d)) =
                  word_add (word 4:int32) (word_sub (iwc:int32)
                                  (word_sub (word 4:int32) (iowc:int32)))`
      ASSUME_TAC THENL
     [REWRITE_TAC[ulen; WORD_ADD; WORD_VAL]; ALL_TAC]) THEN
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let va = get `val(word_sub (iwc:int32) (word_sub (word 4:int32)
      (iowc:int32))) =
                  val iwc - (4 - val iowc)` in
    let l2 = get `LENGTH (d2:byte list) = val(iwc:int32) - (4 -
      val(iowc:int32))` in
    let x9 = get `LENGTH (d2:byte list) <= tls_num [EL 1 (APPEND (hb:byte list)
      d1);
                    EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]` in
    let bnd = get `tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb
      d1);
                    EL 3 (APPEND hb d1)] < 2 EXP 24` in
    let nz = REWRITE_RULE[GSYM VAL_EQ_0]
      (get `~(word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32)) =
              word 0)`) in
    SUBGOAL_THEN `val(word_add (word 4:int32) (word_sub (iwc:int32)
                      (word_sub (word 4:int32) (iowc:int32)))) =
                  4 + val(word_sub iwc (word_sub (word 4:int32) iowc))`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`word 4:int32`;
                     `word_sub (iwc:int32) (word_sub (word 4:int32)
                                                     (iowc:int32))`]
                    S2N_MP_VAL_ADD32) THEN
      REWRITE_TAC[S2N_MP_VAL_WORD4] THEN
      ANTS_TAC THENL [MAP_EVERY MP_TAC [va; l2; x9; bnd] THEN ARITH_TAC;
                      ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(word_add (word 4:int32) (word_sub (iwc:int32)
                      (word_sub (word 4:int32) (iowc:int32)))) <= 4)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `val(word_add (word 4:int32) (word_sub (iwc:int32)
                      (word_sub (word 4:int32) (iowc:int32)))) =
                  4 + val(word_sub iwc (word_sub (word 4:int32) iowc))`
        then REWRITE_TAC[th] else NO_TAC) THEN
      MP_TAC nz THEN ARITH_TAC;
      ALL_TAC]) THEN
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let wlen = get `word(LENGTH (APPEND (hb:byte list) d)) =
                  word_add (word 4:int32) (word_sub (iwc:int32)
                                  (word_sub (word 4:int32) (iowc:int32)))` in
    let nle = get `~(val(word_add (word 4:int32) (word_sub (iwc:int32)
                      (word_sub (word 4:int32) (iowc:int32)))) <= 4)` in
    let wc = get (at `read (memory :> bytes32 (word_add conn (word 1900))) s9 =
                      word_add (word 4:int32) (word_sub (iwc:int32)
                               (word_sub (word 4:int32) (iowc:int32)))`) in
    let hw = get (at `read (memory :> bytes32 (word_add conn (word 1904))) s9 =
        (if val(word_add (word 4:int32) (word_sub (iwc:int32)
                      (word_sub (word 4:int32) (iowc:int32)))) <= 4
         then word 4
         else word_add (word 4:int32) (word_sub iwc
                      (word_sub (word 4:int32) iowc))):int32`) in
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1900))) s9 =
                      word(LENGTH (APPEND (hb:byte list) d))`) ASSUME_TAC THENL
     [REWRITE_TAC[wlen] THEN ACCEPT_TAC wc; ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1904))) s9 =
                      word(LENGTH (APPEND (hb:byte list) d))`) ASSUME_TAC THENL
     [REWRITE_TAC[wlen] THEN MP_TAC hw THEN REWRITE_TAC[nle; COND_CLAUSES];
      ALL_TAC]) THEN
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let apeq = get `APPEND (hb:byte list) d = APPEND (APPEND hb d1) d2` in
    let len4 = get `LENGTH (APPEND (hb:byte list) d1) = 4` in
    let l2 = get `LENGTH (d2:byte list) = val(iwc:int32) - (4 -
      val(iowc:int32))` in
    let hq_f = get (at `read (memory :> bytelist (word_add (iodata:int64) (word
      0),
                  LENGTH (APPEND (hb:byte list) d1))) s9 = APPEND hb d1`) in
    let d2_f = get (at `read (memory :> bytes (word_add (iodata:int64) (word
      4),
                  val(iwc:int32) - (4 - val(iowc:int32)))) s9 =
                  num_of_bytelist (d2:byte list)`) in
    SUBGOAL_THEN (at `read (memory :> bytelist (iodata:int64,
                         LENGTH (APPEND (hb:byte list) d))) s9 = APPEND hb d`)
      ASSUME_TAC THENL
     [REWRITE_TAC[apeq] THEN
      ONCE_REWRITE_TAC[S2N_MP_BYTELIST_APPEND] THEN
      CONJ_TAC THENL
       [MP_TAC hq_f THEN REWRITE_TAC[WORD_ADD_0];
        REWRITE_TAC[len4; READ_BYTELIST_EQ_BYTES] THEN
        MP_TAC d2_f THEN REWRITE_TAC[GSYM l2]];
      ALL_TAC]);;

let S2N_MP_T2B_INC_TAC =
  S2N_MP_T2B_INC_INCOMPLETE_TAC THEN S2N_MP_T2B_POS_TAC THEN
  S2N_MP_T2B_NORM4_TAC THEN
  S2N_MP_HIDE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [layout "s2n_record_wipe"] THEN
  S2N_MP_UNHIDE_TAC THEN S2N_MP_RW_FACTS_TAC THEN S2N_MP_HIDE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [] THEN
  S2N_MP_UNHIDE_TAC THEN
  S2N_MP_EXIT_TAC S2N_MP_T2B_INC_HIO_TAC;;

(* ------------------------------------------------------------------------- *)
(* T2b: the unprocessed bytes u = hb ++ d of the pass level appear in the    *)
(* goal as (hb ++ d1) ++ d2 (the equation of the split of d): rewrite back.  *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_ueq_tm =
 `APPEND (hb:byte list) (d:byte list) =
  APPEND (APPEND hb (d1:byte list)) (d2:byte list)`;;

let S2N_MP_U_NORM_TAC =
  W(fun (asl,_) ->
    match (try Some(snd(find (fun (_,th) -> concl th = s2n_mp_ueq_tm) asl))
           with Failure _ -> None) with
      Some eq -> REWRITE_TAC[GSYM eq]
    | None -> ALL_TAC);;

let S2N_MP_OK_POST_TAC se =
  S2N_MP_U_NORM_TAC THEN S2N_MP_OK_POST_TAC se;;

(* ------------------------------------------------------------------------- *)
(* S2N_MP_EXIT_TAC of part46.ml and the tactics built on it, rebuilt after *)
(* part52.ml: the closure of the first one captured the version of *)
(* S2N_MP_OK_POST_TAC without the rewriting back of the unprocessed bytes *)
(* u = hb ++ d (S2N_MP_U_NORM_TAC), which an exit of T2b needs *)
(* (Failure "tryfind" at its last step).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_EXIT_TAC (hio_tac:term->tactic) =
  S2N_MP_STACK_CANON_FROM "s0" THEN
  S2N_MP_HIOBLOB_FACT_TAC THEN S2N_MP_TAIL_REGIONS_TAC THEN
  S2N_MP_HIOBLOB_REGION_TAC THEN
  W(fun (asl,w) ->
    let se = rand w in
    S2N_MP_FRAME_FACT_TO_TAC s2n_mp_exit_w1 se THEN
    S2N_MP_COARSE_FRAME_TAC se THEN S2N_MP_FINAL_TAC THEN
    S2N_MP_DROP_COARSE_TAC se THEN
    SUBGOAL_THEN (s2n_mp_at se `(heap_repr:H->armstate->bool) h s9`)
      ASSUME_TAC THENL
     [S2N_MP_HEAP_KEEP_W S2N_MP_EXIT_WIN_TAC; ALL_TAC] THEN
    S2N_MP_HIO_APART2_TAC THEN hio_tac se THEN
    S2N_MP_WBUF_FRAME_TAC se THEN S2N_MP_OK_ABS_TAC THEN
    S2N_MP_AFTER_TAC se THEN
    S2N_MP_OK_HEAD_TAC se THEN S2N_MP_OK_POST_TAC se);;

let S2N_MP_T2B_INC_TAC =
  S2N_MP_T2B_INC_INCOMPLETE_TAC THEN S2N_MP_T2B_POS_TAC THEN
  S2N_MP_T2B_NORM4_TAC THEN
  S2N_MP_HIDE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [layout "s2n_record_wipe"] THEN
  S2N_MP_UNHIDE_TAC THEN S2N_MP_RW_FACTS_TAC THEN S2N_MP_HIDE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [] THEN
  S2N_MP_UNHIDE_TAC THEN
  S2N_MP_EXIT_TAC S2N_MP_T2B_INC_HIO_TAC;;
