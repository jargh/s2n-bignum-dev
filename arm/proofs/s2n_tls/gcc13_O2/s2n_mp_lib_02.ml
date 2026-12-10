(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 2 of 10 of the tactics and the lemmas for the proofs of the paths of *)
(* the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_01.ml";;

(* ------------------------------------------------------------------------- *)
(* Facts about handshake.io at a state s of a path (the non-NULL blob, the *)
(* length of hb, the four bytes of the header when there are four), and the  *)
(* separation of the blocks of the allocator from the regions that the code *)
(* writes. *)
(* ------------------------------------------------------------------------- *)

(* the server waits (tls_srv_reads), so handshake.io has not been freed: the *)
(* second disjunct of s2n_int_hio is for the traces with both Finished      *)
(* messages (TLS_SRV_READS_NFIN of common/tls13_server_nfin.ml)              *)

let S2N_MP_STATE = W(fun (asl,w) -> ALL_TAC);;

let s2n_mp_cur_s w =
  match w with
    Comb(_,(Var(sn,_) as s)) when String.length sn > 1 && sn.[0] = 's' -> s
  | _ -> failwith "s2n_mp_cur_s";;

(* handshake.io is allocated: iodata is not NULL, in the live block of size  *)
(* iosz at least 17413 *)

let S2N_MP_HIO_ALLOC_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && has_const_named "MEM" (concl th) &&
       can (find_term (fun t -> t = `iodata:int64`)) (concl th) &&
       has_const_named "tls_nfin" (concl th)
    then
      DISJ_CASES_THEN2 STRIP_ASSUME_TAC
        (fun th2 ->
           FIRST_ASSUM(fun r ->
             if has_const_named "tls_srv_reads" (concl r) then
               MP_TAC(MATCH_MP TLS_SRV_READS_NFIN r) THEN
               MP_TAC th2 THEN CONV_TAC TAUT
             else NO_TAC)) th
    else NO_TAC);;

(* the bytes of hb in handshake.io: LENGTH hb, and the four bytes of the     *)
(* header (when 3 < val iowc) in the form of s2n_handshake_parse_header     *)

let S2N_MP_HB_LEN_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    SUBGOAL_THEN `LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`
     ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_add (iodata:int64) (word(val(iorc:int32)))`;
                    `val(iowc:int32) - val(iorc:int32)`; s]
                   S2N_MP_LENGTH_BYTELIST) THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

let S2N_MP_HDR4_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    MP_TAC(SPECL [`hb:byte list`;
                  `word_add (iodata:int64) (word(val(iorc:int32)))`; s]
                 S2N_MP_HDR4) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(fun th ->
          if concl th = `LENGTH (hb:byte list) =
                         val(iowc:int32) - val(iorc:int32)` then
            REWRITE_TAC[th] THEN
            FIRST_ASSUM(fun th2 ->
              if concl th2 = `3 < val(iowc:int32)` then
                MP_TAC th2 THEN
                FIRST_ASSUM(fun th3 ->
                  if concl th3 = `val(iorc:int32) = 0` then
                    MP_TAC th3 THEN ARITH_TAC else NO_TAC)
              else NO_TAC)
          else NO_TAC);
        FIRST_X_ASSUM(fun th ->
          if concl th = `LENGTH (hb:byte list) =
                         val(iowc:int32) - val(iorc:int32)` then
            REWRITE_TAC[th] THEN FIRST_ASSUM ACCEPT_TAC
          else NO_TAC)];
      DISCH_THEN STRIP_ASSUME_TAC] THEN
    FIRST_ASSUM(fun th0 ->
      if concl th0 = `val(iorc:int32) = 0` then
        RULE_ASSUM_TAC(fun th ->
          if (try is_eq(concl th) &&
                  free_in `word_add (iodata:int64) (word(val(iorc:int32)))`
                          (lhand(concl th)) &&
                  has_const_named "bytelist" (concl th)
              with Failure _ -> false)
          then REWRITE_RULE[th0] th else th)
      else NO_TAC));;

(* the live blocks (the connection, the blob of handshake.io) are contained  *)
(* in regions of the allocator, so they are apart from everything that is    *)
(* apart from the regions (the stack window, the TLS block, the callbacks'   *)
(* region ...) and from each other *)

let S2N_MP_NONNULL_OFF = prove
 (`!x:int64 k. val x + k < 2 EXP 64 /\ 0 < k ==> ~(word_add x (word k) = word
   0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(x:int64) + k) MOD 2 EXP 64 = val x + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_MP_NONNULL_SP = prove
 (`!sp:int64 a b. b <= a /\ a - b < val sp
                  ==> ~(word_add (word_sub sp (word a)) (word b) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `word_add (word_sub sp (word a)) (word b):int64 =
                word_sub sp (word(a - b))` SUBST1_TAC THENL
   [SUBGOAL_THEN `word a:int64 = word_add (word b) (word(a - b))`
      SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC WORD_RULE];
    REWRITE_TAC[WORD_SUB_EQ_0] THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(a - b) MOD 2 EXP 64 = a - b` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC;
      ASM_ARITH_TAC]]);;

let S2N_MP_NEQ_SYM = prove
 (`!a b:int64. ~(a = b) ==> ~(b = a)`, MESON_TAC[]);;

let S2N_MP_NEQ_PAIR = prove
 (`!p1 p2:int64 n1 n2:num. ~(p1 = p2) ==> ~((p1,n1) = (p2,n2))`,
  REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

let S2N_MP_APART_TAC =
  W(fun (asl,w) ->
    let thms = map snd asl in
    let asm p = find (fun th -> p (concl th)) thms in
    let am = asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr0 = asm (fun c ->
      match strip_comb c with
        v,[_;Var("s0",_)] -> v = hr | _ -> false) in
    let h,s0 = match snd(strip_comb(concl hr0)) with
        [h;s0] -> h,s0 | _ -> failwith "heap_repr" in
    let livet = mk_comb(live,h) in
    let blocks = filter (fun th ->
      match concl th with
        Comb(Comb(Const("MEM",_),Comb(Comb(Const(",",_),_),_)),l) -> l = livet
      | _ -> false) thms in
    let exths = map (fun mth ->
      let p,n = dest_pair(rand(rator(concl mth))) in
      MP (ISPECL [regions;align;hr;live;alloc;free;h;s0;p;n]
                 S2N_MP_LIVE_REGION) (CONJ am (CONJ hr0 mth))) blocks in
    let aths = filter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l) ->
          l = regions
      | _ -> false) thms in
    let wrapth = asm (fun c ->
      match c with
        Comb(Comb(Const("ALL",_),_),l) ->
          l = regions && can (find_term (fun t -> t = `2 EXP 64`)) c &&
          not (can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "nonoverlapping")) c)
      | _ -> false) in
    let facts = flat(map (fun eth ->
      map (fun ath ->
        REWRITE_RULE[NONOVERLAPPING_CLAUSES]
          (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth ath))) aths) exths)
            in
    let nowraps = map (fun eth ->
      let x,k = dest_pair(rand(rand(rator(concl eth)))) in
      MP (ISPECL [regions;x;k] S2N_HSL_EX_NOWRAP) (CONJ eth wrapth)) exths in
    let pwth =
      CONJUNCT1(CONJUNCT2(MP (SPECL [h;s0]
        (CONJUNCT1(REWRITE_RULE[allocator_model] am))) hr0)) in
    let pairs = flat(map (fun m1 -> map (fun m2 -> (m1,m2)) blocks) blocks) in
    let pfacts = mapfilter (fun (m1,m2) ->
      let b1 = rand(rator(concl m1)) and b2 = rand(rator(concl m2)) in
      let p1 = fst(dest_pair b1) and p2 = fst(dest_pair b2) in
      if p1 = p2 then fail() else
      let neq = tryfind (fun th ->
        let c = concl th in
        if c = mk_neg(mk_eq(p1,p2)) then th
        else if c = mk_neg(mk_eq(p2,p1)) then
          MP (SPECL [p2;p1] S2N_MP_NEQ_SYM) th
        else fail()) thms in
      let nepair = MP (SPECL [p1;p2;snd(dest_pair b1);snd(dest_pair b2)]
                         S2N_MP_NEQ_PAIR) neq in
      REWRITE_RULE[NONOVERLAPPING_CLAUSES]
        (MATCH_MP S2N_HSL_PAIRWISE_NONOV
          (CONJ pwth (CONJ m1 (CONJ m2 nepair))))) pairs in
    MAP_EVERY ASSUME_TAC exths THEN
    MAP_EVERY ASSUME_TAC facts THEN
    MAP_EVERY ASSUME_TAC nowraps THEN
    MAP_EVERY ASSUME_TAC pfacts);;

(* the calls of the callees: the instances of their statements *)

let S2N_MP_PH =
  S2N_MP_SIM S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_MP_SUBS_PH =
  S2N_MP_SUBS @
  [layout "s2n_handshake_parse_header",
   (fun k -> S2N_MP_PH
     [`read X0 s`; `read X1 s`; `read X2 s`; `iodata:int64`; `iosz:int32`;
      `iorc:int32`; `iowc:int32`; `HD (hb:byte list)`;
      `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`; `pc:num`;
      `read X30 s`; `read SP s`; `(imp:string->int64) "__tls_get_addr"`;
      `(imp:string->int64) "memmove"`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] k)];;

(* the facts of the precondition of the call of s2n_handshake_parse_header   *)
(* on handshake.io that are about addresses and sizes *)

let S2N_MP_PH_PRE_TAC =
  SUBGOAL_THEN `~(word_add (conn:int64) (word 1872) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_NONNULL_OFF THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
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
  SUBGOAL_THEN `val(iowc:int32) <= val(iosz:int32)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iowc:int32) < val(iorc:int32) + 4)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC];;

(* the callee's postcondition is an assumption of the form if c then A else  *)
(* B: with the facts that decide the conditions it becomes its conjuncts     *)

let s2n_mp_is_cond th =
  match concl th with
    Comb(Comb(Comb(Const("COND",_),_),_),_) -> true
  | _ -> false;;

let S2N_MP_COND_TAC facts =
  W(fun (asl,w) ->
    let conds = filter (fun (_,th) -> s2n_mp_is_cond th) asl in
    MAP_EVERY (fun (_,th) ->
      let th' = REWRITE_RULE (ADD_CLAUSES::facts) th in
      if s2n_mp_is_cond th' then ALL_TAC
      else
        FIRST_X_ASSUM(fun t -> if concl t = concl th then ALL_TAC
                               else NO_TAC) THEN
        MAP_EVERY ASSUME_TAC (CONJUNCTS th')) conds);;

(* S2N_SUBROUTINE_SIM_TAC with the instance of the callee's statement *)
(* rewritten with facts of the goal first: the conditions of its *)
(* postcondition (if c then A else B) are decided by the facts of the path, *)
(* so that the simulation keeps the PC fact of the return and the facts of A *)
(* or B as separate assumptions (a conditional postcondition loses them) *)

let S2N_MP_SIM_RW (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 (rwterms:term list) n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    W(fun (asl,w) ->
      let rw = map (fun t ->
        let th = snd(find (fun (_,th) -> concl th = t) asl) in
        if is_neg t then EQF_INTRO th
        else if is_eq t then th
        else EQT_INTRO th) rwterms in
      let subth_specl =
        try SPECL ilist subth with Failure _ ->
          failwith "S2N_MP_SIM_RW: subth vars do not match ilist0" in
      let subth_rw = REWRITE_RULE (ADD_CLAUSES::SUB_0::VAL_WORD_0::rw)
        subth_specl in
      MP_TAC(TWEAK_PC_OFFSET subth_rw) THEN
      ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                      MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                      MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                      MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
      REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      TRY(ANTS_TAC THENL
       [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
        ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
        TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
        (NONOVERLAPPING_TAC ORELSE
         DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
         DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
         (DISCH_TAC THEN REPEAT CONJ_TAC THEN
          (NONOVERLAPPING_TAC ORELSE
           (MATCH_MP_TAC NONOVERLAPPING_MODULO_TRIVIAL THEN
            DISJ1_TAC THEN REFL_TAC))));
        ALL_TAC]) THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
      ASM_REWRITE_TAC[] THEN
      ARM_BIGSTEP_TAC execth sname' THEN
      W(fun (_,w) ->
        match w with
          Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
            RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
        | _ ->
            REWRITE_TAC[ADD_CLAUSES] THEN
            (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
             (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
            (PRINT_GOAL_TAC THEN FAIL_TAC
              "S2N_MP_SIM_RW: could not discharge the precondition")));;

let S2N_MP_PH_ARGS =
     [`read X0 s`; `read X1 s`; `read X2 s`; `iodata:int64`; `iosz:int32`;
      `iorc:int32`; `iowc:int32`; `HD (hb:byte list)`;
      `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`; `pc:num`;
      `read X30 s`; `read SP s`; `(imp:string->int64) "__tls_get_addr"`;
      `(imp:string->int64) "memmove"`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`];;

let S2N_MP_PH_RW = S2N_MP_SIM_RW
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_MP_EXEC,
   S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* the call in the case that the header is complete (4 bytes) and the blob   *)
(* is not NULL: the postcondition is that of success *)

let S2N_MP_PH_OK k =
  S2N_MP_PH_RW S2N_MP_PH_ARGS
    [`~(val(iowc:int32) < val(iorc:int32) + 4)`; `~(iodata:int64 = word 0)`]
      k;;

let S2N_MP_SUBS_PH_OK =
  S2N_MP_SUBS @
  [layout "s2n_handshake_parse_header", S2N_MP_PH_OK];;

(* the room: the message that hb starts fits the capacity of handshake.io    *)

let S2N_MP_ROOM_HB_TAC =
  SUBGOAL_THEN `4 <= LENGTH (hb:byte list)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (hb:byte list) =
                    val(iowc:int32) - val(iorc:int32)` then
        REWRITE_TAC[th] THEN S2N_VAL_ARITH_TAC
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb] <= 17413`
   ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      has_const_named "s2n_mp_room" (concl th))) THEN
    REWRITE_TAC[s2n_mp_room] THEN
    MP_TAC(SPECL [`hb:byte list`; `d:byte list`] S2N_MP_EL_APPEND4) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[LENGTH_APPEND] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = `4 <= LENGTH (hb:byte list)` then MP_TAC th
      else NO_TAC) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(65536 < tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb])`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb] <=
        17413`
      then MP_TAC th THEN ARITH_TAC else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3
    hb]):int32) =
                tls_num [EL 1 hb; EL 2 hb; EL 3 hb]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_VAL_WORD32 THEN
    FIRST_ASSUM(fun th ->
      if concl th = `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb] < 2 EXP
        24`
      then MP_TAC th THEN ARITH_TAC else NO_TAC);
    ALL_TAC];;

(* linear arithmetic with the assumptions about numbers that may mention    *)
(* val of words (but not the state)                                         *)

let (S2N_MP_NUM_ARITH_TAC:tactic) =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="]
  and avoiders = ["read"; "write"; "MEM"; "bit"; "live"] in
  let avoiderp tm =
    match tm with Const(n,_) -> mem n avoiders | _ -> false in
  let filtered tm =
    (is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm))) &&
    not(can (find_term avoiderp) tm) in
  W(fun (asl,w) ->
    let asl' = filter (fun (_,th) -> filtered(concl th)) asl in
    MAP_EVERY (MP_TAC o snd) asl' THEN CONV_TAC ARITH_RULE);;

(* arithmetic with exactly the assumptions given *)

let S2N_MP_ARITH_WITH (terms:term list) : tactic =
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
    if concl th = t then MP_TAC th else NO_TAC)) terms THEN
  CONV_TAC ARITH_RULE;;

(* ------------------------------------------------------------------------- *)
(* The buffer that holds the record (the blob of buffer_in, of which `in` is *)
(* a view after the 5 bytes of the header) is apart from the regions that    *)
(* the code writes, as the live blocks of the allocator are.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_BLK_APART = prove
 (`!regions align heap_repr live alloc free (h:H) (s:armstate) (b:int64)
    (n:num) (y:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (b = word 0 \/ MEM (b,n) (live h)) /\
     ALL (nonoverlapping y) regions
     ==> nonoverlapping (b,(if b = word 0 then 0 else n)) y`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`y:int64#num`,`y:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `m:num`] THEN
  ASM_CASES_TAC `b = word 0:int64` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN REFL_TAC;
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`;
                   `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                   `free:H->int64->H`; `h:H`; `s:armstate`; `b:int64`;
                   `n:num`] S2N_MP_LIVE_REGION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

let S2N_MP_IN_CONT_NZ = prove
 (`!(isize:int32) (bdata:int64) (bsz:int32).
     val isize + 5 <= val bsz /\ (bdata = word 0 ==> bsz = word 0) /\
     val bdata + val bsz < 2 EXP 64
     ==> ~(bdata = word 0) /\
         contained (word_add bdata (word 5),val isize) (bdata,val bsz)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `bsz = word 0:int32` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `val(bsz:int32) = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `bsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ARITH_TAC]);;

let S2N_MP_IN_CONT = prove
 (`!(idata:int64) (isize:int32) (bdata:int64) (bsz:int32).
     (idata = word 0 ==> isize = word 0) /\
     (idata = word 0 \/
      idata = word_add bdata (word 5) /\ val isize + 5 <= val bsz) /\
     (bdata = word 0 ==> bsz = word 0) /\ val bdata + val bsz < 2 EXP 64
     ==> contained (idata,val isize)
                   (bdata,(if bdata = word 0 then 0 else val bsz))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `idata = word 0:int64` THENL
   [SUBGOAL_THEN `isize = word 0:int32` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD_0; CONTAINED_TRIVIAL];
    MP_TAC(SPECL [`isize:int32`; `bdata:int64`; `bsz:int32`] S2N_MP_IN_CONT_NZ)
      THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_MESON_TAC[]]);;

(* the facts about the data of `in`: contained in the blob of buffer_in, so  *)
(* apart from what that blob is apart from (the regions of the allocator's   *)
(* frame facts, the connection, the blob of handshake.io)                    *)

let S2N_MP_INBUF_TAC =
  W(fun (asl,w) ->
    let thms = map snd asl in
    let asm p = find (fun th -> p (concl th)) thms in
    let am = asm (fun c ->
      try fst(dest_const(fst(strip_comb c))) = "allocator_model"
      with Failure _ -> false) in
    let regions,align,hr,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let hr0 = asm (fun c ->
      match strip_comb c with
        v,[_;Var("s0",_)] -> v = hr | _ -> false) in
    let h,s0 = match snd(strip_comb(concl hr0)) with
        [h;s0] -> h,s0 | _ -> failwith "heap_repr" in
    let bufmem = asm (fun c ->
      is_imp c && lhand c = `bit 0 (bfl:byte)` && has_const_named "MEM" c) in
    let bit0 = asm (fun c -> c = `bit 0 (bfl:byte)`) in
    let bm = MP bufmem bit0 in
    let h1 = asm (fun c -> c = `(idata:int64) = word 0 ==> (isize:int32) = word
      0`) in
    let h2 = asm (fun c ->
      c = `(idata:int64) = word 0 \/ idata = word_add (bdata:int64) (word 5)
        /\ val(isize:int32) + 5 <= val(bsz:int32)`) in
    let h3 = asm (fun c -> c = `(bdata:int64) = word 0 ==> (bsz:int32) = word
      0`) in
    let h4 = asm (fun c -> c = `val(bdata:int64) + val(bsz:int32) < 2 EXP 64`)
      in
    let cin = MATCH_MP S2N_MP_IN_CONT (CONJ h1 (CONJ h2 (CONJ h3 h4))) in
    let z = rand(rator(concl cin)) in
    let blk = rand(rand(rator(concl cin))) in
    ignore blk;
    let zterm = rand(concl cin) in
    let aths = filter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l) ->
          l = regions
      | _ -> false) thms in
    let nsym a b = EQ_MP (ISPECL [a;b] S2N_HSL_NONOV_SYM) in
    let from_regions = map (fun ath ->
      let y = rand(rator(concl ath)) in
      let y = (match concl ath with
                 Comb(Comb(_,Comb(_,y)),_) -> y | _ -> failwith "y") in
      let blky = MP (ISPECL [regions;align;hr;live;alloc;free;h;s0;
                             `bdata:int64`; `val(bsz:int32)`; y]
                        S2N_MP_BLK_APART)
                    (CONJ am (CONJ hr0 (CONJ bm ath))) in
      MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cin (nsym zterm y blky))) aths in
    let from_pairs = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) ->
          if b = zterm then
            MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cin th)
          else if a = zterm then
            MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cin (nsym zterm b th))
          else fail()
      | _ -> fail()) thms in
    MAP_EVERY ASSUME_TAC
      (map (REWRITE_RULE[NONOVERLAPPING_CLAUSES])
        (from_regions @ from_pairs)));;

(* the high water mark of header_in is at most its size, 5 (the inline       *)
(* buffer of the record header): the apartness of the wiped bytes from the *)
(* struct that follows it *)

let S2N_MP_HHWM_TAC =
  SUBGOAL_THEN `val(hsz:int32) = 5` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `hsz:int32 = word 5` then
        REWRITE_TAC[th; VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `val(hhwm:int32) <= 5` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH [`val(hhwm:int32) <= val(hsz:int32)`;
                       `val(hsz:int32) = 5`];
    ALL_TAC];;

(* the values of the fields of the connection at the entry state, as one     *)
(* assumption (the simulation replaces the facts about s0 by facts about the *)
(* later states): the lemmas that relate the entry and the end of a path     *)
(* need them *)

let S2N_MP_KEEP_GH_TAC =
  W(fun (asl,w) ->
    ASSUME_TAC (end_itlist CONJ (s2n_mp_ghost_eqs asl)));;

let S2N_MP_FACTS2_TAC =
  S2N_MP_FACTS_TAC THEN S2N_MP_HIO_ALLOC_TAC THEN S2N_MP_INBUF_TAC THEN
  S2N_MP_HHWM_TAC THEN S2N_MP_KEEP_GH_TAC;;

(* constants of the paths: the comparison with an immediate, the writes of
   the *)
(* frame of the failure of a path after the copies                           *)

let S2N_MP_HI_CONST k =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; mk_comb(`word:num->int32`,mk_small_numeral k)]
            S2N_WORD_HI_LEMMA));;

let s2n_mp_rt_pc_tac =
  let rt13 = `tls13_sm_record_type_gcc13_O2 (EL (val (mn32:int32))
    (tls13_handshake_row_gcc13_O2 (val (ht32:int32))))` in
  let bnd = CONJUNCT1 (SPEC `EL (val (mn32:int32))
    (tls13_handshake_row_gcc13_O2 (val (ht32:int32)))`
    TLS13_SM_BOUNDS_GCC13_O2) in
  S2N_PC_TAC[MP (SPECL [rt13; `23`] S2N_MP_CMP_BYTE) (CONJ bnd (ARITH_RULE `23
    < 256`))];;

let s2n_mp_hr_w = `[word_sub stackpointer (word (sk + 130720)),sk + 130720;
                    tlsb:int64,36; conn:int64,4280;
                    iodata:int64,val(iosz:int32)]`;;

(* ------------------------------------------------------------------------- *)
(* The second copy of a path with the header complete: the numbers. *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_n = `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`;;
let s2n_mp_need =
  `word_sub (word_add (word(tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb])
                       :int32) (word 4)) (iowc:int32)`;;
let s2n_mp_avail = `word_sub (iwc:int32) (irc:int32)`;;

let S2N_MP_NO_X9_TAC =
  W(fun (asl,w) ->
    let ex = snd(find (fun (_,th) -> has_const_named "tls_srv_exit" (concl th)
                                    && is_neg (concl th)) asl) in
    let p = el 0 (snd(strip_comb(rand(concl ex)))) in
    let th = ISPECL [p; `cfg:tls_cfg`; `g:tls_ghost`; `hb:byte list`;
                     `d:byte list`; `ri':tls_rec list`; `p:bool`]
                    S2N_MP_NO_X9 in
    MP_TAC th THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             REWRITE_TAC[LENGTH_APPEND] THEN
             FIRST_ASSUM(fun th ->
               if concl th = `4 <= LENGTH (hb:byte list)` then MP_TAC th
               else NO_TAC) THEN ARITH_TAC];
      DISCH_THEN(fun th -> ASSUME_TAC th)]);;

let S2N_MP_T1_NUM_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    SUBGOAL_THEN `LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`
     ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_add (idata:int64) (word(val(irc:int32)))`;
                    `val(iwc:int32) - val(irc:int32)`; s]
                   S2N_MP_LENGTH_BYTELIST) THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  S2N_MP_NO_X9_TAC THEN
  SUBGOAL_THEN `val(iowc:int32) + (val(iwc:int32) - val(irc:int32)) <=
                4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`hb:byte list`; `d:byte list`] S2N_MP_EL_APPEND4) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `4 <= LENGTH (hb:byte list)` then ACCEPT_TAC th
        else NO_TAC);
      ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND]) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC];;

(* the bytes of d as a number, in the form that the call of the copy needs   *)

let S2N_MP_XD_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    SUBGOAL_THEN
      (subst [s,`s:armstate`]
       `read (memory :> bytes(word_add (idata:int64) (word(val(irc:int32))),
                              val(word_sub (iwc:int32) (irc:int32)))) s =
        xd`) ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `val(word_sub (iwc:int32) (irc:int32)) =
                       val iwc - val irc`
        then REWRITE_TAC[th] else NO_TAC) THEN
      FIRST_ASSUM(fun th ->
        if concl th = subst [s,`s:armstate`]
          `read (memory :> bytes(word_add (idata:int64)
                                   (word(val(irc:int32))),
                                 val(iwc:int32) - val(irc:int32))) s = xd`
        then ACCEPT_TAC th else NO_TAC);
      ALL_TAC] THEN
    (* the form that the instance of the copy has: the read cursor is 0 *)
    FIRST_ASSUM(fun th ->
      if concl th = subst [s,`s:armstate`]
        `read (memory :> bytes(word_add (idata:int64)
                                 (word(val(irc:int32))),
                               val(iwc:int32) - val(irc:int32))) s = xd`
      then
        FIRST_ASSUM(fun th2 ->
          if concl th2 = `val(irc:int32) = 0`
          then ASSUME_TAC(REWRITE_RULE[th2] th) else NO_TAC)
      else NO_TAC) THEN
    (* the number xd is that of the bytes d (a fact without a state: the     *)
    (* bytes of `in` are not known after the copy, which may overlap them)  *)
    FIRST_ASSUM(fun thx ->
      if concl thx = subst [s,`s:armstate`]
        `read (memory :> bytes(word_add (idata:int64)
                                 (word(val(irc:int32))),
                               val(iwc:int32) - val(irc:int32))) s = xd`
      then
        FIRST_ASSUM(fun thd ->
          if concl thd = subst [s,`s:armstate`]
            `read (memory :> bytelist(word_add (idata:int64)
                                        (word(val(irc:int32))),
                                      val(iwc:int32) - val(irc:int32))) s =
             (d:byte list)`
          then ASSUME_TAC(TRANS (SYM thx)
                 (CONJUNCT2(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] thd)))
          else NO_TAC)
      else NO_TAC));;

let S2N_MP_T1_INC_TAC =
  SUBGOAL_THEN `val(iowc:int32) < 4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL
    3 hb]`
   ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "tls_hs_incomplete"
      with Failure _ -> false)) THEN
    REWRITE_TAC[tls_hs_incomplete] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word_add (word(tls_num [EL 1 (hb:byte list); EL 2
    hb;
                    EL 3 hb]):int32) (word 4)) (iowc:int32)) =
                (tls_num [EL 1 hb; EL 2 hb; EL 3 hb] + 4) - val iowc`
                  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (word(tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3
     hb])
                    :int32) (word 4)`; `iowc:int32`] S2N_MP_VAL_SUB32) THEN
    MP_TAC(SPEC `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`
                S2N_MP_VAL_ADD4) THEN
    ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_VAL_SUB32 THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_MP_XD_TAC;;

let S2N_MP_CP_ARGS_T1 =
     [`read X0 s`; `read X1 s`; `word_sub (iwc:int32) (irc:int32)`;
      `idata:int64`; `irc:int32`; `iwc:int32`;
      `xd:num`;
      `iodata:int64`; `iosz:int32`; `iowc:int32`; `iohwm:int32`; `iofl:byte`;
      `pc:num`; `read X30 s`; `read SP s`;
      `(imp:string->int64) "__tls_get_addr"`; `(imp:string->int64) "memmove"`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_MP_CP_RW = S2N_MP_SIM_RW
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_MP_EXEC,
   S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_MP_CP_BASE_RW =
    [`~(val(iwc:int32) < val(irc:int32) + val(word_sub iwc irc))`;
     `~(val(iosz:int32) < val(iowc:int32) + val(word_sub (iwc:int32) irc))`;
     `~(iodata:int64 = word 0)`;
     `~(~(word_sub (iwc:int32) (irc:int32) = word 0) /\ (idata:int64) = word
       0)`];;

(* the copy of d when there is nothing left in `in` (the length is 0)       *)
let S2N_MP_CP_T1A k =
  S2N_MP_CP_RW S2N_MP_CP_ARGS_T1
    (S2N_MP_CP_BASE_RW @ [`word_sub (iwc:int32) (irc:int32) = word 0`]) k;;

(* the copy of the bytes d (not empty: `in` has data) *)
let S2N_MP_CP_T1B k =
  S2N_MP_CP_RW S2N_MP_CP_ARGS_T1
    (S2N_MP_CP_BASE_RW @ [`~(word_sub (iwc:int32) (irc:int32) = word 0)`;
                          `~((idata:int64) = word 0)`]) k;;

let S2N_MP_SUBS_CPA =
  S2N_MP_SUBS_PH_OK @ [layout "s2n_stuffer_copy", S2N_MP_CP_T1A];;
let S2N_MP_SUBS_CPB =
  S2N_MP_SUBS_PH_OK @ [layout "s2n_stuffer_copy", S2N_MP_CP_T1B];;

(* the register facts of the csel at the copy: the length is the bytes left  *)
(* in `in` (the other one, the bytes that the message lacks, is the class
   X9) *)

let S2N_MP_T1_CASE_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let x2 = mk_comb(`read X2:armstate->int64`,s) in
    RULE_ASSUM_TAC(fun th ->
      let c = concl th in
      if is_eq c && lhand c = x2
      then REWRITE_RULE[WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA] th else th) THEN
    ASM_CASES_TAC
      `val(word_sub (word_add (word(tls_num [EL 1 (hb:byte list); EL 2 hb;
                      EL 3 hb]):int32) (word 4)) (iowc:int32)) <
       val(word_sub (iwc:int32) (irc:int32))` THENL
     [SUBGOAL_THEN `F` CONTR_TAC THEN S2N_MP_NUM_ARITH_TAC;
      RULE_ASSUM_TAC(fun th ->
        let c = concl th in
        if is_eq c && lhand c = x2
        then REWRITE_RULE[ASSUME
          `~(val(word_sub (word_add (word(tls_num [EL 1 (hb:byte list); EL 2
            hb;
                      EL 3 hb]):int32) (word 4)) (iowc:int32)) <
             val(word_sub (iwc:int32) (irc:int32)))`] th
        else th) THEN
      SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,s),
                          `word_sub (iwc:int32) (irc:int32)`)) ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
        ALL_TAC]]);;

let S2N_MP_T1_CPFACTS_TAC =
  SUBGOAL_THEN `~(word_add (conn:int64) (word 1712) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_NONNULL_OFF THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(iowc:int32) + val(iwc:int32) <= val(iosz:int32)` ASSUME_TAC
    THENL
   [S2N_MP_ARITH_WITH
      [`val(irc:int32) = 0`;
       `val(iowc:int32) + (val(iwc:int32) - val(irc:int32)) <=
        4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`;
       `4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb] <= 17413`;
       `17413 <= val(iosz:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(idata:int64) + val(iwc:int32) <= 2 EXP 64` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(idata:int64) + val(isize:int32) < 2 EXP 64`;
       `val(iwc:int32) <= val(ihwm:int32)`;
       `val(ihwm:int32) <= val(isize:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iwc:int32) < val(irc:int32) + val(word_sub iwc irc))`
   ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`;
       `val(irc:int32) <= val(iwc:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iosz:int32) < val(iowc:int32) + val(word_sub (iwc:int32)
    irc))`
   ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`;
       `val(iowc:int32) + (val(iwc:int32) - val(irc:int32)) <=
        4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`;
       `4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb] <= 17413`;
       `17413 <= val(iosz:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(~(word_sub (iwc:int32) (irc:int32) = word 0) /\ (idata:int64)
    = word 0)`
   ASSUME_TAC THENL
   [STRIP_TAC THEN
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
    SUBGOAL_THEN `val(iwc:int32) = 0 /\ val(irc:int32) = 0` MP_TAC THENL
     [S2N_MP_ARITH_WITH
        [`val(isize:int32) = 0`; `val(ihwm:int32) <= val(isize:int32)`;
         `val(iwc:int32) <= val(ihwm:int32)`;
         `val(irc:int32) <= val(iwc:int32)`];
      ALL_TAC] THEN
    REWRITE_TAC[VAL_EQ_0] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_neg(concl th) && is_eq(dest_neg(concl th)) &&
         (try lhand(dest_neg(concl th)) = `word_sub (iwc:int32) (irc:int32)`
          with Failure _ -> false)
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL];
    ALL_TAC];;

(* the split on whether `in` has bytes left: with no byte the frame of the  *)
(* callee is the small one (condition len = 0 or data NULL), with some, the  *)
(* data of `in` is not NULL                                                  *)

let S2N_MP_T1_SPLIT_TAC =
  ASM_CASES_TAC `word_sub (iwc:int32) (irc:int32) = word 0` THENL
   [ALL_TAC;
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
      SUBGOAL_THEN `val(iwc:int32) = 0 /\ val(irc:int32) = 0` MP_TAC THENL
       [S2N_MP_ARITH_WITH
          [`val(isize:int32) = 0`; `val(ihwm:int32) <= val(isize:int32)`;
           `val(iwc:int32) <= val(ihwm:int32)`;
           `val(irc:int32) <= val(iwc:int32)`];
        ALL_TAC] THEN
      REWRITE_TAC[VAL_EQ_0] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if is_neg(concl th) && is_eq(dest_neg(concl th)) &&
           (try lhand(dest_neg(concl th)) = `word_sub (iwc:int32) (irc:int32)`
            with Failure _ -> false)
        then MP_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[WORD_SUB_REFL];
      ALL_TAC]];;

(* T1a (nothing left in `in`, the message is not complete): the PC of the    *)
(* test of the completeness of the message: hb is incomplete *)

let S2N_MP_T1A_PC_TAC =
  SUBGOAL_THEN `val(word 4:int32) = 4` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (iowc:int32) (word 4)) = val iowc - 4` ASSUME_TAC
    THENL
   [MP_TAC(SPECL [`iowc:int32`; `word 4:int32`] S2N_MP_VAL_SUB32) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word 4:int32) = 4` then REWRITE_TAC[th] else NO_TAC)
        THEN
    ANTS_TAC THENL
     [S2N_MP_ARITH_WITH [`3 < val(iowc:int32)`]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_sub (iowc:int32) (word 4) =
                  word(tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]))`
   ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word(tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3
        hb]):int32) =
                     tls_num [EL 1 hb; EL 2 hb; EL 3 hb]` then
        REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word_sub (iowc:int32) (word 4)) = val iowc - 4`
      then REWRITE_TAC[th] else NO_TAC) THEN
    S2N_MP_ARITH_WITH
      [`val(iowc:int32) < 4 + tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`;
       `3 < val(iowc:int32)`];
    ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];;

(* the call of s2n_stuffer_reread on handshake.io: the stuffer is not NULL *)

let S2N_MP_RR_RW = S2N_MP_SIM_RW
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_MP_EXEC,
   S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_MP_RR k =
  S2N_MP_RR_RW
    [`word_add (conn:int64) (word 1872)`; `pc:num`; `read X30 s`; `read SP s`;
     `(imp:string->int64) "__tls_get_addr"`; `tlsb:int64`; `ea:int64`;
     `el:num`; `ev:num`]
    [`~(word_add (conn:int64) (word 1872) = word 0)`] k;;

(* the call of s2n_record_wipe: the facts about the fields of header_in,     *)
(* the buffers and the flags are those at the call; the stuffers that are    *)
(* not NULL *)

let S2N_MP_RW_RW = S2N_MP_SIM_RW
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_MP_EXEC,
   S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_MP_RW_ARGS =
    [`conn:int64`; `hdata:int64`; `hhwm:int32`; `hfl:byte`; `idata:int64`;
     `ihwm:int32`; `ifl:byte`; `brc:int32`; `bwc:int32`; `bfl:byte`;
     `pc:num`; `read X30 s`; `read SP s`;
     `(imp:string->int64) "__tls_get_addr"`; `(imp:string->int64) "memset"`;
     `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_MP_RW_FACTS_TAC =
  SUBGOAL_THEN `~(hdata:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `(hdata:int64) = word_add (conn:int64) (word 1624)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_MP_NONNULL_OFF THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(~(hhwm:int32 = word 0) /\ (hdata:int64) = word 0)` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `~(hdata:int64 = word 0)` then MP_TAC th else NO_TAC) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `(idata:int64) = word 0 ==> (ihwm:int32) = word 0` ASSUME_TAC
    THENL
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
    REWRITE_TAC[GSYM VAL_EQ_0] THEN
    S2N_MP_ARITH_WITH [`val(isize:int32) = 0`;
                       `val(ihwm:int32) <= val(isize:int32)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(~(ihwm:int32 = word 0) /\ (idata:int64) = word 0)` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `(idata:int64) = word 0 ==> (ihwm:int32) = word 0`
      then MP_TAC th else NO_TAC) THEN
    CONV_TAC TAUT;
    ALL_TAC];;

let S2N_MP_RW k =
  S2N_MP_RW_RW S2N_MP_RW_ARGS
    [`~(conn:int64 = word 0)`;
     `~(~(hhwm:int32 = word 0) /\ (hdata:int64) = word 0)`;
     `~(~(ihwm:int32 = word 0) /\ (idata:int64) = word 0)`] k;;

let S2N_MP_SUBS_T1A =
  S2N_MP_SUBS_CPA @
  [layout "s2n_stuffer_reread", S2N_MP_RR;
   layout "s2n_record_wipe", S2N_MP_RW];;

let S2N_MP_T1_TO_COPY =
  S2N_MP_HB_LEN_TAC THEN S2N_MP_HDR4_TAC THEN S2N_MP_APART_TAC THEN
  S2N_MP_PH_PRE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_PH_OK) [] THEN
  S2N_MP_ROOM_HB_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_HI_CONST 65536] THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_PH_OK) [layout "s2n_stuffer_copy"]
    THEN
  S2N_MP_T1_NUM_TAC THEN S2N_MP_T1_INC_TAC THEN S2N_MP_T1_CASE_TAC THEN
  S2N_MP_T1_CPFACTS_TAC THEN S2N_MP_T1_SPLIT_TAC;;

(* T1a: the copy of nothing, then the test of the completeness (hb is        *)
(* incomplete), reread, record_wipe; the end of the function: the return     *)

let S2N_MP_T1A_TAC =
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPA) [] THEN
  S2N_MP_T1A_PC_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A) [layout "s2n_record_wipe"] THEN
  S2N_MP_RW_FACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A) [];;

(* T1b: the copy of d (not empty) made hio hold wc' = iowc + avail bytes:
   the *)
(* test of the completeness: wc' - rc' = n where rc' = 4: the case split *)

let s2n_mp_complete_eq =
  `word_sub (word_add (iowc:int32) (word_sub (iwc:int32) (irc:int32))) (word 4)
    =
   word(tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb])`;;

let S2N_MP_T1B_SPLIT_TAC =
  ASM_CASES_TAC s2n_mp_complete_eq THENL
   [S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]];;

(* the tail of the paths that leave hb ++ d incomplete: reread, record_wipe  *)

let S2N_MP_INC_TAIL_TAC =
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A) [layout "s2n_record_wipe"] THEN
  S2N_MP_RW_FACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A) [];;

(* the hello request (message type 0): s2n_client_hello_request_validate on  *)
(* a server: the error BAD_MESSAGE, the result -1 *)

let S2N_MP_HR_RW = S2N_MP_SIM_RW
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_MP_EXEC,
   S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_MP_HR k =
  S2N_MP_HR_RW
    [`read X0 s`; `word 0:int32`; `ht32:int32`;
     `read (memory :> bytes8 (word_add (conn:int64) (word 163))) s`;
     `pc:num`; `read X30 s`; `read SP s`;
     `(imp:string->int64) "__tls_get_addr"`; `tlsb:int64`; `ea:int64`;
     `el:num`; `ev:num`]
    [`~(conn:int64 = word 0)`; `~(word 0:int32 = word 1)`] k;;

let S2N_MP_SUBS_HR = S2N_MP_SUBS @ [layout "s2n_client_hello_request_validate",
  S2N_MP_HR];;

let S2N_MP_HR_TAC =
  SUBGOAL_THEN `~(word 0:int32 = word 1)` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_HR) [];;

(* ------------------------------------------------------------------------- *)
(* The frame of a path with the stack frames of callees: the leaves of the *)
(* accumulated frame at addresses such as word_sub (word_sub sp (word 96)) *)
(* (word 32) are put in the form that ALLOC_CONTAINED_TAC accepts for the *)
(* window of the statement, word_sub (word_add sp (word j)) (word SK), with *)
(* SK = sk + 130720. *)
(* ------------------------------------------------------------------------- *)

let rec s2n_mp_sp_offset sp a =
  if a = sp then Some 0 else
  match a with
    Comb(Comb(Const("word_sub",_),x),Comb(Const("word",_),k))
      when is_numeral k ->
        (match s2n_mp_sp_offset sp x with
           Some p -> Some(p + dest_small_numeral k) | None -> None)
  | Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),k))
      when is_numeral k ->
        (match s2n_mp_sp_offset sp x with
           Some p -> Some(p - dest_small_numeral k) | None -> None)
  | _ -> None;;

let S2N_MP_STACK_CANON_TAC =
  W(fun (asl,w) ->
    let sp = `stackpointer:int64` in
    let wk = ref None in
    (try ignore(find_term (fun t ->
       (match t with
          Comb(Comb(Const("word_sub",_),Var("stackpointer",_)),
               Comb(Const("word",_),k)) when not(is_numeral k) ->
            wk := Some k
        | _ -> ()); false) w)
     with Failure _ -> ());
    let kk = match !wk with Some k -> k | None -> failwith "no window" in
    let skv,_ = dest_binary "+" kk in
    let plus = `(+):num->num->num` in
    let tr = snd(find (fun (_,th) ->
      maychange_term (concl th) &&
      (match concl th with
         Comb(Comb(_,Var("s0",_)),Var(_,_)) -> true | _ -> false)) asl) in
    let addrs = ref [] in
    let is_leaf_addr t =
      (match t with
         Comb(Comb(Const(":>",_),Const("memory",_)),d) ->
           (match d with
              Comb(Const("bytes",_),Comb(Comb(Const(",",_),a),_)) ->
                addrs := a :: !addrs
            | Comb(Const(f,_),a)
                when String.length f > 5 && String.sub f 0 5 = "bytes" ->
                addrs := a :: !addrs
            | _ -> ())
       | _ -> ());
      false in
    (try ignore(find_term is_leaf_addr (concl tr)) with Failure _ -> ());
    let eqs = mapfilter (fun a ->
      match s2n_mp_sp_offset sp a with
        Some p when p > 0 && p <= 130720 && not(a = sp) ->
          let j = mk_comb(`word:num->int64`,
                          mk_binop plus skv (mk_small_numeral(130720 - p))) in
          let canon = list_mk_icomb "word_sub"
            [list_mk_icomb "word_add" [sp; j]; mk_comb(`word:num->int64`,kk)]
              in
          prove(mk_eq(a,canon),
                REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE)
      | _ -> fail()) (setify !addrs) in
    Printf.printf "canon: %d addresses, %d equations\n%!" (length (setify
      !addrs)) (length eqs);
    RULE_ASSUM_TAC(fun th ->
      if th == tr then PURE_REWRITE_RULE eqs th else th));;

(* the other leaves of the frame (the fields of the connection, the bytes    *)
(* of the blobs that a callee writes) are in the regions of the allocator:   *)
(* the facts EX (contained leaf) regions, from those of the blocks           *)

let S2N_MP_LEAVES_EX_TAC =
  W(fun (asl,w) ->
    let tr = snd(find (fun (_,th) ->
      maychange_term (concl th) &&
      (match concl th with
         Comb(Comb(_,Var("s0",_)),Var(_,_)) -> true | _ -> false)) asl) in
    let leaves = ref [] in
    let sizes = ["bytes8",1; "bytes16",2; "bytes32",4; "bytes64",8] in
    let collect t =
      (match t with
         Comb(Comb(Const(":>",_),Const("memory",_)),d) ->
           (match d with
              Comb(Const("bytes",_),r) -> leaves := r :: !leaves
            | Comb(Const(f,_),a) when can (assoc f) sizes ->
                leaves := mk_pair(a,mk_small_numeral(assoc f sizes)) :: !leaves
            | _ -> ())
       | _ -> ());
      false in
    (try ignore(find_term collect (concl tr)) with Failure _ -> ());
    let exs = filter (fun th ->
      match concl th with
        Comb(Comb(Const("EX",_),Comb(Const("contained",_),_)),Var("regions",_))
          -> true
      | _ -> false) (map snd asl) in
    let facts = mapfilter (fun leaf ->
      tryfind (fun ex ->
        let blk = rand(rand(rator(concl ex))) in
        let cont = `contained:int64#num->int64#num->bool` in
        let ct = TAC_PROOF((asl,mk_comb(mk_comb(cont,leaf),blk)),
                           ALLOC_CONTAINED_TAC) in
        MATCH_MP S2N_HSL_EX_CONTAINED_SUB (CONJ ex ct)) exs) (setify !leaves)
          in
    MAP_EVERY ASSUME_TAC facts);;

let S2N_MP_FINAL2_TAC =
  S2N_MP_STACK_CANON_TAC THEN S2N_MP_LEAVES_EX_TAC THEN
  S2N_MP_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The numbers of a complete message and the content of handshake.io after   *)
(* the copy of the bytes d behind the incomplete message hb.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_VAL_ADD32 = prove
 (`!a b:int32. val a + val b < 2 EXP 32 ==> val(word_add a b) = val a + val b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_MP_VAL_WORD4 = prove
 (`val(word 4:int32) = 4`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_MP_COMPLETE_NUM = prove
 (`!(iowc:int32) (av:int32) (n:num).
     word_sub (word_add iowc av) (word 4) = word n /\
     n < 2 EXP 24 /\ 4 <= val iowc /\ val iowc + val av < 2 EXP 32
     ==> val iowc + val av = 4 + n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`iowc:int32`; `av:int32`] S2N_MP_VAL_ADD32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`word_add (iowc:int32) av`; `word 4:int32`] S2N_MP_VAL_SUB32)
    THEN
  REWRITE_TAC[S2N_MP_VAL_WORD4] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPEC `n:num` S2N_MP_VAL_WORD32) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int32->num` o check (fun th ->
    try lhand(concl th) = `word_sub (word_add iowc av) (word 4:int32)` with
      Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_MP_HIO_CONTENT = prove
 (`!(iodata:int64) (iowc:int32) (hb:byte list) (d:byte list) (s:armstate)
    (xd:num).
     read (memory :> bytelist(word_add iodata (word 0),val iowc - 0)) s = hb /\
     xd = num_of_bytelist d /\
     read (memory :> bytes(word_add iodata (word(val iowc)),LENGTH d)) s = xd
     ==> read (memory :> bytelist(iodata,LENGTH(APPEND hb d))) s = APPEND hb
       d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytelist(iodata:int64,val(iowc:int32)))
    (s:armstate) = (hb:byte list)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
       is_eq(concl th) && rand(concl th) = `hb:byte list`)) THEN
    REWRITE_TAC[WORD_ADD_0; SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) = val(iowc:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytelist(word_add (iodata:int64)
    (word(val(iowc:int32))),
                                          LENGTH(d:byte list))) (s:armstate) =
                                            d`
    ASSUME_TAC THENL
   [REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(INST [`iodata:int64`,`pc:int64`; `hb:byte list`,`l1:byte list`;
               `d:byte list`,`l2:byte list`;
               `read memory (s:armstate)`,`s:int64->byte`]
           (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;
