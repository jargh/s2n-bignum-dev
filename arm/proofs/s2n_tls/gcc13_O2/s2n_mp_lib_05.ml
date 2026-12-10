(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 5 of 10 of the tactics and the lemmas for the proofs of the paths of *)
(* the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_04.ml";;

(* ------------------------------------------------------------------------- *)
(* The call of a handler: the preparation of the state at its entry and the  *)
(* call with the frame of the function carried across it.                    *)
(* ------------------------------------------------------------------------- *)

(* nonoverlapping x y, from the assumptions in either orientation and either *)
(* form (the regions are those of the environment, or the same with the      *)
(* values of the addresses)                                                  *)

let S2N_MP_NONOV_TAC =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_MODULO_SYM] THEN FIRST_ASSUM ACCEPT_TAC];;

(* the callbacks' region at the state sc: a ghost iov for its bytes, with
   the *)
(* ties of the decoders of the entry (K at s0), from the frame fact between *)
(* s0 and sc for the list hr_w of regions (a fact of the assumptions) *)

let S2N_MP_IOV_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let s0 = `s0:armstate` in
    let fr_hr,_,_ = s2n_mp_frames s2n_mp_hr_w in
    let frame = s2n_mp_asm asl (mk_comb(mk_comb(fr_hr,s0),sc)) in
    let facts = s2n_mp_mid_facts asl in
    let kc = CONJUNCTS (REWRITE_RULE[s2n_mp_K] (el 4 facts)) in
    let inp0 = el 0 kc and out0 = el 1 kc in
    let allno = TAC_PROOF((asl,`ALL (nonoverlapping (io:int64,iol:num))
                       [word_sub stackpointer (word (sk + 130720)),sk + 130720;
                        tlsb:int64,36; conn:int64,4280;
                        iodata:int64,val(iosz:int32)]`),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      S2N_MP_NONOV_TAC) in
    let pres = MP (ISPECL [s2n_mp_hr_w; `io:int64`; `iol:num`; s0; sc]
                          S2N_MP_FRAME_BYTES) (CONJ allno frame) in
    let rd = rand(concl pres) in   (* read (memory :> bytes(io,iol)) s0 *)
    let rdc = lhand(concl pres) in (* read (memory :> bytes(io,iol)) sc *)
    ignore rd;
    let inp1 = REWRITE_RULE[GSYM pres] inp0
    and out1 = REWRITE_RULE[GSYM pres] out0 in
    let tm = mk_exists(`iov:num`,
      mk_conj(mk_eq(rdc,`iov:num`),
        mk_conj(subst [`iov:num`,rdc] (concl inp1),
                subst [`iov:num`,rdc] (concl out1)))) in
    SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL
     [EXISTS_TAC rdc THEN
      REPEAT CONJ_TAC THENL
       [REFL_TAC; ACCEPT_TAC inp1; ACCEPT_TAC out1];
      ALL_TAC]);;

(* remove the frame fact between s0 and the current state for the list w *)

let S2N_MP_DROP_FRAME_TAC w =
  W(fun (asl,g) ->
    let sc = s2n_mp_cur_s g in
    let fr1,_,_ = s2n_mp_frames w in
    let tm = mk_comb(mk_comb(fr1,`s0:armstate`),sc) in
    FIRST_X_ASSUM(fun th -> if concl th = tm then ALL_TAC else NO_TAC));;

(* the preparation of the call of a handler after the copies of the message  *)
(* into handshake.io (the path T1b): the room of the copy, the frame of the *)
(* path canonical, the heap kept, the ties of the callbacks' region, the *)
(* facts of s2n_mp_call and the invariant at the call (S2N_MP_PEND) *)

let S2N_MP_HPREP_TAC =
  SUBGOAL_THEN `val (iowc:int32) + (val (iwc:int32) - 0) <= val (iosz:int32)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `~(val (iosz:int32) < val (iowc:int32) +
                   val (word_sub (iwc:int32) (irc:int32)))` THEN
    UNDISCH_TAC `val (word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`
      THEN
    UNDISCH_TAC `val (irc:int32) = 0` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_MP_STACK_CANON_TAC THEN S2N_MP_LEAVES_EX_TAC THEN
  S2N_MP_FRAME_MID_TAC s2n_mp_hr_w THEN
  W(fun (asl,g) ->
    let sc = s2n_mp_cur_s g in
    SUBGOAL_THEN (mk_comb(mk_comb(`heap_repr:H->armstate->bool`,`h:H`),sc))
      ASSUME_TAC THENL [S2N_MP_HEAP_KEEP_TAC; ALL_TAC]) THEN
  S2N_MP_IOV_TAC THEN
  S2N_MP_DROP_FRAME_TAC s2n_mp_hr_w THEN
  S2N_MP_FRAME_MID_TAC s2n_mp_wcall_w THEN
  S2N_MP_CALL_FACTS_TAC THEN S2N_MP_PEND_TAC THEN S2N_MP_HIO_F1_TAC THEN
  S2N_MP_DROP_FRAME_TAC s2n_mp_wcall_w;;

(* the facts of the frame of the function carried across the call: for the *)
(* memory facts read (memory :> bytesN a) sv = v with a in the 96 bytes
   below *)
(* the stack pointer, from the frame of the call (cth) between sv and sv' *)

let s2n_mp_slot_j a =
  let b = `word_sub stackpointer (word 96):int64` in
  if a = b then Some 0 else
  match a with
    Comb(Comb(Const("word_add",_),b'),Comb(Const("word",_),j))
      when b' = b && is_numeral j -> Some(dest_small_numeral j)
  | _ -> None;;

let s2n_mp_width_of d =
  match d with
    Comb(Const("bytes8",_),_) -> Some(1,S2N_HSL_READ_BYTES8)
  | Comb(Const("bytes32",_),_) -> Some(4,S2N_HSL_READ_BYTES32)
  | Comb(Const("bytes64",_),_) -> Some(8,S2N_HSL_READ_BYTES64)
  | _ -> None;;

let s2n_mp_carry asl sv sv' cth th =
  match concl th with
    Comb(Comb(Const("=",_),
           (Comb(Comb(Const("read",_),
                  Comb(Comb(Const(":>",_),Const("memory",_)),d)),t) as rd)),v)
      when t = sv ->
        let a = rand d in
        (match s2n_mp_slot_j a, s2n_mp_width_of d with
           Some j,Some(k,conv) when j + k <= 96 ->
             let win' = `(word_sub (word_sub stackpointer (word 96))
                            (word (sk + 130624)),sk + 130624):int64#num` in
             let h3 = TAC_PROOF((asl,
               `ALL (nonoverlapping (word_sub stackpointer (word (sk +
                 130720)),
                                     sk + 130720))
                    (APPEND [tlsb:int64,36; ka:int64,kl:num; eloc:int64,4]
                            (regions:(int64#num)list))`),
               REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN
               FIRST [FIRST_ASSUM ACCEPT_TAC;
                      ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
                      FIRST_ASSUM ACCEPT_TAC]) in
             let h1 = s2n_mp_asm asl `sk + 130720 <= val (stackpointer:int64)`
               in
             let h2 = EQT_ELIM(NUM_REDUCE_CONV
               (mk_binop `(<=):num->num->bool`
                 (mk_binop `(+):num->num->num` (mk_small_numeral j)
                           (mk_small_numeral k)) `96`)) in
             let inst = SPECL [`stackpointer:int64`; `sk:num`;
                               mk_small_numeral j; mk_small_numeral k;
                               `tlsb:int64`; `ka:int64`; `kl:num`;
                               `eloc:int64`; `regions:(int64#num)list`]
                              S2N_MP_FRAME_APART in
             let apart = MP inst (CONJ h1 (CONJ h2 h3)) in
             let apart' = REWRITE_RULE[WORD_ADD_0] apart in
             let kinst = SPECL [win'; `tlsb:int64`; `ka:int64`; `kl:num`;
                                `eloc:int64`; `regions:(int64#num)list`;
                                a; mk_small_numeral k; sv; sv']
                               S2N_MP_CALLEE_KEEP in
             let kinst' =
               REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] kinst in
             let keep = MP kinst' (CONJ apart' cth) in
             let c1 = ISPECL [a;sv'] conv and c0 = ISPECL [a;sv] conv in
             let keep' =
               TRANS c1 (TRANS (AP_TERM (rator(rhs(concl c1))) keep) (SYM c0))
                 in
             REWRITE_RULE[GSYM keep'] th
         | _ -> failwith "s2n_mp_carry")
  | _ -> failwith "s2n_mp_carry";;


(* S2N_MP_CALL_HEAP of part26 with the rewriting restricted to the facts *)
(* about the state of the call, and the facts of the frame of the function *)
(* carried across the call *)

let S2N_MP_KEEPV_FACTS_TAC sv sv' =
  W(fun (asl,w) ->
    let keq = s2n_mp_asm asl
      (mk_eq(vsubst [sv',`s:armstate`] `s2n_hsl_keepv conn s`,
             vsubst [sv,`s:armstate`] `s2n_hsl_keepv conn s`)) in
    let at s p = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = p && vfree_in s (concl th)) asl) in
    let iosend = at sv "s2n_srv_io_sending"
    and inrec = at sv "s2n_drv_in_rec"
    and bufin = at sv "s2n_drv_buf_in" in
    let sendin = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sv' (concl th))
      asl) in
    let split = CONJUNCTS(REWRITE_RULE[S2N_HSL_INV_SPLIT] sendin) in
    let stuf = CONJUNCTS(S2N_MP_ADDR_RULE
      (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF] (el 2 split))) in
    let rcle = el 0 stuf in
    let m = rand(rator(concl iosend)) in
    ignore m;
    let conn = `conn:int64` in
    let th1 = MP (ISPECL [conn; rand(rator(concl iosend)); sv; sv']
                    S2N_HSL_KEEPV_IO_SENDING)
                 (end_itlist CONJ [keq; iosend; rcle]) in
    let th2 = MP (ISPECL [conn; `tls_g_ri g`; sv; sv'] S2N_HSL_KEEPV_IN_REC)
                 (CONJ keq inrec) in
    let th3 = MP (ISPECL [conn; sv; sv'] S2N_HSL_KEEPV_BUF_IN)
                 (CONJ keq bufin) in
    MAP_EVERY ASSUME_TAC [th1; th2; th3]);;

let S2N_MP_PRECALL_CLEAN_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let has s p =
      let n = String.length p in
      let rec h i = i + n <= String.length s && (String.sub s i n = p || h
        (i+1)) in
      h 0 in
    let keep th =
      match concl th with
        Comb(Comb(Const("=",_),
               Comb(Comb(Const("read",_),
                    Comb(Comb(Const(":>",_),Const("memory",_)),d)),t)),_)
          when t = sc ->
            let s = string_of_term d in
            has s "stackpointer" || has s "(ea,el)" || has s "(io,iol)" ||
            has s "1047856" || has s "1047848" || has s "1048016" ||
            has s "1046224" || has s "1147304" ||
            s = "bytes64 (word_add conn (word 1872))" ||
            s = "bytes32 (word_add conn (word 1900))"
      | _ -> true in
    MAP_EVERY (fun (_,th) ->
      if keep th then ALL_TAC
      else FIRST_X_ASSUM(fun t -> if concl t = concl th then ALL_TAC
                                  else NO_TAC)) asl);;

(* the leaf at a failure of a callee that the statement lists as a site of *)
(* s2n_drv_ufail: sv is the state (after the call, with the frame rebased),  *)
(* off the offset of the site in the function: the state is at the site, the *)
(* result of the callee has bit 31 set (X0 = word 4294967295), and the *)
(* callbacks' region has the ghost bytes iov *)

let S2N_MP_CALL_HEAP2 execth ens k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int k,`:armstate`) in
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  W(fun (asl,w) ->
    let rws = filter (fun th -> vfree_in sv (concl th) &&
                                not(maychange_term(concl th)))
                     (map snd asl) in
    MP_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]
            (REWRITE_RULE(rws @
               [C_ARGUMENTS; C_RETURN; SOME_FLAGS; FST; SND;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                MODIFIABLE_UPPER_SIMD_REGS; fst execth]) ens)) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC rws THEN
      FAIL_TAC "S2N_MP_CALL_HEAP2: could not prove the precondition";
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    W(fun (asl,_) ->
      let cth = snd(find (fun (_,th) -> is_frame_between sv sv' th) asl) in
      MAP_EVERY ASSUME_TAC
        (mapfilter (s2n_mp_carry asl sv sv' cth) (map snd asl))) THEN
    TRY(S2N_MP_KEEPV_FACTS_TAC sv sv') THEN
    TRY(S2N_MP_HIOPTR_FACTS_TAC sv sv') THEN
    RULE_ASSUM_TAC(fun th ->
      if is_frame_between sv sv' th then PURE_REWRITE_RULE[s2n_mp_window_eq] th
      else th) THEN
    S2N_MP_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th)))));;

let S2N_MP_HCALL_RUN2 i k =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let mtv = if i = 0 then `word 1:byte` else `word 20:byte` in
    let ens,ft,pend_in = s2n_mp_hcall_ens i asl sc in
    let hdth = s2n_mp_asm asl (mk_eq(mtv,s2n_mp_hd_hh ())) in
    FIRST_X_ASSUM(fun th -> if concl th = concl hdth
                            then ASSUME_TAC (SYM hdth) else NO_TAC) THEN
    S2N_MP_HIO_F2_TAC sc THEN
    MAP_EVERY ASSUME_TAC [ft; pend_in] THEN
    S2N_MP_PRECALL_CLEAN_TAC THEN
    S2N_MP_CALL_HEAP2 S2N_MP_EXEC ens k);;

(* before a call whose frame contains the regions of the allocator: the      *)
(* memory facts about the state of the call that the code after it does not  *)
(* need are dropped (the fields and the bytes of the connection and of the   *)
(* blobs are in the regions, so the call would drop them: carrying them is   *)
(* the slow part of the call). Kept: the facts about the stack frame, the *)
(* slots of the GOT and the flag of the stack traces, the callbacks' region *)
(* and the region of AWS-LC (ea,el).                                         *)

let S2N_MP_UFAIL_LEAF sv off =
  S2N_MP_FINAL_HEAP_TAC sv THEN
  DISJ2_TAC THEN DISJ2_TAC THEN REWRITE_TAC[s2n_drv_ufail] THEN
  CONJ_TAC THENL
   [EXISTS_TAC (parse_term (Printf.sprintf "s2n_handshake_message_process + %d"
     off)) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_drv_ufail_sites; MEM];
      W(fun (asl,w) ->
        let pcf = snd(find (fun (_,th) -> concl th =
          mk_eq(mk_comb(`read PC:armstate->int64`,sv),
                mk_comb(`word:num->int64`,
                  mk_binop `(+):num->num->num` `pc:num`
                    (mk_small_numeral(429744 + off))))) asl) in
        REWRITE_TAC[pcf] THEN CONV_TAC NUM_REDUCE_CONV)];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = mk_eq(mk_comb(`read
     X0:armstate->int64`,sv),
                                               `word 4294967295:int64`)
                          then REWRITE_TAC[th; S2N_MP_BIT31] else NO_TAC);
    ALL_TAC] THEN
  EXISTS_TAC `g:tls_ghost` THEN
  CONJ_TAC THENL [S2N_MP_FAILED_STEP_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

(* after a handler that succeeded: from the equality of the values that it   *)
(* keeps (the post of the contract) the facts about handshake.io, `in` and   *)
(* buffer_in at the state before the call hold at the state after it. They *)
(* are stated for the state after, so that the removal of the facts about
   the *)
(* state before does not lose them. *)

(* the canonical stack addresses of the accumulated frame from the state
   base *)

let S2N_MP_STACK_CANON_FROM base =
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
    let trs = map snd (filter (fun (_,th) ->
      maychange_term (concl th) &&
      (match concl th with
         Comb(Comb(_,Var(b,_)),Var(_,_)) when b = base -> true | _ -> false))
           asl) in
    if trs = [] then failwith "S2N_MP_STACK_CANON_FROM: no frame" else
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
    List.iter (fun tr ->
      try ignore(find_term is_leaf_addr (concl tr)) with Failure _ -> ()) trs;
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

    RULE_ASSUM_TAC(fun th ->
      if exists (fun t -> t == th) trs then PURE_REWRITE_RULE eqs th else
        th));;


(* the regions written between the return of the handler and a later state:  *)
(* the stack window and the TLS block *)

let s2n_mp_wst =
 `[word_sub stackpointer (word (sk + 130720)),sk + 130720; tlsb:int64,36]`;;

(* the facts at a state after the return of a handler and some calls that    *)
(* write only the stack (the frame has been rebased on the state after the *)
(* handler, base): the heap (h' of the handler), the invariant of the call *)
(* (S2N_MP_SENDBLIND) and the bytes of the stuffers (by the frame) *)

let S2N_MP_POSTFR_REST base =
  W(fun (asl,g) ->
    let sc = s2n_mp_cur_s g in
    let sb = mk_var(base,`:armstate`) in
    let sendin = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sb (concl th))
      asl) in
    let args = snd(strip_comb(concl sendin)) in
    let h' = el 25 args and g'' = el 26 args in
    let fr1,_,_ = s2n_mp_frames s2n_mp_wst in
    let frame = s2n_mp_asm asl (mk_comb(mk_comb(fr1,sb),sc)) in
    let hr = s2n_mp_asm asl
      (mk_comb(mk_comb(`heap_repr:H->armstate->bool`,h'),sb)) in
    let envth = s2n_mp_asm asl s2n_mp_env_atom_tm in
    let blind = REWRITE_RULE[s2n_hsl_blind]
      (MP (INST [h',`h:H`; g'',`g:tls_ghost`; sb,`s:armstate`;
                 s2n_mp_prims,`P:tls_prims`; `130720`,`w:num`]
                (SPEC_ALL S2N_MP_SENDBLIND))
          (CONJ envth (CONJ hr sendin))) in
    let agree = GEN `a:int64` (DISCH
      `ALL (nonoverlapping (a:int64,1)) [word_sub stackpointer (word (sk +
        130720)),sk + 130720; tlsb:int64,36]`
      (MP (ISPECL [s2n_mp_wst; `a:int64`; sb; sc]
             (CONJUNCT2(CONJUNCT2 S2N_MP_FRAME_KEEP)))
          (CONJ (ASSUME `ALL (nonoverlapping (a:int64,1)) [word_sub
            stackpointer (word (sk + 130720)),sk + 130720; tlsb:int64,36]`)
            frame))) in
    let sendin' = BETA_RULE(MP (SPEC sc blind) agree) in
    SUBGOAL_THEN (mk_comb(mk_comb(`heap_repr:H->armstate->bool`,h'),sc))
      ASSUME_TAC THENL [S2N_MP_HEAP_KEEP_TAC; ALL_TAC] THEN
    ASSUME_TAC sendin');;

let S2N_MP_POSTFR_TAC base =
  S2N_MP_STACK_CANON_FROM base THEN
  S2N_MP_FRAME_MID_TAC s2n_mp_wst THEN
  S2N_MP_POSTFR_REST base;;

(* the facts of the event checkpoint at the current state sc: the            *)
(* configuration pointer and its callback (NULL) from the invariant of the *)
(* call, the subscriber, the contract of the clock *)

let S2N_MP_CK_FACTS_TAC =
  W(fun (asl,g) ->
    let sc = s2n_mp_cur_s g in
    let sendin = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sc (concl th))
      asl) in
    let split = CONJUNCTS(REWRITE_RULE[S2N_HSL_INV_SPLIT] sendin) in
    let rest = REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in] (el 1 split) in
    let cfgok = find (fun th -> s2n_mp_hd (concl th) = "s2n_cfg_ok")
                     (CONJUNCTS rest) in
    let rdcfg = vsubst [sc,`s:armstate`]
      `read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
        s` in
    let libc = find (fun th -> s2n_mp_hd (concl th) = "s2n_lib_libc")
      (CONJUNCTS(REWRITE_RULE[s2n_lib_prims]
        (s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_lib_prims")))) in
    let clock_name = "s2n_default_monotonic_clock_" ^
                     "clock_gettime_contract" in
    let clock = find (fun th -> s2n_mp_hd (concl th) = clock_name)
      (CONJUNCTS(REWRITE_RULE[s2n_lib_libc] libc)) in
    ASSUME_TAC clock THEN
    SUBGOAL_THEN (mk_exists(`cfgp:int64`,mk_eq(rdcfg,`cfgp:int64`)))
      STRIP_ASSUME_TAC THENL [EXISTS_TAC rdcfg THEN REFL_TAC; ALL_TAC] THEN
    W(fun (asl',_) ->
      let cfgdef = snd(find (fun (_,th) -> concl th =
        mk_eq(rdcfg,`cfgp:int64`)) asl') in
      let unf = REWRITE_RULE[cfgdef]
        (REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF] cfgok) in
      let cb = find (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),Const("memory",_)),
              Comb(Const("bytes64",_),
                Comb(Comb(Const("word_add",_),Var("cfgp",_)),
                     Comb(Const("word",_),k))))),_)),_) ->
            k = mk_small_numeral(layout "s2n_config__on_timing_checkpoint_cb")
        | _ -> false) (CONJUNCTS unf) in
      let rdsub = vsubst [sc,`s:armstate`]
        `read (memory :> bytes64 (word_add cfgp (word s2n_config__subscriber)))
          s` in
      ASSUME_TAC cb THEN
      SUBGOAL_THEN (mk_exists(`subv:int64`,mk_eq(rdsub,`subv:int64`)))
        STRIP_ASSUME_TAC THENL [EXISTS_TAC rdsub THEN REFL_TAC; ALL_TAC]));;

(* the block of the configuration is apart from the window of the function   *)
(* and from errno (the invariant says it is a block of the allocator)        *)

let S2N_MP_CK_CFG_TAC =
  W(fun (asl,g) ->
    let sc = s2n_mp_cur_s g in
    let sendin = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sc (concl th))
      asl) in
    let rdcfg = vsubst [sc,`s:armstate`]
      `read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
        s` in
    let cfgdef = snd(find (fun (_,th) -> concl th = mk_eq(rdcfg,`cfgp:int64`))
      asl) in
    let unf = CONJUNCTS(REWRITE_RULE[cfgdef]
      (REWRITE_RULE[s2n_srv_inv_send_in; s2n_srv_int_core; s2n_srv_heap;
                    S2N_MP_INT_HEAP_SPLIT; s2n_mp_heap_k; LET_DEF; LET_END_DEF]
        sendin)) in
    let sz = mk_small_numeral(layout "s2n_config_size") in
    let memcfg = find (fun th -> match concl th with
        Comb(Comb(Const("MEM",_),Comb(Comb(Const(",",_),a),n)),_) ->
          a = `cfgp:int64` && n = sz
      | _ -> false) unf in
    let hr = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),hh),s) -> s = sc | _ -> false) asl) in
    let h' = rand(rator(concl hr)) in
    let am = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "allocator_model") in
    let regions,align,hrv,live,alloc,free =
      match snd(strip_comb(concl am)) with
        [a;b;c;d;e;f] -> a,b,c,d,e,f | _ -> failwith "allocator_model" in
    let apart y =
      let ath = s2n_mp_asm asl
        (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                  mk_comb(`nonoverlapping:int64#num->int64#num->bool`,y)),
                 regions)) in
      let th = MP (ISPECL [regions;align;hrv;live;alloc;free;h';sc;
                           `cfgp:int64`; sz; y] S2N_MP_BLK_APART)
                  (CONJ am (CONJ hr (CONJ (DISJ2 `cfgp:int64 = word 0` memcfg)
                    ath))) in
      th in
    MAP_EVERY ASSUME_TAC
      [memcfg;
       apart `word_sub (stackpointer:int64) (word (sk + 130720)),sk + 130720`;
       apart `eloc:int64,4`]);;

(* the call of the event checkpoint with the cases of the name and of the *)
(* configuration pointer decided by assumptions *)

let S2N_MP_CK_ARGS =
 [`conn:int64`; `read X1 s`; `read (W2 :> bottom_16 :> bottom_8) s`;
  `cfgp:int64`; `word 0:int64`; `subv:int64`; `pc:num`; `read X30 s`;
  `read SP s`; `(imp:string->int64) "__tls_get_addr"`; `tlsb:int64`;
  `(imp:string->int64) "clock_gettime"`; `eloc:int64`; `ea:int64`; `el:num`;
  `ev:num`; `eloc:int64`; `4`];;

let S2N_MP_CK_RW = S2N_MP_SIM_RW
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_MP_EXEC,
   S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_MP_CK_CALL k =
  W(fun (asl,w) ->
    let sc = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let has t = exists (fun (_,th) -> concl th = t) asl in
    let name_eq = mk_eq(mk_comb(`read X1:armstate->int64`,sc),`word 0:int64`)
      in
    let name_t = if has name_eq then name_eq else mk_neg name_eq in
    let cfg_eq = `cfgp:int64 = word 0` in
    let cfg_t = if has cfg_eq then cfg_eq else mk_neg cfg_eq in
    S2N_MP_CK_RW S2N_MP_CK_ARGS [`~(conn:int64 = word 0)`; name_t; cfg_t] k);;

let S2N_MP_SUBS_CK =
  S2N_MP_SUBS_POST @ [layout "s2n_event_checkpoint_send", S2N_MP_CK_CALL];;

(* ------------------------------------------------------------------------- *)
(* S2N_MP_OK_HEAD: the head invariant at the exit of a pass that leaves an   *)
(* incomplete message (or nothing) in handshake.io and wipes the record.     *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_OK_WRITTEN =
  [("bytes32",1896);("bytes32",1900);("bytes32",1904);
   ("bytes32",1656);("bytes32",1660);("bytes32",1664);("bytes8",1668);
   ("bytes64",1712);("bytes32",1720);("bytes32",1724);("bytes8",1728);
   ("bytes32",1736);("bytes32",1740);("bytes32",1744);("bytes8",1748);
   ("bytes8",1708);("bytes32",1696);("bytes32",1700)];;

let S2N_MP_OK_KEEP_RW_TAC =
  W(fun (asl,w) ->
    let eqs = s2n_mp_keep_eqs asl `s:armstate` `s':armstate` w
        S2N_MP_OK_WRITTEN in
    REWRITE_TAC eqs);;

let S2N_MP_AFTER_RW_TAC =
  W(fun (asl,w) ->
    let ths = map snd (filter (fun (_,th) ->
       let c = concl th in
       is_eq c &&
       (match s2n_mp_conn_read (lhs c) with
          Some(bw,k,st) -> st = `s':armstate` && mem (bw,k) S2N_MP_OK_WRITTEN
        | _ -> false)) asl) in
    REWRITE_TAC ths);;

let S2N_MP_OK_RW_TAC defs =
  S2N_MP_UNF_TAC defs THEN S2N_MP_OK_KEEP_RW_TAC THEN S2N_MP_AFTER_RW_TAC;;

let S2N_MP_BIT0_AND_FB = prove
 (`!x:byte. bit 0 (word_and x (word 251)) <=> bit 0 x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_MP_BIT1_AND_FB = prove
 (`!x:byte. bit 1 (word_and x (word 251)) <=> bit 1 x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_MP_BIT2_AND_FB = prove
 (`!x:byte. ~bit 2 (word_and x (word 251))`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_MP_INCOMPLETE_LEN = prove
 (`!u:byte list. tls_hs_incomplete u /\
        (4 <= LENGTH u ==> 4 + tls_num [EL 1 u; EL 2 u; EL 3 u] <= 17413)
        ==> LENGTH u <= 17413`,
  GEN_TAC THEN REWRITE_TAC[tls_hs_incomplete] THEN STRIP_TAC THENL
   [ASM_ARITH_TAC;
    ASM_CASES_TAC `4 <= LENGTH (u:byte list)` THENL
     [ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

(* the bytes left in handshake.io are the part of the incomplete view *)
let S2N_MP_HB_OF_MID = prove
 (`!P cfg (g:tls_ghost) (u:byte list) st.
     tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g) (tls_g_ro g)
       (tls_g_R g) (tls_g_rest g) (tls_g_S g) u st F
     ==> tls_g_hb g = u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_g_hb (g:tls_ghost) = tls_hb (tls_g_tr g) (tls_g_ri g)`
    SUBST1_TAC THENL [REWRITE_TAC[tls_g_hb; tls_hb]; ALL_TAC] THEN
  MATCH_MP_TAC TLS_HB_OF_SPLIT THEN ASM_REWRITE_TAC[]);;

let S2N_MP_IO_STATE_NIL = prove
 (`!(conn:int64) (hb:byte list) (s:armstate).
     s2n_srv_io_state conn [] hb s <=> s2n_srv_hs_in conn hb s`,
  REWRITE_TAC[s2n_srv_io_state] THEN MESON_TAC[NOT_CONS_NIL]);;


let S2N_MP_OK_INTRO_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_drv_inv_mid" (concl th) then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[S2N_MP_MID_SPLIT] th))
    else NO_TAC);;

let S2N_MP_OK_APART_TAC =
  S2N_MP_PE_APART_TAC;;

let S2N_MP_OK_AGREE_TAC =
  SUBGOAL_THEN
   `!a:int64. ALL (nonoverlapping (a,1))
        (APPEND (s2n_mp_wbuf conn s)
                [word_sub stackpointer (word(sk + w)),sk + w;
                 tlsb,libs2n_tls_size])
        ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`APPEND (s2n_mp_wbuf conn s)
                      [word_sub stackpointer (word(sk + w)),sk + w;
                       tlsb,libs2n_tls_size]`;
                   `a:int64`; `s:armstate`; `s':armstate`]
            (CONJUNCT2(CONJUNCT2 S2N_MP_FRAME_KEEP))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_MP_OK_KBL_TAC =
  S2N_MP_PE_NOTBIT_TAC THEN S2N_MP_PE_KBL_TAC;;

let S2N_MP_OK_AFTER_TAC =
  FIRST_ASSUM(fun th ->
    if s2n_mp_hd (concl th) = "s2n_mp_after" then
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_mp_after] th))
    else NO_TAC);;

let S2N_MP_OK_BITS_TAC =
  SUBGOAL_THEN `s2n_mp_bits conn s s'` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_mp_bits; S2N_MP_BIT0_AND_FB] THEN S2N_MP_AFTER_RW_TAC THEN
    REWRITE_TAC[S2N_MP_BIT0_AND_FB; BIT_WORD_0] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `~bit 0 (read (memory :> bytes8 (word_add conn (word
        1748))) s)`
      then REWRITE_TAC[th] else NO_TAC);
    ALL_TAC];;

let S2N_MP_OK_KS_TAC =
  S2N_MP_PE_KS_TAC;;

let S2N_MP_OK_LEN_TAC =
  SUBGOAL_THEN `LENGTH (APPEND (hb:byte list) d) <= 17413` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_INCOMPLETE_LEN THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th ->
        if concl th = `s2n_mp_room (hb:byte list) d`
        then ACCEPT_TAC (REWRITE_RULE[s2n_mp_room] th) else NO_TAC)];
    ALL_TAC];;

let S2N_MP_OK_FIT_TAC =
  SUBGOAL_THEN `LENGTH (APPEND (hb:byte list) d) <=
                val(read (memory :> bytes32 (word_add (conn:int64) (word
                  1880))) (s:armstate))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `~(tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 2) \/
        APPEND (hb:byte list) d = []`
      then DISJ_CASES_THEN2
            (fun nf -> ASSUME_TAC nf THEN S2N_MP_PE_HIOSIZE_TAC THEN
                       S2N_MP_ARITH_WITH
                         [`17413 <= val(read (memory :> bytes32 (word_add
                           (conn:int64) (word 1880))) (s:armstate))`;
                          `LENGTH (APPEND (hb:byte list) d) <= 17413`])
            (fun e -> REWRITE_TAC[e; LENGTH; LE_0]) th
      else NO_TAC);
    ALL_TAC];;

let S2N_MP_OK_HB_TAC =
  SUBGOAL_THEN `tls_g_hb (g:tls_ghost) = APPEND (hb:byte list) d` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th ->
      match concl th with
        Comb(Const("?",_),Abs(v,b)) when s2n_mp_hd b = "tls_view_mid" ->
          X_CHOOSE_THEN v (fun vth -> ACCEPT_TAC (MATCH_MP S2N_MP_HB_OF_MID
            vth)) th
      | _ -> NO_TAC);
    ALL_TAC];;

let S2N_MP_OK_PENDING_TAC =
  SUBGOAL_THEN `s2n_srv_pending_in conn s' = tls_g_rest g` ASSUME_TAC THENL
   [S2N_MP_OK_RW_TAC [s2n_srv_pending_in] THEN
    FIRST_ASSUM(fun th ->
      if s2n_mp_hd (concl th) = "s2n_drv_buf_in" &&
         rand(concl th) = `s:armstate` then
        REWRITE_TAC[CONV_RULE S2N_MP_NORM_CONV
                      (REWRITE_RULE[s2n_drv_buf_in] th)]
      else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `tls_g_rest (g:tls_ghost) = []`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[VAL_WORD_0; ARITH_EQ; COND_CLAUSES; EQ_REFL; SUB_REFL;
                WORD_ADD_0; S2N_MP_BYTELIST_0; APPEND];
    ALL_TAC];;

let S2N_MP_OK_IN_REL_TAC =
  SUBGOAL_THEN `s2n_srv_in_rel conn s'` ASSUME_TAC THENL
   [S2N_MP_OK_RW_TAC [s2n_srv_in_rel] THEN
    FIRST_ASSUM(fun th ->
      if s2n_mp_hd (concl th) = "s2n_drv_buf_in" &&
         rand(concl th) = `s:armstate` then
        REWRITE_TAC[CONV_RULE S2N_MP_NORM_CONV
                      (REWRITE_RULE[s2n_drv_buf_in] th)]
      else NO_TAC) THEN
    REWRITE_TAC[VAL_WORD_0; ARITH_EQ; ARITH_LT; EQ_REFL] THEN
    REWRITE_TAC[];
    ALL_TAC];;

let S2N_MP_OK_IO_STATE_TAC =
  SUBGOAL_THEN `s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s'` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_g_fl (g:tls_ghost) = []` then REWRITE_TAC[th] else
        NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `tls_g_hb (g:tls_ghost) = APPEND (hb:byte list) d`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[S2N_MP_IO_STATE_NIL] THEN
    S2N_MP_OK_RW_TAC [s2n_srv_hs_in] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d) <= 17413`
      then REWRITE_TAC[MATCH_MP S2N_MP_MOD32 th] else NO_TAC) THEN
    REWRITE_TAC[WORD_ADD_0; SUB_0; EQ_REFL] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `read (memory :> bytelist
             (read (memory :> bytes64 (word_add conn (word 1872))) s,
              LENGTH (APPEND (hb:byte list) d))) s' = APPEND hb d`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC];;

let S2N_MP_OK_SHAPE_TAC =
  SUBGOAL_THEN `s2n_int_shape (conn:int64) (s':armstate)` ASSUME_TAC THENL
   [S2N_MP_OK_RW_TAC [s2n_int_shape] THEN
    REWRITE_TAC[S2N_MP_BIT0_AND_FB; EQ_REFL] THEN
    S2N_MP_DEEP_FACTS "s2n_int_shape" [s2n_int_shape] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let S2N_MP_OK_BLOBS_TAC =
  SUBGOAL_THEN `s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h:H)
    (s':armstate)` ASSUME_TAC THENL
   [S2N_MP_OK_RW_TAC [s2n_int_blobs] THEN
    REWRITE_TAC[S2N_MP_BIT0_AND_FB; S2N_MP_BIT1_AND_FB; S2N_MP_BIT2_AND_FB;
                EQ_REFL; BIT_WORD_0; VAL_WORD_0; ADD_CLAUSES] THEN
    S2N_MP_DEEP_FACTS "s2n_int_blobs" [s2n_int_blobs] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC];;

let S2N_MP_OK_BUFS_TAC =
  SUBGOAL_THEN `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
    (s':armstate)` ASSUME_TAC THENL
   [S2N_MP_OK_RW_TAC [s2n_int_bufs; s2n_int_stuffer] THEN
    FIRST_ASSUM(fun th ->
      if s2n_mp_hd (concl th) = "s2n_drv_buf_in" &&
         rand(concl th) = `s:armstate` then
        REWRITE_TAC[CONV_RULE S2N_MP_NORM_CONV
                      (REWRITE_RULE[s2n_drv_buf_in] th)]
      else NO_TAC) THEN
    REWRITE_TAC[S2N_MP_BIT0_AND_FB; EQ_REFL; BIT_WORD_0; VAL_WORD_0;
                COND_CLAUSES; LE_REFL; LE_0; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d) <= 17413`
      then REWRITE_TAC[MATCH_MP S2N_MP_MOD32 th] else NO_TAC) THEN
    S2N_MP_DEEP_FACTS "s2n_int_bufs" [s2n_int_bufs; s2n_int_stuffer] THEN
    REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let S2N_MP_OK_POSOK_TAC =
  SUBGOAL_THEN `s2n_srv_pos_ok (conn:int64) (s':armstate)` ASSUME_TAC THENL
   [S2N_MP_OK_RW_TAC [s2n_srv_pos_ok] THEN
    S2N_MP_DEEP_FACTS "s2n_srv_pos_ok" [s2n_srv_pos_ok] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let S2N_MP_OK_STATUS_TAC =
  SUBGOAL_THEN `s2n_srv_in_status (conn:int64) (s':armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_srv_in_status] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let S2N_MP_OK_FINAL_TAC =
  REWRITE_TAC[S2N_MP_HEAD_SPLIT] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_MP_OK_HEAD = prove
 (S2N_MP_OK_HEAD_STMT,
  S2N_MP_OK_INTRO_TAC THEN
  S2N_MP_OK_APART_TAC THEN
  S2N_MP_OK_AGREE_TAC THEN
  S2N_MP_OK_KBL_TAC THEN
  S2N_MP_OK_AFTER_TAC THEN
  S2N_MP_OK_BITS_TAC THEN
  S2N_MP_OK_KS_TAC THEN
  S2N_MP_OK_LEN_TAC THEN
  S2N_MP_OK_FIT_TAC THEN
  S2N_MP_OK_HB_TAC THEN
  S2N_MP_OK_PENDING_TAC THEN
  S2N_MP_OK_IN_REL_TAC THEN
  S2N_MP_OK_IO_STATE_TAC THEN
  S2N_MP_OK_SHAPE_TAC THEN
  S2N_MP_OK_BLOBS_TAC THEN
  S2N_MP_OK_BUFS_TAC THEN
  S2N_MP_OK_POSOK_TAC THEN
  S2N_MP_OK_STATUS_TAC THEN
  S2N_MP_OK_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The abstract part of an exit that leaves an incomplete tail in            *)
(* handshake.io: the ghost state does not change, and it has the abstract    *)
(* invariant and the head condition of the head of the loop.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_INV_OF_MID = prove
 (`!P cfg (g:tls_ghost) (u:byte list) st.
     tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g) (tls_g_ro g)
       (tls_g_R g) (tls_g_rest g) (tls_g_S g) u st F /\
     tls_hs_incomplete u /\ tls_g_fl g = [] /\ tls_g_rest g = []
     ==> tls_inv_abs P cfg g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_inv_abs] THEN
  EXISTS_TAC `st:tls_server_state` THEN
  REWRITE_TAC[tls_inv_st; tls_srv_view] THEN
  ASM_REWRITE_TAC[APPEND_NIL; S2N_MP_REC_INCOMPLETE_NIL] THEN
  UNDISCH_TAC `tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
                 (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) u st F`
                   THEN
  REWRITE_TAC[tls_view_mid] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `R0:byte list` THEN EXISTS_TAC `u:byte list` THEN
  ASM_REWRITE_TAC[APPEND_NIL; APPEND]);;

let S2N_MP_OK_ABS = prove
 (`!P cfg (g:tls_ghost) (hb:byte list) (d:byte list) (ri':tls_rec list) p.
     tls_srv_reads P cfg g /\ tls_g_S g = tls_g_wire P g /\
     tls_g_ri g = APPEND ri' [TlsRec (word 22) d p] /\
     tls_g_fl g = [] /\ tls_g_rest g = [] /\ tls_hs_incomplete hb /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F) /\
     tls_hs_incomplete (APPEND hb d)
     ==> tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ tls_cont P cfg g g /\
         tls_mp_shape g (APPEND hb d) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_inv_abs P cfg (g:tls_ghost)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_INV_OF_MID THEN
    MAP_EVERY EXISTS_TAC [`APPEND (hb:byte list) d`; `st:tls_server_state`]
      THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_mp_shape (g:tls_ghost) (APPEND (hb:byte list) d) g`
    ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_MP_SHAPE_INCOMPLETE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                        `g:tls_ghost`; `hb:byte list`; `ri':tls_rec list`;
                        `d:byte list`; `p:bool`] TLS_MP_HEAD_OK) THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC `st:tls_server_state` THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[tls_cont; TLS_ADV_REFL] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The abstract part of the exit that has processed the whole message: the   *)
(* ghost state with the message appended to the trace (the post of           *)
(* s2n_finish_read) continues the old one, has the shape of the message, and *)
(* the head condition.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_GHOST_FIELDS =
  [tls_g_fl; tls_g_ss; tls_g_tr; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest;
   tls_g_S; tls_g_inp];;

let S2N_MP_DONE_ABS = prove
 (`!P cfg (g:tls_ghost) (g':tls_ghost) (hb:byte list) (d:byte list)
    (ri':tls_rec list) p.
     tls_srv_reads P cfg g /\ tls_g_S g = tls_g_wire P g /\
     tls_g_ri g = APPEND ri' [TlsRec (word 22) d p] /\
     tls_g_fl g = [] /\ tls_g_rest g = [] /\ tls_hs_incomplete hb /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F) /\
     tls_hs_complete (APPEND hb d) /\
     g' = TlsGhost (tls_g_ss g) (APPEND (tls_g_tr g) [EvMsg T (APPEND hb d)])
                   [] (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
                   (tls_g_S g) (tls_g_inp g) /\
     tls_inv_abs P cfg g'
     ==> tls_cont P cfg g g' /\ tls_mp_shape g (APPEND hb d) g' /\
         tls_head_ok P cfg g'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_mp_shape (g:tls_ghost) (APPEND (hb:byte list) d) g'`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`g:tls_ghost`; `g':tls_ghost`; `g':tls_ghost`;
                  `APPEND (hb:byte list) d`; `[]:byte list`]
                 TLS_MP_SHAPE_COMPOSE) THEN
    REWRITE_TAC[APPEND_NIL] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `tls_hs_complete (APPEND (hb:byte list) d)` THEN
    REWRITE_TAC[tls_hs_complete] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = `g':tls_ghost`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    REWRITE_TAC S2N_MP_GHOST_FIELDS THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TLS_MP_SHAPE_INCOMPLETE THEN
    REWRITE_TAC (S2N_MP_INCOMPLETE_NIL :: S2N_MP_GHOST_FIELDS);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_cont] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = `g':tls_ghost`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    REWRITE_TAC[tls_adv] THEN
    REWRITE_TAC S2N_MP_GHOST_FIELDS THEN
    REWRITE_TAC[TLS_IS_PREFIX_REFL] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (EXISTS_TAC `0` THEN
            REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0;
                        SUB_LIST_LENGTH]);
           (FIRST_ASSUM(fun th ->
              if concl th = `tls_g_fl (g:tls_ghost) = []`
              then REWRITE_TAC[th] else NO_TAC) THEN
            REWRITE_TAC[tls_is_prefix; APPEND_NIL] THEN
            EXISTS_TAC `[EvMsg T (APPEND (hb:byte list) d)]` THEN
            REFL_TAC)];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                        `g':tls_ghost`; `hb:byte list`; `ri':tls_rec list`;
                        `d:byte list`; `p:bool`] TLS_MP_HEAD_OK) THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC `st:tls_server_state` THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Pure lemmas of the tail of the pass that processes a whole message.       *)
(* ------------------------------------------------------------------------- *)

(* once the message u is in the trace nothing of the handshake bytes of the *)
(* records read is left over (the precondition of s2n_finish_read) *)

let S2N_MP_FR_HB = prove
 (`!P cfg (g:tls_ghost) (u:byte list) st.
     tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g) (tls_g_ro g)
       (tls_g_R g) (tls_g_rest g) (tls_g_S g) u st F
     ==> tls_hb (APPEND (tls_g_tr g) [EvMsg T u]) (tls_g_ri g) = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid] THEN STRIP_TAC THEN
  MATCH_MP_TAC TLS_HB_OF_SPLIT THEN
  ASM_REWRITE_TAC[TLS_EV_RECV_MSGS_APPEND; tls_ev_recv_msgs; COND_CLAUSES;
                  TLS_ITLIST_APPEND_SNOC; APPEND_NIL]);;

(* the bytes of a list of regions that a frame does not contain are kept     *)

let S2N_MP_FRAME_BYTELIST = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytelist(a,k)) s' = read (memory :> bytelist(a,k)) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_MP_FRAME_BYTES) THEN
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; read; through; o_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* the region (conn + k, n) inside the connection is apart from the regions  *)
(* that the connection is apart from                                         *)

let S2N_MP_ALL_APART_CONN = prove
 (`!(conn:int64) (W:(int64#num)list) k n.
     ALL (nonoverlapping (conn,4280)) W /\ k + n <= 4280
     ==> ALL (nonoverlapping (word_add conn (word k),n)) W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_MP_CONT_CONN THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the values that a receive handler keeps are kept by the calls that write  *)
(* only the regions W of the stack and the TLS block: the fields of the *)
(* connection and the message bytes (hdata, hwc) are apart from W            *)

let S2N_MP_KEEPV_FRAME =
  let w_ty = `(W:(int64#num)list)` in
  let hyp_apart = ASSUME `ALL (nonoverlapping (conn:int64,4280))
    (W:(int64#num)list)` in
  let hyp_frame = ASSUME `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list)))
      (s:armstate) (s':armstate)` in
  let k64 = CONJUNCT1 S2N_MP_FRAME_KEEP
  and k32 = CONJUNCT1(CONJUNCT2 S2N_MP_FRAME_KEEP)
  and k8 = CONJUNCT2(CONJUNCT2 S2N_MP_FRAME_KEEP) in
  let kp th kk n =
    let ap = MP (SPECL [`conn:int64`; w_ty; mk_small_numeral kk;
                        mk_small_numeral n] S2N_MP_ALL_APART_CONN)
                (CONJ hyp_apart
                      (EQT_ELIM(NUM_REDUCE_CONV
                         (mk_binop `(<=):num->num->bool`
                            (mk_binop `(+):num->num->num`
                               (mk_small_numeral kk) (mk_small_numeral n))
                            `4280`)))) in
    MP (SPECL [w_ty;
               mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                       mk_comb(`word:num->int64`,mk_small_numeral kk));
               `s:armstate`; `s':armstate`] th)
       (CONJ ap hyp_frame) in
  let e1660 = kp k32 1660 4 and e1696 = kp k32 1696 4
  and e1700 = kp k32 1700 4 and e1712 = kp k64 1712 8
  and e1736 = kp k32 1736 4 and e1740 = kp k32 1740 4
  and e1748 = kp k8 1748 1 and e1872 = kp k64 1872 8
  and e1900 = kp k32 1900 4 in
  prove
 (`!(conn:int64) (W:(int64#num)list) (s:armstate) (s':armstate).
     ALL (nonoverlapping (conn,4280)) W /\
     ALL (nonoverlapping
            (read (memory :> bytes64 (word_add conn (word 1872))) s,
             val(read (memory :> bytes32 (word_add conn (word 1900))) s))) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_hsl_keepv; LET_DEF; LET_END_DEF; PAIR_EQ; CONS_11] THEN
  ASM_REWRITE_TAC[e1660; e1696; e1700; e1712; e1736; e1740; e1748; e1872;
                  e1900] THEN
  MP_TAC(SPECL [`W:(int64#num)list`;
                `read (memory :> bytes64 (word_add conn (word 1872))) s`;
                `val(read (memory :> bytes32 (word_add conn (word 1900))) s)`;
                `s:armstate`; `s':armstate`] S2N_MP_FRAME_BYTELIST) THEN
  ASM_REWRITE_TAC[]);;

(* a prefix of a region is apart from what the region is apart from          *)

let S2N_MP_PREFIX_APART = prove
 (`!(a:int64) m n (y:int64#num).
     m <= n /\ n <= 2 EXP 64 /\ nonoverlapping (a,n) y
     ==> nonoverlapping (a,m) y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC;
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* the values kept by a handler are kept by the calls after it that write    *)
(* only the stack window and the TLS block (the frame of POSTFR): the        *)
(* equality of S2N_MP_KEEPV_FRAME, from the ghost facts about the data       *)
(* pointer and the write cursor of handshake.io at the state sb, and then    *)
(* the facts about handshake.io, `in` and buffer_in at the current state *)

let S2N_MP_KEEPV_AT_TAC sbn =
  W(fun (asl,g) ->
    let sb = mk_var(sbn,`:armstate`) in
    let sc = s2n_mp_cur_s g in
    let fr1,_,_ = s2n_mp_frames s2n_mp_wst in
    let frame = s2n_mp_asm asl (mk_comb(mk_comb(fr1,sb),sc)) in
    let hp = s2n_mp_asm asl (vsubst [sb,`s:armstate`]
      `s2n_mp_hio_ptr (conn:int64) (iodata:int64)
         (LENGTH (APPEND (hb:byte list) d)) (s:armstate)`) in
    let f1,f2 = CONJ_PAIR(REWRITE_RULE[s2n_mp_hio_ptr] hp) in
    let len = MP (SPECL [`hb:byte list`; `d:byte list`] S2N_MP_LEN_17413)
      (CONJ (s2n_mp_asm asl `tls_hs_complete (APPEND (hb:byte list) d)`)
            (s2n_mp_asm asl `s2n_mp_room (hb:byte list) d`)) in
    let big = s2n_mp_asm asl `17413 <= val (iosz:int32)` in
    let inst = ISPECL [`conn:int64`; s2n_mp_wst; sb; sc] S2N_MP_KEEPV_FRAME in
    let a1,a23 = dest_conj(fst(dest_imp(concl inst))) in
    let a2,a3 = dest_conj a23 in
    let ap1 = TAC_PROOF((asl,a1),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_MP_NONOV_TAC) in
    let ap2 = TAC_PROOF((asl,a2),
      ASSUME_TAC len THEN
      REWRITE_TAC[f1; f2; VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[MATCH_MP S2N_MP_MOD32 len] THEN
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC S2N_MP_PREFIX_APART THEN EXISTS_TAC `val (iosz:int32)` THEN
      REPEAT CONJ_TAC THENL
       [S2N_MP_ARITH_WITH [concl len; concl big];
        MP_TAC(ISPEC `iosz:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC;
        S2N_MP_NONOV_TAC;
        S2N_MP_ARITH_WITH [concl len; concl big];
        MP_TAC(ISPEC `iosz:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC;
        S2N_MP_NONOV_TAC]) in
    ignore a3;
    let keq = MP inst (end_itlist CONJ [ap1; ap2; frame]) in
    ASSUME_TAC keq THEN
    ASSUME_TAC (MP (SPECL [`conn:int64`; `iodata:int64`;
                           `LENGTH (APPEND (hb:byte list) d)`; sb; sc]
                          S2N_MP_HIO_PTR_KEEPV) (CONJ keq hp)) THEN
    S2N_MP_KEEPV_FACTS_TAC sb sc);;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_finish_read after a receive handler that succeeded: the   *)
(* instance of its contract (S2N_HSL_FINISH_READ_CONTRACT) for the message   *)
(* of the pass, as the ens of S2N_MP_CALL_HEAP2.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_FR_HB_EX = prove
 (`!P cfg (g:tls_ghost) (u:byte list).
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) u st F)
     ==> tls_hb (APPEND (tls_g_tr g) [EvMsg T u]) (tls_g_ri g) = []`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
    (ACCEPT_TAC o MATCH_MP S2N_MP_FR_HB)));;

(* bit 8 of the first word of the connection is bit 0 of its second byte    *)

let S2N_MP_BIT8_OF_BYTE1 = prove
 (`!(conn:int64) (s:armstate).
     bit 8 (read (memory :> bytes32 conn) s) <=>
     bit 0 (read (memory :> bytes8 (word_add conn (word 1))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);
              el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  CONV_TAC WORD_BLAST);;

let s2n_mp_fr_contract =
  REWRITE_RULE[s2n_hs_finish_read_contract]
    (MP (INST [`130624`,`n:num`] (SPEC_ALL S2N_HSL_FINISH_READ_CONTRACT))
        (EQT_ELIM(NUM_REDUCE_CONV `2080 <= 130624`)));;

let s2n_mp_fr_ens asl sc =
  let hr = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Var("heap_repr",_),_),s) -> s = sc | _ -> false) asl) in
  let h' = rand(rator(concl hr)) in
  let m = `APPEND (hb:byte list) d` in
  let gF = `TlsGhost (tls_g_ss (g:tls_ghost)) (tls_g_tr g)
              [EvMsg T (APPEND (hb:byte list) d)] (tls_g_ri g) (tls_g_ro g)
              (tls_g_R g) (tls_g_rest g) (tls_g_S g) (tls_g_inp g)` in
  let ra = vsubst [sc,`s:armstate`] `read X30 s` in
  let sp' = `word_sub stackpointer (word 96):int64` in
  let inst = REWRITE_RULE S2N_MP_GHOST_FIELDS
    (SPECL [sp'; ra; h'; gF; m]
       (INST [s2n_mp_prims,`P:tls_prims`] s2n_mp_fr_contract)) in
  (* the environment of the callee *)
  let envsub =
    let th = INST [`130720`,`w:num`] (SPEC_ALL S2N_MP_ENV_SUB) in
    let get c =
      if c = `96 <= 130720` then EQT_ELIM(NUM_REDUCE_CONV c)
      else if c = `cbw <= 130720 - 96` then
        MP (SPEC `cbw:num` (ARITH_RULE `!c. c <= 120000 ==> c <= 130720 - 96`))
           (s2n_mp_asm asl `cbw <= 120000`)
      else if c = `96 <= val (stackpointer:int64)` then
        MP (SPECL [`sk:num`; `val (stackpointer:int64)`]
              (ARITH_RULE `!a b. a + 130720 <= b ==> 96 <= b`))
           (s2n_mp_asm asl `sk + 130720 <= val (stackpointer:int64)`)
      else s2n_mp_asm asl c in
    CONV_RULE(DEPTH_CONV NUM_SUB_CONV)
      (MP th (end_itlist CONJ (map get (conjuncts(fst(dest_imp(concl th)))))))
        in
  let frhb = MP (SPECL [s2n_mp_prims; `cfg:tls_cfg`; `g:tls_ghost`;
                        `APPEND (hb:byte list) d`] S2N_MP_FR_HB_EX)
                (s2n_mp_asm_p asl (fun c -> is_exists c &&
                   has_const_named "tls_view_mid" c)) in
  let known = [envsub; frhb] in
  let get c =
    try find (fun th -> concl th = c) known with Failure _ ->
    try s2n_mp_asm asl c with Failure _ ->
    if is_eq c && lhand c = rand c then REFL (lhand c) else
    failwith ("s2n_mp_fr_ens: missing " ^ string_of_term c) in
  MP inst (end_itlist CONJ (map get (conjuncts(fst(dest_imp(concl inst))))));;

(* before the call: the facts that the contract asks about the state, in the *)
(* forms of the instance (the invariant of the call for the ghost state with *)
(* the message in flight, and ~bit 8 of the first word of the connection) *)

let S2N_MP_FR_PREP_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    (* the message is tls_handshake of its type and body: the flight event
       of *)
    (* the contract of the handler, in the form of the message of the pass *)
    let complete = s2n_mp_asm asl `tls_hs_complete (APPEND (hb:byte list) d)`
      in
    let hdth = SYM(s2n_mp_asm_p asl (fun c ->
      is_eq c && lhand c = s2n_mp_hd_hh () &&
      (rand c = `word 1:byte` || rand c = `word 20:byte`))) in
    let hdapp = s2n_mp_hdapp asl in
    let eq_hs = REWRITE_RULE[hdapp; SYM hdth]
      (MP (SPEC `APPEND (hb:byte list) d` S2N_MP_HS_OF_COMPLETE) complete) in
    let sendin = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sc (concl th))
      asl) in
    let sendin' = REWRITE_RULE[eq_hs] sendin in
    (* ~bit 8 of the first word: from s2n_cfg_ok in the invariant *)
    let split = CONJUNCTS(REWRITE_RULE[S2N_HSL_INV_SPLIT] sendin) in
    let rest = REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in] (el 1 split) in
    let cfgok = find (fun th -> s2n_mp_hd (concl th) = "s2n_cfg_ok")
                     (CONJUNCTS rest) in
    let cs = CONJUNCTS(S2N_MP_ADDR_RULE
      (REWRITE_RULE[s2n_cfg_ok; LET_DEF; LET_END_DEF] cfgok)) in
    let b8 = find (fun th -> concl th =
      vsubst [sc,`s:armstate`]
        `~bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1)))
          (s:armstate))`)
      cs in
    MAP_EVERY ASSUME_TAC
      [sendin';
       REWRITE_RULE[GSYM(SPEC_ALL S2N_MP_BIT8_OF_BYTE1)] b8]);;

(* the frame facts of the stack window and the TLS block between the return  *)
(* of the handler and a later state (S2N_MP_POSTFR_TAC) are for the facts *)
(* about the heap and the invariant: they are removed before a call that *)
(* rebases the frame of the goal *)

let S2N_MP_DROP_WST_TAC =
  let fr1,_,_ = s2n_mp_frames s2n_mp_wst in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(f,_),_) -> f = fr1
    | _ -> false)));;

(* the accumulated frames of the function may have inherited an explicit     *)
(* MAP leaf from the frame facts of POSTFR: the subsumption tactics of the   *)
(* heap calls want its components *)

let S2N_MP_UNMAP_FRAMES_TAC =
  RULE_ASSUM_TAC(fun th ->
    if maychange_term(concl th)
    then BETA_RULE(PURE_REWRITE_RULE[MAP] th) else th);;

let S2N_MP_FR_RUN k =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let ens = s2n_mp_fr_ens asl sc in
    S2N_MP_DROP_WST_TAC THEN S2N_MP_UNMAP_FRAMES_TAC THEN
    S2N_MP_PRECALL_CLEAN_TAC THEN S2N_MP_CALL_HEAP2 S2N_MP_EXEC ens k);;
