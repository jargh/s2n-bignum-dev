(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_RFH_HDR2 of s2n_read_full_record_parts_spec.ml: the header   *)
(* part of the record read s2n_read_full_record, from the point              *)
(* s2n_read_full_record + 513704 at which the five bytes of the record       *)
(* header are in the buffer header_in of the connection. The code tests the  *)
(* first byte of the header for the SSL 2.0 form (the statement says that    *)
(* the form is not SSL 2.0), clears the three fields of the local record     *)
(* (the type, the version and the length) and the 16-bit slot of the length  *)
(* on the stack, stores the connection in the guard of the error blinding    *)
(* and calls s2n_record_header_parse on header_in with the local record as   *)
(* output (the variant with the version bytes,                               *)
(* s2n_record_header_parse_vb_spec.ml). If it fails, which the statement     *)
(* says by the conditions on the established version, the content type and   *)
(* the version of the record, the function goes to the error blinding at     *)
(* s2n_read_full_record + 514280, where this part stops, with the error code *)
(* S2N_ERR_BAD_MESSAGE. Otherwise it clears the guard, calls                 *)
(* s2n_connection_apply_error_blinding on it (with a NULL guard that         *)
(* function returns at once: S2N_HDC_BLIND0), stores the record type at rt   *)
(* and the length on the stack, and continues with the fragment at           *)
(* s2n_read_full_record + 513788, which is S2N_RFH_BODY2, called by its      *)
(* theorem with the heap tactics of utils/alloc_call.ml (the allocator       *)
(* snapshot is kept for the live blocks other than the block of buffer_in).  *)
(*                                                                           *)
(* The proof simulates the code in four cases (the two conditions of the     *)
(* rejection of the header give three cases that end at the stop, and the    *)
(* fourth is the fragment), with the stack of the statement made relative to *)
(* its bottom (WORD_FORALL_OFFSET_TAC 4624), the block of buffer_in apart    *)
(* from the stack, the connection, the thread-local block and rt (so that    *)
(* the bytes of the unread data are kept by the stores), and the version     *)
(* bytes of the record header parse as the postcondition of the statement    *)
(* needs them (the bits 1 to 7 of the byte at conn + 3586 are kept).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_header_parse_vb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* The code of the function and of its callee that the simulation steps      *)
(* through (the blinding), as decoded for the simulation.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HD2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_read_full_record"; "s2n_stuffer_rewind_read";
                         "s2n_connection_apply_error_blinding";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Helpers copied from s2n_read_full_record_codes_proof.ml (the lemmas and   *)
(* tactics of the proof of the statement of the codes file that this proof   *)
(* uses, with the prefix S2N_HDC_ in place of S2N_RFC_).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HDC_VAL5 = prove
 (`val(word 5:int32) = 5`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Chains of zero extensions *)

let S2N_HDC_WORD_ZX_ZX = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> word_zx(word_zx x:N word):P word = word_zx x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:M word` VAL_BOUND) THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> x < a ==> x < b`) THEN
  ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC);;

let S2N_HDC_ZX_CONV =
  SIMP_CONV[WORD_ZX_ZX; S2N_HDC_WORD_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8;
            DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

(* The sign bit of the first header byte (loaded with ldrsb) *)

let S2N_HDC_SX_BIT = WORD_BLAST
 `bit 31 (word_zx (word_zx (word_sx (t:byte):int32):int64):int32) <=>
  bit 7 t`;;

(* Subregions of a region and a pointer into a blob *)

let S2N_HDC_NONOVERLAPPING_SUB = prove
 (`!(a:int64) m i n (x:int64) k.
     nonoverlapping (a,m) (x,k) /\ i + n <= m
     ==> nonoverlapping (word_add a (word i),n) (x,k) /\
         nonoverlapping (x,k) (word_add a (word i),n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[NONOVERLAPPING_SYM]
   `nonoverlapping (p:int64,n) (q,k) ==>
    nonoverlapping (p,n) (q,k) /\ nonoverlapping (q,k) (p,n)`) THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `x:int64`; `k:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN
  REWRITE_TAC[contained] THEN CONTAINED_TAC);;

let S2N_HDC_BYTELIST_HD = prove
 (`!(a:int64) n h l s.
     read (memory :> bytelist(a,SUC n)) s = CONS h l
     ==> read (memory :> bytes8 a) s = h`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT; CONS_11] THEN
  MESON_TAC[]);;

let S2N_HDC_BYTELIST5_HD =
  CONV_RULE(ONCE_DEPTH_CONV NUM_SUC_CONV)
   (SPEC `4` (SPEC `a:int64` S2N_HDC_BYTELIST_HD));;

let S2N_HDC_PEER_SUB = prove
 (`!mode (p:int64) a b n (x:int64) k.
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     nonoverlapping (p,s2n_crypto_parameters_size) (x,k)
     ==> nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n) (x,k) /\
         nonoverlapping (x,k) (s2n_record_parse_peer_gcc13_O2 mode p a b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  MATCH_MP_TAC S2N_HDC_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `s2n_crypto_parameters_size:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HDC_PEER_ADD = prove
 (`!mode (p:int64) a b c.
     word_add (s2n_record_parse_peer_gcc13_O2 mode p a b) (word c) =
     s2n_record_parse_peer_gcc13_O2 mode p (a + c) (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_apply_error_blinding(guard) for a guard that holds NULL    *)
(* (the guard of s2n_read_full_record after a success): it returns 0. It     *)
(* uses 80 bytes of stack.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HDC_BLIND0 = prove
 (`!guard pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; guard,8] /\
     ~(guard = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_apply_error_blinding) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = guard /\
               read (memory :> bytes64 guard) s = word 0)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)])`,
  let ex = S2N_HD2_EXEC in
  MAP_EVERY X_GEN_TAC [`guard:int64`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN X_GEN_TAC `stackpointer:int64` THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(guard:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S2N_HDC_AT t k is the term t at the state sk.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HDC_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

(* ------------------------------------------------------------------------- *)
(* S2N_HDC_RUN_TAC (execth,subs) stops steps the code until the PC is not    *)
(* known or its offset is in stops. At the entry of a callee that is in subs *)
(* (keyed by the offset), the tactic of subs is applied (to the index of the *)
(* next state) and the run goes on: such a tactic must move the PC, or the   *)
(* run loops. The calls of __tls_get_addr go through its contract, and the   *)
(* ADRP instructions through S2N_ADRP_TAC.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HDC_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_HDC_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_HDC_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_HDC_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match (try pc_offset (value asl pcread s) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_HDC_RUN_TAC: TLS variable")
              | None -> failwith "S2N_HDC_RUN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* The regions of the fields of the peer in p (the IV at ivp, the MAC state  *)
(* at mac, the sequence number at seqp and the AEAD context at key + 8) are  *)
(* disjoint from each region that p is disjoint from: S2N_HDC_PEER_FACTS_TAC *)
(* adds those facts for the nonoverlapping assumptions about p.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HDC_PEER_FACTS_TAC =
  let pp = `p:int64,952` in
  let fields =
   [`ivp:int64`,(`904`,`920`,`12`);
    `mac:int64`,(`40`,`472`,`432`);
    `seqp:int64`,(`936`,`944`,`8`);
    `word_add (key:int64) (word 8)`,(`16`,`32`,`8`)] in
  let peq (asl:(string*thm)list) x =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match strip_comb(lhand c) with
         (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
       | _ -> false)) asl) in
  let le a n =
    EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` a n)
                `952`)) in
  W(fun (asl,w) ->
    let regths = mapfilter (fun (_,th) ->
      let c = concl th in
      match strip_comb c with
        (Const("nonoverlapping",_),[l;r]) ->
          if l = pp then th
          else if r = pp then ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
          else failwith ""
      | _ -> failwith "") asl in
    let one (x,(a,b,n)) =
      let eqth =
        match x with
          Comb(Comb(Const("word_add",_),key),_) ->
            let th = peq asl key in
            let th1 = AP_THM (AP_TERM `word_add:int64->int64->int64` th)
                        `word 8:int64` in
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_HDC_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      MAP_EVERY (fun rth ->
        let r = rand(concl rth) in
        let th = SPECL [mode; `p:int64`; a; b; n; fst(dest_pair r);
                        snd(dest_pair r)] S2N_HDC_PEER_SUB in
        let th1 = REWRITE_RULE[eqth] th in
        let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth)) in
        STRIP_ASSUME_TAC th2) regths in
    MAP_EVERY one fields);;

(* Addresses in a region disjoint from (word 0,1) are not NULL *)

let S2N_HDC_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_HDC_NOWRAP = prove
 (`!(a:int64) n.
     nonoverlapping (a,n) (word 0,1) /\ 0 < n /\ n <= 2 EXP 64
     ==> val a + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2 EXP 64 - val(a:int64)`; `0`]) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64;
              VAL_WORD_0] THEN
  SUBGOAL_THEN `(2 EXP 64 - val(a:int64)) MOD 2 EXP 64 = 2 EXP 64 - val a`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(a:int64) + (2 EXP 64 - val a) = 2 EXP 64`
  SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let S2N_HDC_VAL_OFFSET = prove
 (`!(a:int64) n i k.
     val a + n <= 2 EXP 64 /\ i + k <= n /\ 0 < k
     ==> val(word_add a (word i)) + k <= 2 EXP 64 /\
         val(word_add a (word i)) = val a + i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (a:int64) (word i)) = val a + i`
   (fun th -> REWRITE_TAC[th] THEN ASM_ARITH_TAC) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the heap calls, copied from                                *)
(* s2n_read_full_record_prefix_proof.ml (the prefix S2N_HDH_ in place of     *)
(* S2N_RFH_).                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HDH_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_HDH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_HDH_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_HDH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_HDH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_HDH_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_HDH_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

let S2N_HDH_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ALL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_HDH_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else
        (match blocks with
           Comb(Comb(Const("FILTER",_),q),l) ->
             (try
                let cth =
                  if is_comb l && rator l = lv &&
                     rand l = rand(rator(concl hth))
                  then CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE
                                  (CONJ model_th hth))
                  else snd(find (fun (_,th) -> match concl th with
                    Comb(Comb(Const("ALL",_),
                              Abs(b,Comb(Comb(Const("EX",_),
                                Comb(Const("contained",_),b')),_))),l') ->
                      b' = b && l' = l
                  | _ -> false) asl) in
                [MP (ISPECL [rand(rator(concl cth)); q; l]
                       S2N_HDH_ALL_FILTER) cth]
              with Failure _ -> [])
         | _ -> []) in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_HDH_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* Frames: a copy of the tactics of alloc_call.ml that show that a range is  *)
(* contained in a region of the frame, with ALLOC_CONTAINED_TAC extended to  *)
(* an address that is the sum of the base of the region and a symbolic       *)
(* offset (word_add b0 (word(c + e)) in the region at word_add b0 (word c))  *)

let S2N_HDH_CONTAINED_TAC =
  let plus = `(+):num->num->num` in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t =
          if a = b then `0` else
          match a with
            Comb(Comb(Const("word_add",_),b'),Comb(Const("word",_),j))
              when b' = b -> j
          | Comb(Comb(Const("word_add",_),b0),
                 Comb(Const("word",_),Comb(Comb(Const("+",_),c'),e)))
              when (match b with
                      Comb(Comb(Const("word_add",_),b0'),
                           Comb(Const("word",_),c)) ->
                        b0' = b0 && is_numeral c && c' = c
                    | _ -> false) -> e
          | _ ->
            let sp,wsk = (match b with
                Comb(Comb(Const("word_sub",_),sp),wsk) -> sp,wsk
              | _ -> failwith "S2N_HDH_CONTAINED_TAC") in
            let sk = rand wsk in
            match a with
              _ when a = sp -> sk
            | Comb(Comb(Const("word_add",_),sp'),Comb(Const("word",_),j))
                when sp' = sp -> mk_binop plus sk j
            | Comb(Comb(Const("word_sub",_),
                        Comb(Comb(Const("word_add",_),sp'),
                             Comb(Const("word",_),j))),wsk')
                when sp' = sp && wsk' = wsk -> j
            | _ -> failwith "S2N_HDH_CONTAINED_TAC" in
        let nty = hd(snd(dest_type(type_of a))) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(mk_const("word",[nty,`:N`]),t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [nty,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_HDH_CONTAINED_TAC");;

let S2N_HDH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HDH_CONTAINED_TAC in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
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

let S2N_HDH_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_HDH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HDH_FINAL_STATE_TAC sv =
  S2N_HDH_IDEMPOT_TAC THEN
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_HDH_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* The snapshot gives ALL P l; the goal may want ALL P (FILTER Q l): add   *)
(* the instances of S2N_HDH_ALL_FILTER that the goal wants                  *)

let S2N_HDH_FILTER_FACTS_TAC =
  W(fun (asl,w) ->
    let is_allfilter t =
      match t with
        Comb(Comb(Const("ALL",_),_),Comb(Comb(Const("FILTER",_),_),_)) -> true
      | _ -> false in
    let fts = find_terms is_allfilter w in
    MAP_EVERY (fun t ->
      let p = rand(rator t) and fl = rand t in
      let q = rand(rator fl) and l = rand fl in
      let want = mk_comb(mk_comb(rator(rator t),p),l) in
      match (try Some(snd(find (fun (_,th) -> aconv (concl th) want) asl))
             with Failure _ -> None) with
        Some th -> ASSUME_TAC(MP (ISPECL [p;q;l] S2N_HDH_ALL_FILTER) th)
      | None -> ALL_TAC) fts);;

(* The fields of the parameters p that the code reads or writes (the keys,  *)
(* the sequence number, the MAC state) are apart from the regions of the    *)
(* allocator, if p is: the calls carry the facts about them only if they    *)
(* can show that                                                            *)

let S2N_HDH_ALL_PEER = prove
 (`!mode (p:int64) a b n (regions:(int64#num)list).
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size)) regions
     ==> ALL (nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n))
             regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int64`; `k:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x:int64,k:num)` o
    REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> can (term_match []
      `ALL (nonoverlapping (p:int64,s2n_crypto_parameters_size)) regions`)
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`mode:int32`; `p:int64`; `a:num`; `b:num`; `n:num`; `x:int64`;
                `k:num`] S2N_HDC_PEER_SUB) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_HDH_PEER_ALL_TAC =
  let pp = `p:int64,952` in
  let fields =
   [`ivp:int64`,(`904`,`920`,`12`);
    `mac:int64`,(`40`,`472`,`432`);
    `seqp:int64`,(`936`,`944`,`8`);
    `word_add (key:int64) (word 8)`,(`16`,`32`,`8`)] in
  let peq (asl:(string*thm)list) x =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match strip_comb(lhand c) with
         (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
       | _ -> false)) asl) in
  let le a n =
    EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` a n)
                `952`)) in
  W(fun (asl,w) ->
    let allp = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),l)),r) ->
          l = pp && type_of r = `:(int64#num)list` &&
          (match r with Var _ -> true | _ -> false)
      | _ -> false) asl) in
    let regs = rand(concl allp) in
    let one (x,(a,b,n)) =
      let eqth =
        match x with
          Comb(Comb(Const("word_add",_),key),_) ->
            let th = peq asl key in
            let th1 = AP_THM (AP_TERM `word_add:int64->int64->int64` th)
                        `word 8:int64` in
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_HDC_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      let th = SPECL [mode; `p:int64`; a; b; n; regs] S2N_HDH_ALL_PEER in
      let th1 = REWRITE_RULE[eqth] th in
      ASSUME_TAC(MP th1 (CONJ (le a n) (CONJ (le b n) allp))) in
    MAP_EVERY one fields);;

let S2N_HDH_FINAL_TAC =
  W(fun (asl,w) -> S2N_HDH_FINAL_STATE_TAC (rand w)) THEN
  S2N_HDH_FILTER_FACTS_TAC THEN ASM_REWRITE_TAC[];;
let S2N_HDH_STACKWORD_TAC =
  CONV_TAC S2N_STACK_ADDR_CONV THEN ASM_REWRITE_TAC[];;

(* The block of buffer_in (or its empty region when it has no data) is      *)
(* disjoint from what is disjoint from all the regions                      *)

let S2N_HDH_BLOCK_NONOV = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H) s
    (bdata:int64) (bsize:int32) (ball:int32) (xa:int64) (xn:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     (bdata = word 0 ==> bsize = word 0) /\
     (~(bdata = word 0) ==> MEM (bdata,val ball) (live h) /\
                            val bsize <= val ball) /\
     ALL (nonoverlapping (xa,xn)) regions
     ==> nonoverlapping (bdata,val bsize) (xa,xn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `bdata:int64 = word 0` THENL
   [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN
    SUBGOAL_THEN `bsize:int32 = word 0` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[VAL_WORD_0]];
    SUBGOAL_THEN `MEM (bdata:int64,val(ball:int32)) (live (h:H)) /\
                  val(bsize:int32) <= val ball` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ
      (ASSUME `allocator_model regions align (heap_repr:H->armstate->bool)
                live alloc free`)
      (ASSUME `(heap_repr:H->armstate->bool) (h:H) s`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(bdata:int64,val(ball:int32))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `nonoverlapping (bdata:int64,val(ball:int32))
      (xa:int64,xn:num)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(bdata:int64,val(ball:int32))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]]]);;
(* The call tactic of the heap proofs with a tactic applied just before the  *)
(* facts are carried across the call (the facts that are not needed after   *)
(* the call can be dropped: the cost of the carrying is the number of facts *)
(* times the number of components of the frame of the callee)               *)

let S2N_HDH_SUB4_TAC (hook:term->tactic) (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_HDH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL; PAIRWISE;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_HDH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_HDH_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    hook sv THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_HDH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The introduction. The stack pointer of the statement is that of the entry *)
(* of the function; the variable stackpointer of the proof is the bottom of  *)
(* the frame of the function and of the callees' window of 4624 bytes, with  *)
(* the window of the fragment below it (WORD_FORALL_OFFSET_TAC). The         *)
(* hypotheses are assumed one by one (a disjunction among them must not      *)
(* split the goal).                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HD2_PREP1_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4624):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sw + 4624 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HDH_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  S2N_HDC_PEER_FACTS_TAC THEN S2N_HDH_PEER_ALL_TAC;;

let S2N_HD2_INTRO_TAC =
  REPEAT GEN_TAC THEN
  SPEC_TAC(`stackpointer:int64`,`stackpointer:int64`) THEN
  WORD_FORALL_OFFSET_TAC 4624 THEN X_GEN_TAC `stackpointer:int64` THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  S2N_HD2_PREP1_TAC;;

(* ------------------------------------------------------------------------- *)
(* The facts about the addresses that the calls need (the header in the      *)
(* connection, the stack slots of the local record and of the guard of the   *)
(* error blinding are not NULL and do not wrap), and the split on the two    *)
(* conditions under which s2n_record_header_parse rejects the header (the    *)
(* established version with a content type other than 20 to 23, and with a   *)
(* version other than the negotiated one).                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HD2_FACTS_TAC =
  SUBGOAL_THEN `val(word_add conn (word 1624):int64) = val conn + 1624`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1624 < 18446744073709551616`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1624):int64 = word 0) /\
                val(word_add conn (word 1624):int64) + 5 <= 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
    UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
    `val(word_add conn (word 1624):int64) = val conn + 1624`)) THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(word_add stackpointer (word 4608):int64 = word 0) /\
    ~(word_add stackpointer (word 4616):int64 = word 0) /\
    val(word_add stackpointer (word 4608):int64) + 6 <= 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HDC_NONZERO THEN EXISTS_TAC `4624` THEN
      ASM_REWRITE_TAC[ARITH];
      MATCH_MP_TAC S2N_HDC_NONZERO THEN EXISTS_TAC `4624` THEN
      ASM_REWRITE_TAC[ARITH];
      MP_TAC(SPECL [`stackpointer:int64`; `4624`; `4608`; `6`]
                   S2N_HDC_VAL_OFFSET) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV] THEN
      MATCH_MP_TAC S2N_HDC_NOWRAP THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC];;

let S2N_HD2_PFAIL1 = `~(est:byte = word 0) /\ ~(20 <= val(t:byte) /\ val t <=
  23)`;;
let S2N_HD2_PFAIL2 = `~(est:byte = word 0) /\
                 ~(s2n_record_version_gcc13_O2 v =
                   (if val(apv:byte) <= 33 then apv else word 33))`;;

let S2N_HD2_CASES_TAC =
  ASM_CASES_TAC S2N_HD2_PFAIL1 THEN ASM_CASES_TAC S2N_HD2_PFAIL2 THEN
  ASM_REWRITE_TAC[] THEN
  TRY(SUBGOAL_THEN
       `~(est:byte = word 0)
        ==> 20 <= val(t:byte) /\ val t <= 23 /\
            s2n_record_version_gcc13_O2 v =
            (if val(apv:byte) <= 33 then apv else word 33)`
       ASSUME_TAC THENL
        [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC TAUT;
         ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The simulation: the run of the code with the callees by their theorems:   *)
(* s2n_record_header_parse (the variant with the version bytes, as called on *)
(* header_in: the data at conn + 1624, size 5, read cursor 0, write cursor   *)
(* 5) and s2n_connection_apply_error_blinding for a cleared guard            *)
(* (S2N_HDC_BLIND0).                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HD2_SIM th = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HD2_EXEC, th);;

(* s2n_record_header_parse (the variant with the version bytes) on header_in *)
let S2N_HD2_RHP =
  let th = SPEC_ALL
    S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let th' = INST [`word_add conn (word 1624):int64`,`bdata:int64`;
                  `word 5:int32`,`bsize:int32`; `word 0:int32`,`rc:int32`;
                  `word 5:int32`,`wc:int32`] th in
  GENL [`conn:int64`; `h:int64`; `t:byte`; `v:int16`; `len:int16`;
        `est:byte`; `apv:byte`; `fl:byte`; `lrv:byte`; `pc:num`;
        `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; S2N_HDC_VAL5;
                 LT_REFL; LE_REFL; LE_0] th');;

let S2N_HD2_RUN_TAC (extra_subs:(int*(int->tactic))list) (stops:int list) =
  S2N_HDC_RUN_TAC (S2N_HD2_EXEC,
   [layout "s2n_record_header_parse",
    (fun k ->
       S2N_HD2_SIM S2N_HD2_RHP
        [`conn:int64`;
         `word_add (stackpointer:int64) (word 4608)`;
         `t:byte`; `v:int16`; `len:int16`; `est:byte`; `apv:byte`;
         `read (memory :> bytes8(word_add conn (word 3586))) s`;
         `read (memory :> bytes8(word_add conn (word 3585))) s`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_connection_apply_error_blinding",
    (fun k ->
       S2N_HD2_SIM S2N_HDC_BLIND0
        [`word_add (stackpointer:int64) (word 4616)`;
         `pc:num`; `read X30 s`; `read SP s`] k);
    ] @ extra_subs)
   ([514280] @ stops);;

(* ------------------------------------------------------------------------- *)
(* The block of buffer_in is a live block of the allocator, so it is apart   *)
(* from everything that is apart from the regions of the allocator: the      *)
(* stores of the simulation keep the unread bytes in it.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HD2_BLOCK_FACTS_TAC (sv:term) (xs:term list) =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h:H)`,sv)) in
    let nz = find_th (fun c -> c = `~(bd:int64 = word 0)`) in
    let mem = find_th (fun c -> c = `MEM (bd:int64,val(ball:int32)) (live
      (h:H))`) in
    let le = find_th (fun c -> c = `val(bsz:int32) <= val(ball:int32)`) in
    let i1 = TAC_PROOF((asl,`bd:int64 = word 0 ==> bsz:int32 = word 0`),
                       ASM_REWRITE_TAC[]) in
    let i2 = DISCH `~(bd:int64 = word 0)` (CONJ mem le) in
    let regs = el 0 (snd(strip_comb(concl model))) in
    let facts = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                                      (Comb(Comb(Const(",",_),_),_) as x))),r)
                                        ->
          r = regs && exists (fun y -> y = x) xs
      | _ -> false) asl in
    let lem = SPECL (snd(strip_comb(concl model)) @
                     [`h:H`; sv; `bd:int64`; `bsz:int32`; `ball:int32`])
                    S2N_HDH_BLOCK_NONOV in
    MAP_EVERY (fun (_,fth) ->
      let a,n = dest_pair(rand(rand(rator(concl fth)))) in
      let th = SPECL [a;n] lem in
      ASSUME_TAC(MP th (CONJ model (CONJ hr (CONJ i1 (CONJ i2 fth))))))
     facts);;

(* ------------------------------------------------------------------------- *)
(* The call of the fragment (S2N_RFH_BODY2) by its theorem for the stack     *)
(* pointer relative to the bottom of the stack, with the allocator snapshot  *)
(* of the heap tactics. The words that the code left on the stack and in X2  *)
(* are put in the forms of the statement of the callee first.                *)
(* ------------------------------------------------------------------------- *)

let s2n_hd2_bottom th =
  let sp = `stackpointer:int64` in
  let sp' = `word_add (stackpointer:int64) (word 4624)` in
  let stk t =
    if can (find_term ((=) sp)) t &&
       (match t with
          Comb(Comb(Const("word_sub",_),_),_) -> true
        | Comb(Comb(Const("word_add",_),_),_) -> true
        | _ -> false)
    then
      (let th = (S2N_STACK_ADDR_CONV THENC
                 TRY_CONV(REWR_CONV(CONJUNCT1 WORD_ADD_0))) t in
       if rhs(concl th) = t then failwith "nochange" else th)
    else failwith "stk" in
  let vs,_ = strip_forall(concl th) in
  let th1 = SPECL (map (fun v -> if v = sp then sp' else v) vs) th in
  let th2 = CONV_RULE (DEPTH_CONV stk) th1 in
  GENL vs th2;;

let S2N_HD2_SW_NORM = prove
 (`!x:int64 sw.
     word_add x (word_add (word 4624) (word_neg (word (sw + 4624)))) =
     word_sub x (word sw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_HD2_BODY2_B =
  CONV_RULE (DEPTH_CONV (REWR_CONV S2N_HD2_SW_NORM))
    (s2n_hd2_bottom S2N_RFH_BODY2);;

let s2n_hd2_args th alist =
  let vs = fst(strip_forall(concl th)) in
  map (fun v -> try assoc (fst(dest_var v)) alist with Failure _ -> v) vs;;

let S2N_HD2_CURK (asl,w) =
  let n = fst(dest_var(rand w)) in
  int_of_string(String.sub n 1 (String.length n - 1));;
let S2N_HD2_AUTOK (f:int->tactic) : tactic =
  fun g -> f (S2N_HD2_CURK g + 1) g;;

(* The facts about the stack at the state s(k-1), with the addresses in     *)
(* the form word_add stackpointer (word n)                                  *)

let S2N_HD2_NORM_STACK_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       (match lhand c with
          Comb(Comb(Const("read",_),_),s) -> s = sv | _ -> false) &&
       can (find_term ((=) `stackpointer:int64`)) (lhand c)
    then CONV_RULE (LAND_CONV S2N_STACK_ADDR_CONV) th else th);;

let S2N_HD2_BODY_TAC k =
  let lhs = map (fun t -> S2N_HDC_AT t (k-1))
   [`read X2 s`; `read (memory :> bytes8 rt) s`;
    `read (memory :> bytes16(word_add (stackpointer:int64) (word 4606))) s`] in
  S2N_HD2_NORM_STACK_TAC k THEN
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && mem (lhand(concl th)) lhs
    then CONV_RULE(RAND_CONV S2N_HDC_ZX_CONV) th else th) THEN
  S2N_HDH_SUB4_TAC (fun _ -> ALL_TAC) (S2N_HD2_EXEC, S2N_HD2_BODY2_B)
    (s2n_hd2_args S2N_HD2_BODY2_B []) k;;

(* ------------------------------------------------------------------------- *)
(* The paths of the rejection of the header: the simulation to the stop at   *)
(* s2n_read_full_record + 514280.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HD2_BYTES5_TAC =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HDC_BYTELIST5_HD o check (fun th ->
    is_eq(concl th) && lhand(concl th) =
    `read (memory :> bytelist(word_add conn (word 1624),5)) s0`));;

let S2N_HD2_BAD_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HDH_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_HD2_BYTES5_TAC THEN
  S2N_HD2_RUN_TAC [] [] THEN S2N_PC_TAC[S2N_HDC_SX_BIT] THEN
  S2N_HD2_RUN_TAC [] [];;

(* ------------------------------------------------------------------------- *)
(* Setting the bit 0 of the byte of the flag record_version_recorded (the    *)
(* parse of the header does that when it rejects the version) keeps its bits *)
(* 1 to 7.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HD2_OR1_BIT = prove
 (`!(x:byte) i. 1 <= i /\ i < 8 ==> (bit i (word_or x (word 1)) <=> bit i x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIT_WORD_OR; BIT_WORD_1; DIMINDEX_8] THEN
  SUBGOAL_THEN `~(i = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The four paths (the three conditions of the rejection of the header that  *)
(* end at the stop, and the fragment) and the theorem.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HD2_BAD_FULL_TAC =
  S2N_HD2_BAD_TAC THEN S2N_HDH_FINAL_TAC THEN S2N_HDH_STACKWORD_TAC THEN
  TRY(ACCEPT_TAC(SPEC `cvb:byte` S2N_HD2_OR1_BIT));;

let S2N_HD2_MAIN_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_HDH_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_HD2_BLOCK_FACTS_TAC `s0:armstate`
    [`stackpointer:int64,4624`; `conn:int64,4280`; `tlsb:int64,36`;
     `rt:int64,1`] THEN
  S2N_HD2_BYTES5_TAC THEN
  S2N_HD2_RUN_TAC [] [513788] THEN S2N_PC_TAC[S2N_HDC_SX_BIT] THEN
  S2N_HD2_RUN_TAC [] [513788] THEN
  S2N_HD2_AUTOK S2N_HD2_BODY_TAC THEN
  S2N_HDH_FINAL_TAC THEN
  EXISTS_TAC `m:num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC `hF:num` THEN
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_imp c && is_neg(lhand c) && can (find_term ((=) `off:num`)) c
    then REWRITE_RULE[NOT_LT] th else th) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
    can (find_term ((=) `read PC:armstate->int64`)) (concl th))) THEN
  CONV_TAC S2N_STACK_ADDR_CONV THEN ASM_REWRITE_TAC[];;

let S2N_HD2_TAC =
  S2N_HD2_INTRO_TAC THEN S2N_HD2_FACTS_TAC THEN S2N_HD2_CASES_TAC THENL
   [S2N_HD2_BAD_FULL_TAC; S2N_HD2_BAD_FULL_TAC; S2N_HD2_BAD_FULL_TAC;
    S2N_HD2_MAIN_TAC];;

(* The theorem of the statement of the parts file. *)

let S2N_RFH_HDR2 = prove(S2N_RFH_HDR2_STMT, S2N_HD2_TAC);;
