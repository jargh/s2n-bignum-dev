(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_custom_hkdf_expand_spec.ml. The HMAC state    *)
(* is carried between the calls as in s2n_custom_hkdf_extract_proof.ml (the  *)
(* helpers are copies of those there): as the contents hb of its 432 bytes,  *)
(* with a fact about hb that does not mention a state, and the calls of the  *)
(* HMAC functions use corollaries of their theorems in that form with their  *)
(* failures merged. The stack region of the statement contains the frame of  *)
(* 192 bytes and the callees' regions, as windows added for each call only.  *)
(*                                                                           *)
(* The loop is the lemma S2N_CHE_LOOP, from the loop header with the counter *)
(* i, the previous block pv in the buffer of the frame and the first         *)
(* (i - 1) hl bytes of the output, the blocks T(1) ... T(i - 1)              *)
(* (s2n_che_ts), proved by induction on the number n of iterations left      *)
(* (i + n = nr + 1 for nr blocks); the four cases of an iteration (i = 1 or  *)
(* not, the last one or not) are run separately, with the induction          *)
(* hypothesis as a big step at the back edge, and the copy of the last       *)
(* iteration gives the first L bytes of the blocks. The main proof: the      *)
(* errors for an algorithm above 8 and for alg 0, the number of blocks from  *)
(* the division and the remainder computed by the code (udiv and msub,       *)
(* S2N_CHE_DIVMOD and S2N_CHE_NBLOCKS), the error for L = 0 or more than     *)
(* 255 blocks, and the loop lemma, whose result is tls_hkdf_expand.          *)
(*                                                                           *)
(* The merged failures of the corollaries keep the abstract fact             *)
(* s2n_che_ctxs about the HMAC state, and the failure of the loop lemma the  *)
(* representation s2n_hmac_ctxs_gcc13_O2, as the failure cases of the        *)
(* statement have it.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_custom_hkdf_expand_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CHE_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_custom_hkdf_expand"; "plt_tls_get_addr"];;

(* The PC of the loop header *)

let S2N_CHE_LOOP_PC =
  mk_comb(`word:num->int64`,
          mk_binary "+" (`pc:num`,
            mk_small_numeral(layout "s2n_custom_hkdf_expand_loop1")));;

(* ------------------------------------------------------------------------- *)
(* The representations of an HMAC state depend only on its 432 bytes.        *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_SUBBYTES = prove
 (`!(a:int64) n k w s s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + w <= n
     ==> read (memory :> bytes(word_add a (word k),w)) s' =
         read (memory :> bytes(word_add a (word k),w)) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `MIN (n - k) w = w` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add (a:int64) (word k),w)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * w)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD]);;

let S2N_CHE_SUBREADS = prove
 (`!(a:int64) n s s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> (!k. k + 8 <= n
              ==> read (memory :> bytes64(word_add a (word k))) s' =
                  read (memory :> bytes64(word_add a (word k))) s) /\
         (!k. k + 4 <= n
              ==> read (memory :> bytes32(word_add a (word k))) s' =
                  read (memory :> bytes32(word_add a (word k))) s) /\
         (!k. k + 2 <= n
              ==> read (memory :> bytes16(word_add a (word k))) s' =
                  read (memory :> bytes16(word_add a (word k))) s) /\
         (!k. k + 1 <= n
              ==> read (memory :> bytes8(word_add a (word k))) s' =
                  read (memory :> bytes8(word_add a (word k))) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes64; bytes32; bytes16; asword;
              through; read] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  TRY(AP_TERM_TAC THEN MATCH_MP_TAC S2N_CHE_SUBBYTES THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `k:num`; `1`; `s:armstate`;
                 `s':armstate`] S2N_CHE_SUBBYTES) THEN
  ASM_REWRITE_TAC[READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[VAL_EQ] THEN REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let S2N_CHE_TRANSPORT_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let th1 = MATCH_MP S2N_CHE_SUBREADS th in
    let a,b,c,d = match CONJUNCTS th1 with
        [a;b;c;d] -> a,b,c,d | _ -> failwith "S2N_CHE_TRANSPORT_TAC" in
    let th0 = REWRITE_RULE[WORD_ADD_0; ARITH]
                (end_itlist CONJ (map (SPEC `0`) [a;b;c;d])) in
    ASSUME_TAC th1 THEN ASSUME_TAC th0) THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[ARITH];;

let S2N_CHE_CTXS_TRANSPORT = prove
 (`!pc mdr m st ictx ikctx octx okctx s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s' <=>
          s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s)`,
  S2N_CHE_TRANSPORT_TAC);;

let S2N_CHE_KEYED_TRANSPORT = prove
 (`!pc mds mdr H m st ictx ikctx octx okctx alg key s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key s' <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key s)`,
  S2N_CHE_TRANSPORT_TAC);;

let S2N_CHE_STATE_TRANSPORT = prove
 (`!pc mds mdr H m st ictx ikctx octx okctx alg key msg s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key msg s' <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key msg s)`,
  S2N_CHE_TRANSPORT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The representations as facts about the contents hb of the 432 bytes, and  *)
(* the passage between the two forms (INTRO and ELIM).                       *)
(* ------------------------------------------------------------------------- *)

let s2n_che_ctxs = new_definition
 `s2n_che_ctxs (pc:num) (mdr:num->int64->num->byte list->bool) (m:num)
     (st:int64) (ictx:int64) (ikctx:int64) (octx:int64) (okctx:int64)
     (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s`;;

let s2n_che_keyed = new_definition
 `s2n_che_keyed (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (alg:num) (key:byte list) (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
              alg key s`;;

let s2n_che_state = new_definition
 `s2n_che_state (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (alg:num) (key:byte list) (msg:byte list) (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
              alg key msg s`;;

let S2N_CHE_INTRO = prove
 (`(!pc mdr m st ictx ikctx octx okctx s.
      s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s
      ==> s2n_che_ctxs pc mdr m st ictx ikctx octx okctx
            (read (memory :> bytes(st,432)) s)) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key s.
      s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
        s
      ==> s2n_che_keyed pc mds mdr H m st ictx ikctx octx okctx alg key
            (read (memory :> bytes(st,432)) s)) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key msg s.
      s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
        msg s
      ==> s2n_che_state pc mds mdr H m st ictx ikctx octx okctx alg key msg
            (read (memory :> bytes(st,432)) s))`,
  REWRITE_TAC[s2n_che_ctxs; s2n_che_keyed; s2n_che_state] THEN
  MESON_TAC[S2N_CHE_CTXS_TRANSPORT; S2N_CHE_KEYED_TRANSPORT;
            S2N_CHE_STATE_TRANSPORT]);;

let S2N_CHE_ELIM = prove
 (`(!pc mdr m st ictx ikctx octx okctx hb s.
      s2n_che_ctxs pc mdr m st ictx ikctx octx okctx hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key hb s.
      s2n_che_keyed pc mds mdr H m st ictx ikctx octx okctx alg key hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key msg hb s.
      s2n_che_state pc mds mdr H m st ictx ikctx octx okctx alg key msg hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s)`,
  REWRITE_TAC[s2n_che_ctxs; s2n_che_keyed; s2n_che_state] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Corollaries of the theorems of the HMAC functions: for the theorem th of  *)
(* a callee on the state st, the hypothesis ~(st = word 0) and the list      *)
(* extra added, the representation of the state in the precondition          *)
(* (~(st = word 0) ==> pred ... s) replaced by read (memory :>               *)
(* bytes(st,432)) s = hb /\ abs ... hb, and the postcondition replaced by    *)
(* post, which has the outcomes merged (success, or the result -1).          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_ENSURES_MONO = prove
 (`!(P:A->bool) P' Q Q' C.
     (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s)
     ==> ensures step P Q C ==> ensures step P' Q' C`,
  MESON_TAC[ENSURES_PREPOSTCONDITION_THM]);;

let S2N_CHE_COROLLARY_STMT th extra abs post =
  let vs,body = strip_forall(concl th) in
  let hyps,ens = dest_imp body in
  let ensc,eargs = strip_comb ens in
  let stp,p,c = match eargs with [a;b;_;d] -> a,b,d
                | _ -> failwith "S2N_CHE_COROLLARY_STMT" in
  let sv,pre = dest_abs p in
  let stv = find (fun v -> fst(dest_var v) = "st") vs in
  let hbv = `hb:num` in
  let nz = mk_neg(mk_eq(stv,`word 0:int64`)) in
  let rd = mk_eq(list_mk_comb(`read:(armstate,num)component->armstate->num`,
                   [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                              (int64->byte,num)component->
                              (armstate,num)component`,`memory`),
                            mk_comb(`bytes:int64#num->(int64->byte,num)
                                     component`,
                                    mk_pair(stv,`432`)));
                    sv]),hbv) in
  let conv tm =
    if is_imp tm && lhand tm = nz then
      let pr,args = strip_comb(rand tm) in
      mk_conj(rd,list_mk_comb(abs,butlast args @ [hbv]))
    else tm in
  let pre' = list_mk_conj(map conv (conjuncts pre)) in
  list_mk_forall(vs @ [hbv],
    mk_imp(list_mk_conj(nz::extra @ [hyps]),
           list_mk_comb(ensc,[stp;mk_abs(sv,pre');post;c])));;

let S2N_CHE_COROLLARY_TAC th =
  let vs,_ = strip_forall(concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL vs th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_CHE_ENSURES_MONO THEN CONJ_TAC THEN
  X_GEN_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[s2n_che_ctxs; s2n_che_keyed; s2n_che_state] THEN
    MESON_TAC[];
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    (fun tac -> FIRST [DISJ1_TAC THEN tac; DISJ2_TAC THEN tac])
     (ASM_REWRITE_TAC[] THEN REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
      REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
      ASM_SIMP_TAC[S2N_CHE_INTRO] THEN NO_TAC)];;

let S2N_CHE_INIT = prove
 (S2N_CHE_COROLLARY_STMT
   S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT [] `s2n_che_ctxs`
   `\s. read PC s = returnaddress /\
        ((read X0 s = word 0 /\
          ?m' hb'. read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(st,432)) s = hb' /\
                   s2n_che_state pc mds mdr H m' st ictx ikctx octx okctx
                     (val(alg:int32)) kb [] hb' /\
                   s2n_hmac_frame mdr (ko:num->K) m
                     [ictx; ikctx; octx; okctx] m') \/
         (read X0 s = word 0xffffffff /\
          ?m' hb'. read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(st,432)) s = hb' /\
                   s2n_che_ctxs pc mdr m' st ictx ikctx octx okctx hb' /\
                   s2n_hmac_frame mdr (ko:num->K) m
                     [ictx; ikctx; octx; okctx] m'))`,
  S2N_CHE_COROLLARY_TAC S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_CHE_UPDATE = prove
 (S2N_CHE_COROLLARY_STMT
   S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT [] `s2n_che_state`
   `\s. read PC s = returnaddress /\
        ((read X0 s = word 0 /\
          ?m' hb'. read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(st,432)) s = hb' /\
                   s2n_che_state pc mds mdr H m' st ictx ikctx octx okctx
                     alg key (APPEND msg d) hb' /\
                   s2n_hmac_frame mdr (ko:num->K) m [ictx] m') \/
         (read X0 s = word 0xffffffff /\
          ?m' hb'. read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(st,432)) s = hb' /\
                   s2n_che_ctxs pc mdr m' st ictx ikctx octx okctx hb' /\
                   s2n_hmac_frame mdr (ko:num->K) m [ictx] m'))`,
  S2N_CHE_COROLLARY_TAC S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_CHE_DIGEST = prove
 (S2N_CHE_COROLLARY_STMT
   S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`val(size:int32) = EL alg s2n_hash_digest_sizes_gcc13_O2`]
   `s2n_che_state`
   `\s. read PC s = returnaddress /\
        ((read X0 s = word 0 /\
          read (memory :> bytelist(out,val(size:int32))) s =
          tls_hmac (s2n_hmac_hash_gcc13_O2 H alg)
                   (s2n_hmac_block_gcc13_O2 alg) key msg /\
          ?m' hb'. read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(st,432)) s = hb' /\
                   s2n_che_keyed pc mds mdr H m' st ictx ikctx octx okctx
                     alg key hb' /\
                   s2n_hmac_frame mdr (ko:num->K) m [ictx; octx] m') \/
         (read X0 s = word 0xffffffff /\
          ?m' hb'. read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(st,432)) s = hb' /\
                   s2n_che_ctxs pc mdr m' st ictx ikctx octx okctx hb' /\
                   s2n_hmac_frame mdr (ko:num->K) m [ictx; octx] m'))`,
  S2N_CHE_COROLLARY_TAC S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_CHE_RESET = prove
 (S2N_CHE_COROLLARY_STMT
   S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT [] `s2n_che_keyed`
   `\s. read PC s = returnaddress /\
        ((read X0 s = word 0 /\
          ?m' hb'. read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(st,432)) s = hb' /\
                   s2n_che_state pc mds mdr H m' st ictx ikctx octx okctx
                     alg key [] hb' /\
                   s2n_hmac_frame mdr (ko:num->K) m [ictx] m') \/
         (read X0 s = word 0xffffffff /\
          ?m' hb'. read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(st,432)) s = hb' /\
                   s2n_che_ctxs pc mdr m' st ictx ikctx octx okctx hb' /\
                   s2n_hmac_frame mdr (ko:num->K) m [ictx] m'))`,
  S2N_CHE_COROLLARY_TAC S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_CONTAINED_TAC =
  let skv = `sk:num` in
  let rec off t =
    match t with
      Comb(Comb(Const("word_add",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b1 <> None && b2 <> None then failwith "off" else
        ((if b1 = None then b2 else b1), c1 + c2, e1 + e2)
    | Comb(Comb(Const("word_sub",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b2 <> None then failwith "off" else (b1, c1 - c2, e1 - e2)
    | Comb(Const("word",_),n) ->
        if is_numeral n then (None, dest_small_numeral n, 0)
        else if n = skv then (None, 0, 1)
        else (match n with
                Comb(Comb(Const("+",_),x),y) when x = skv && is_numeral y ->
                  (None, dest_small_numeral y, 1)
              | _ -> failwith "off")
    | Var(_,_) -> (Some t, 0, 0)
    | _ -> failwith "off" in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let (ba,ca,ea) = off a and (bb,cb,eb) = off b in
        if ba <> bb then failwith "S2N_CHE_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_CHE_CONTAINED_TAC" else
        let t = if e = 0 then mk_small_numeral c
                else mk_binop `(+):num->num->num` skv (mk_small_numeral c) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(`word:num->int64`,t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_CHE_CONTAINED_TAC");;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_CHE_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_CHE_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_CHE_SUBSTACK_TAC k k' =
  let mk_region j =
    mk_pair(`word_sub stackpointer (word sk):int64`,
            mk_binop `(+):num->num->num` `sk:num`
                     (mk_small_numeral j)) in
  let big = mk_region k and small = mk_region k' in
  let le =
    ARITH_RULE(mk_binop `(<=):num->num->bool` (rand small) (rand big)) in
  ASSUM_LIST(fun ths ->
    let left th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),_) when a = big ->
          MATCH_MP S2N_CHE_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_CHE_FLIP (MATCH_MP S2N_CHE_SUBREGION
                         (CONJ (S2N_CHE_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_CHE_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CHE_STACK_BOUND = prove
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

(* The facts above for the stack region of size sk + n with the callee's     *)
(* region of size sk + d                                                     *)

let S2N_CHE_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_CHE_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_CHE_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* A callee whose stack region of sk + l bytes ends j + l bytes above the    *)
(* bottom of the region of the statement (the window word_sub (word_add      *)
(* stackpointer (word j)) (word sk)): its theorem for the stack pointer      *)
(* word_add stackpointer (word(j + l)) with that region (REBASE2), and the   *)
(* facts about it (GWINDOW_TAC) and about the frame of the caller above it   *)
(* (ABOVE2_TAC).                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_CHE_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_CHE_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_CHE_GWINDOW = prove
 (`!(sp:int64) sk j l k b n.
     j + l <= k /\ nonoverlapping (word_sub sp (word sk),sk + k) (b,n)
     ==> nonoverlapping (word_sub (word_add sp (word j)) (word sk),sk + l)
                        (b,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk + k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word_sub (word_add sp (word j)) (word sk))
               (word_sub sp (word sk)):int64 = word j`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`j:num`; `j:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_CHE_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_CHE_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_CHE_FLIP (MATCH_MP th (S2N_CHE_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_CHE_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_CHE_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC (mk_binop `(<=):num->num->bool`
        (mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral k))
        `2 EXP 64`) THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV NUM_ADD_CONV THENC
                       DEPTH_CONV NUM_SUB_CONV)) THEN
    DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CHE_OUT_NZ = prove
 (`!(a:int64) n. nonoverlapping (a,n) (word 0,1) /\ ~(n = 0)
                 ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`] S2N_CHE_NONZERO) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Digest lengths and zero extensions of the byte hl.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_SIZES = prove
 (`!a. a <= 6
       ==> EL a s2n_hash_digest_sizes_gcc13_O2 =
           EL a s2n_hmac_digest_sizes_gcc13_O2 /\
           EL a s2n_hmac_digest_sizes_gcc13_O2 <= 64 /\
           (EL a s2n_hmac_digest_sizes_gcc13_O2 = 0 <=> a = 0)`,
  REWRITE_TAC[ARITH_RULE `a <= 6 <=> a < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2;
              s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHE_ZXV8 = prove
 (`!x:byte. val(word_zx(word_zx(word_zx x:int32):int64):int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32;
                           DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 256 ==> x < 4294967296 /\ x < 18446744073709551616`]);;

let S2N_CHE_ZXV32 = prove
 (`!x:int32. val(word_zx(word_zx x:int64):int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64]);;

let S2N_CHE_ZXEQ8 = prove
 (`!n. n < 256 ==> word_zx(word_zx(word_zx(word n:byte):int32):int64):int32 =
                   word n /\
                   val(word n:byte) = n /\ val(word n:int32) = n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:byte) = n /\ val(word n:int32) = n`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM VAL_EQ; S2N_CHE_ZXV8]]);;

let s2n_che_t = new_definition
 `s2n_che_t (H:num->byte list->byte list) a pb ib =
    tls_hkdf_t (s2n_hmac_hash_gcc13_O2 H a) (s2n_hmac_block_gcc13_O2 a)
               pb ib`;;

let s2n_che_ts = new_definition
 `s2n_che_ts (H:num->byte list->byte list) a pb ib =
    tls_hkdf_ts (s2n_hmac_hash_gcc13_O2 H a) (s2n_hmac_block_gcc13_O2 a)
                pb ib`;;

let S2N_CHE_LOOP_STMT =
 `!st alg prk info out pdata psize pb idata isize ib odata osize
   ictx ikctx octx okctx mds (H:num->byte list->byte list) HL m0 pc
   stackpointer tga dif mdf duf szf fnf xff cpf mmf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev
   hl nr x19v x20v x21v x22v x23v x24v x25v x26v x27v x28v x29v x30v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\
     val(alg:int32) <= 6 /\ ~(val alg = 0) /\
     EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 = hl /\
     EL (val alg) s2n_hash_digest_sizes_gcc13_O2 = hl /\
     (~(val alg = 0) ==> HL(val alg) = hl) /\
     1 <= hl /\ hl <= 64 /\
     ~(val(osize:int32) = 0) /\ val osize <= 255 * hl /\
     (val osize + hl - 1) DIV hl = nr /\
     ~(st = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word sk),sk + 400))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (st,432))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word sk),sk + 400;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (prk,12))
         [word_sub stackpointer (word sk),sk + 400;
          tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize] /\
     ALL (nonoverlapping (info,12))
         [word_sub stackpointer (word sk),sk + 400;
          tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize] /\
     ALL (nonoverlapping (out,12))
         [word_sub stackpointer (word sk),sk + 400;
          tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize] /\
     ALL (nonoverlapping (pdata,val psize))
         [word_sub stackpointer (word sk),sk + 400;
          tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize; word 0,1] /\
     ALL (nonoverlapping (idata,val isize))
         [word_sub stackpointer (word sk),sk + 400;
          tlsb,libs2n_tls_size; ka,kl; st,432; odata,val osize] /\
     ALL (nonoverlapping (odata,val osize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word sk),sk + 400;
          tlsb,libs2n_tls_size; ea,el; ka,kl; st,432; word 0,1]
     ==> !n i m pv hb.
           1 <= i /\ i <= nr /\ i + n = nr + 1 /\
           (1 < i ==> pv = s2n_che_t H (val alg) pb ib (i - 1)) /\
           s2n_che_ctxs pc mdr m st ictx ikctx octx okctx hb /\
           s2n_hmac_frame mdr ko m0 [ictx; ikctx; octx; okctx] m
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s = word(pc + s2n_custom_hkdf_expand_loop1) /\
                     read SP s = word_add stackpointer (word 208) /\
                     read X19 s = st /\ read X20 s = word i /\
                     read X21 s = word((i - 1) * hl) /\
                     read X22 s = word_add stackpointer (word 336) /\
                     read X23 s = prk /\ read X24 s = info /\
                     read X25 s = out /\ read X26 s = word_zx alg /\
                     read X27 s = word nr /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 312))) s =
                     word_add stackpointer (word 335) /\
                     read (memory :> bytes8
                            (word_add stackpointer (word 334))) s =
                     word hl /\
                     read (memory :> bytelist
                            (word_add stackpointer (word 336),hl)) s = pv /\
                     read (memory :> bytelist(odata,(i - 1) * hl)) s =
                     s2n_che_ts H (val alg) pb ib (i - 1) /\
                     read (memory :> bytes(st,432)) s = hb /\
                     read (memory :> bytes64 prk) s = pdata /\
                     read (memory :> bytes32(word_add prk (word 8))) s =
                     psize /\
                     read (memory :> bytelist(pdata,val psize)) s = pb /\
                     read (memory :> bytes64 info) s = idata /\
                     read (memory :> bytes32(word_add info (word 8))) s =
                     isize /\
                     read (memory :> bytelist(idata,val isize)) s = ib /\
                     read (memory :> bytes64 out) s = odata /\
                     read (memory :> bytes32(word_add out (word 8))) s =
                     osize /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 208))) s = x29v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 216))) s = x30v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 224))) s = x19v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 232))) s = x20v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 240))) s = x21v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 248))) s = x22v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 256))) s = x23v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 264))) s = x24v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 272))) s = x25v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 280))) s = x26v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 288))) s = x27v /\
                     read (memory :> bytes64
                            (word_add stackpointer (word 296))) s = x28v /\
                     read (memory :> bytes64
                            (word(pc + data_s2n_evp_hash + s2n_hash__init)))
                          s =
                     word(pc + s2n_evp_hash_init) /\
                     read (memory :> bytes64
                            (word(pc + data_s2n_evp_hash + s2n_hash__update)))
                          s =
                     word(pc + s2n_evp_hash_update) /\
                     read (memory :> bytes64
                            (word(pc + data_s2n_evp_hash + s2n_hash__digest)))
                          s =
                     word(pc + s2n_evp_hash_digest) /\
                     read (memory :> bytes64
                            (word(pc + data_s2n_evp_hash + s2n_hash__copy)))
                          s =
                     word(pc + s2n_evp_hash_copy) /\
                     read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
                     s2n_evp_mds_gcc13_O2 mds /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex)))
                          s = dif /\
                     read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
                     mdf /\
                     read (memory :> bytes64(word(pc + got_EVP_DigestUpdate)))
                          s = duf /\
                     read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size)))
                          s = szf /\
                     read (memory :> bytes64
                            (word(pc + got_EVP_DigestFinal_ex))) s = fnf /\
                     read (memory :> bytes64
                            (word(pc + got_EVP_DigestFinalXOF))) s = xff /\
                     read (memory :> bytes64
                            (word(pc + got_EVP_MD_CTX_copy_ex))) s = cpf /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev /\
                     read (memory :> bytes(ka,kl)) s = m)
                (\s. read PC s = x30v /\
                     read SP s = word_add stackpointer (word 400) /\
                     read X19 s = x19v /\ read X20 s = x20v /\
                     read X21 s = x21v /\ read X22 s = x22v /\
                     read X23 s = x23v /\ read X24 s = x24v /\
                     read X25 s = x25v /\ read X26 s = x26v /\
                     read X27 s = x27v /\ read X28 s = x28v /\
                     read X29 s = x29v /\ read X30 s = x30v /\
                     ((read X0 s = word 0 /\
                       read (memory :> bytelist(odata,val osize)) s =
                       SUB_LIST(0,val osize)
                         (s2n_che_ts H (val alg) pb ib nr) /\
                       ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                            s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx
                              ikctx octx okctx (val alg) pb [] s /\
                            s2n_hmac_frame mdr ko m0
                              [ictx; ikctx; octx; okctx] m') \/
                      (read X0 s = word 0xffffffff /\
                       ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                            s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx
                              octx okctx s /\
                            s2n_hmac_frame mdr ko m0
                              [ictx; ikctx; octx; okctx] m')))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X26; X27;
                            X28; X29; X30; SP] ,,
                 MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),
                                            sk + 400);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(st,432);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CHE_WREG_TAC r k t ths =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let wr = mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
                           r),s) in
  SUBGOAL_THEN (mk_eq(wr,t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC([WORD_ZX_ZX_32_64] @ ths) THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN NO_TAC;
    ALL_TAC];;

(* The value of a register (or other component) c in the state s *)

let S2N_CHE_VALUE asl c s =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)));;

(* The abstract fact (s2n_che_ctxs, _keyed or _state) about the contents of  *)
(* the HMAC state st in s, as (constant name, arguments)                     *)

let S2N_CHE_HMAC_FACT asl st s =
  let rd = list_mk_comb(`read:(armstate,num)component->armstate->num`,
    [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
               (int64->byte,num)component->(armstate,num)component`,
               `memory`),
             mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                     mk_pair(st,`432`))); s]) in
  let hb = S2N_CHE_VALUE asl (rator rd) s in
  let th = snd(find (fun (_,th) ->
    match strip_comb(concl th) with
      (Const(c,_),args) ->
        mem c ["s2n_che_ctxs"; "s2n_che_keyed"; "s2n_che_state"] &&
        last args = hb
    | _ -> false) asl) in
  let c,args = strip_comb(concl th) in
  fst(dest_const c),args;;

let S2N_CHE_ZXW = prove
 (`!n. n < 2 EXP 32 ==> word_zx(word n:int64):int32 = word n /\
                        word_zx(word n:int32):int64 = word n /\
                        val(word n:int32) = n /\ val(word n:int64) = n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int32) = n /\ val(word n:int64) = n`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_32;
                    DIMINDEX_64] THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let S2N_CHE_IEQ1 = prove
 (`!i. 1 <= i /\ i < 2 EXP 32
       ==> (val(word_sub (word_zx(word i:int64):int32) (word 1)) = 0 <=>
            i = 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP S2N_CHE_ZXW th]) THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP S2N_CHE_ZXW th]) THEN
  CONV_TAC WORD_REDUCE_CONV THEN REFL_TAC);;

let S2N_CHE_NR = prove
 (`!L hl. 1 <= hl /\ ~(L = 0) /\ L <= 255 * hl
          ==> 1 <= (L + hl - 1) DIV hl /\ (L + hl - 1) DIV hl <= 255 /\
              ((L + hl - 1) DIV hl - 1) * hl < L /\
              L <= (L + hl - 1) DIV hl * hl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L + hl - 1`; `hl:num`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = (L + hl - 1) DIV hl` THEN
  ABBREV_TAC `r = (L + hl - 1) MOD hl` THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= q` ASSUME_TAC THENL
   [ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `L + hl - 1 = q * hl + r` THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `q < 256` ASSUME_TAC THENL
   [SUBGOAL_THEN `q * hl < 256 * hl` MP_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LT_MULT_RCANCEL] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q - 1) * hl = q * hl - hl` SUBST1_TAC THENL
   [REWRITE_TAC[RIGHT_SUB_DISTRIB; MULT_CLAUSES]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_CHE_BYTE1 = prove
 (`!(a:int64) b s. read (memory :> bytes8 a) s = b
                   ==> read (memory :> bytelist(a,1)) s = [b]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; num_CONV `1`; bytelist_clauses;
              BYTES8_ELEMENT; READ_ELEMENT] THEN
  SIMP_TAC[]);;

let S2N_CHE_ZXB = prove
 (`(!n. word_zx(word n:int64):byte = word n) /\
   (!n. word_zx(word n:int32):byte = word n) /\
   (!n. word_zx(word_zx(word n:int64):int32):byte = word n)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHE_VAL1 = prove
 (`val(word 1:int32) = 1`, CONV_TAC WORD_REDUCE_CONV);;

(* Bytes appended to a byte list in memory *)

let S2N_CHE_OUT_STEP = prove
 (`!(a:int64) d c (A:byte list) (C:byte list) s.
     read (memory :> bytelist(a,d)) s = A /\
     read (memory :> bytes(word_add a (word d),c)) s = num_of_bytelist C /\
     LENGTH C = c
     ==> read (memory :> bytelist(a,d + c)) s = APPEND A C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(A:byte list) = d` ASSUME_TAC THENL
   [ASM_MESON_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add (a:int64) (word d),c)) s = C`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `A:byte list`; `C:byte list`; `s:armstate`]
    (prove
     (`!(a:int64) p r s.
         read (memory :> bytelist(a,LENGTH p)) s = p /\
         read (memory :> bytelist(word_add a (word(LENGTH p)),LENGTH r)) s =
         r
         ==> read (memory :> bytelist(a,LENGTH p + LENGTH r)) s =
             APPEND p r`,
      REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND;
                  read_bytelist_append]))) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHE_SPLIT3 = prove
 (`!(l:A list) k m.
     k + m <= LENGTH l
     ==> l = APPEND (SUB_LIST(0,k) l)
                    (APPEND (SUB_LIST(k,m) l)
                            (SUB_LIST(k + m,LENGTH l - (k + m)) l))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUB_LIST_LENGTH] THEN
  SUBGOAL_THEN `LENGTH(l:A list) = k + (m + (LENGTH l - (k + m)))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES]);;

let S2N_CHE_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_CHE_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(l:byte list) = n` ASSUME_TAC THENL
   [ASM_MESON_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_CHE_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l1 = SUB_LIST(0,k) (l:byte list)` THEN
  ABBREV_TAC `l2 = SUB_LIST(k,m) (l:byte list)` THEN
  ABBREV_TAC `l3 = SUB_LIST(k + m,n - (k + m)) (l:byte list)` THEN
  SUBGOAL_THEN
   `LENGTH(l1:byte list) = k /\ LENGTH(l2:byte list) = m /\
    LENGTH(l3:byte list) = n - (k + m)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "l2"; "l3"] THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (a,n)) s = (l:byte list)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `n = LENGTH(l1:byte list) + LENGTH(APPEND l2 (l3:byte list))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_CHE_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_CHE_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_CHE_PREFIX_BYTES = prove
 (`!(a:int64) n c (tb:byte list) s.
     read (memory :> bytelist(a,n)) s = tb /\ c <= n
     ==> read (memory :> bytes(a,c)) s = num_of_bytelist(SUB_LIST(0,c) tb) /\
         LENGTH(SUB_LIST(0,c) tb) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `tb:byte list`; `0`; `c:num`;
                `s:armstate`] S2N_CHE_BYTELIST_SUB) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN SIMP_TAC[]);;

(* A region (word_add a (word d),c) inside (a,n) and the ones before it *)

let S2N_CHE_INSIDE = prove
 (`!(a:int64) n d c b m.
     nonoverlapping (a,n) (b,m) /\ d + c <= n
     ==> nonoverlapping (word_add a (word d),c) (b,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word_add a (word d)) a:int64 = word d`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`d:num`; `d:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_CHE_ADJACENT = prove
 (`!(a:int64) d c. d < 2 EXP 64 /\ d + c <= 2 EXP 64
                   ==> nonoverlapping (a,d) (word_add a (word d),c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_RMOD] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_SIMPLE_RIGHT THEN
  ASM_ARITH_TAC);;

let S2N_CHE_SUBW = prove
 (`!(x:int32) d. d <= val x ==> word_sub x (word d) = word(val x - d)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
  ASM_SIMP_TAC[WORD_SUB]);;

let S2N_CHE_ZX1 = prove
 (`!n. n < 256 ==> word_zx(word n:byte):int32 = word n /\
                   word_zx(word n:byte):int64 = word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 256 ==> n < 4294967296`;
               ARITH_RULE `n < 256 ==> n < 18446744073709551616`]);;

let S2N_CHE_HLTHS (asl,w) =
  if exists (fun (_,th) -> concl th = `hl <= 64`) asl then
    let lt = MP (ARITH_RULE `hl <= 64 ==> hl < 256`) (ASSUME `hl <= 64`) in
    [MATCH_MP S2N_CHE_ZXEQ8 lt; MATCH_MP S2N_CHE_ZX1 lt]
  else [];;

let S2N_CHE_CAT_TAC catt =
  W(fun (asl,w) ->
    let s = rand w in
    let x28 = S2N_CHE_VALUE asl `read X28:armstate->int64` s in
    let ift = find_term is_cond x28 in
    let eq = mk_eq(ift,mk_comb(`word:num->int32`,catt)) in
    let hths = S2N_CHE_HLTHS (asl,w) in
    let dth = MATCH_MP S2N_CHE_ZXW (ASSUME `(i - 1) * hl < 2 EXP 32`)
    and dhth = MATCH_MP S2N_CHE_ZXW
                 (ASSUME `(i - 1) * hl + hl < 2 EXP 32`)
    and sth = MATCH_MP S2N_CHE_SUBW
                (ASSUME `(i - 1) * hl <= val(osize:int32)`) in
    SUBGOAL_THEN eq (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC(hths @ [dth]) THEN
      REWRITE_TAC[S2N_WORD_HI_LEMMA; WORD_ZX_ZX_32_64; GSYM WORD_ADD] THEN
      REWRITE_TAC[dhth; sth] THEN
      COND_CASES_TAC THEN AP_TERM_TAC THEN S2N_VAL_ARITH_TAC;
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let cth = MATCH_MP S2N_CHE_ZXW
                (ASSUME (mk_binop `(<):num->num->bool` catt `2 EXP 32`)) in
    S2N_PC_TAC [WORD_ZX_ZX_32_64; cth;
                ASSUME (mk_neg(mk_eq(catt,`0`)))]);;

let S2N_CHE_T_STEP = prove
 (`!(H:num->byte list->byte list) a pb ib i.
     1 <= i
     ==> s2n_che_t H a pb ib i =
         tls_hmac (s2n_hmac_hash_gcc13_O2 H a) (s2n_hmac_block_gcc13_O2 a) pb
                  (APPEND (s2n_che_t H a pb ib (i - 1)) (APPEND ib [word i]))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = SUC(i - 1)` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV o
                     LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_che_t; tls_hkdf_t; SUC_SUB1]);;

let S2N_CHE_TS_STEP = prove
 (`!(H:num->byte list->byte list) a pb ib i.
     1 <= i
     ==> s2n_che_ts H a pb ib i =
         APPEND (s2n_che_ts H a pb ib (i - 1)) (s2n_che_t H a pb ib i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = SUC(i - 1)` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_che_t; s2n_che_ts; tls_hkdf_ts; SUC_SUB1]);;

let S2N_CHE_T0 = prove
 (`!(H:num->byte list->byte list) a pb ib.
     s2n_che_t H a pb ib 0 = [] /\ s2n_che_ts H a pb ib 0 = []`,
  REWRITE_TAC[s2n_che_t; s2n_che_ts; tls_hkdf_t; tls_hkdf_ts]);;

let S2N_CHE_SUB_LIST_APPEND = prove
 (`!(a:A list) b n.
     LENGTH a <= n
     ==> SUB_LIST(0,n) (APPEND a b) = APPEND a (SUB_LIST(0,n - LENGTH a) b)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; LENGTH; SUB_0] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[LE; NOT_SUC; LE_SUC; SUB_SUC] THEN
  REWRITE_TAC[SUB_LIST_CLAUSES] THEN ASM_SIMP_TAC[]);;

let S2N_CHE_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CHE_STATE_GOAL_TAC =
  let e1,e2,e3 = match CONJUNCTS S2N_CHE_ELIM with
      [a;b;c] -> a,b,c | _ -> failwith "S2N_CHE_ELIM" in
  W(fun (asl,w) ->
    let c,args = strip_comb w in
    let cn = fst(dest_const c) in
    let elim,abs,st =
      if cn = "s2n_hmac_state_gcc13_O2" then e3,"s2n_che_state",el 5 args
      else if cn = "s2n_hmac_keyed_gcc13_O2" then e2,"s2n_che_keyed",el 5 args
      else if cn = "s2n_hmac_ctxs_gcc13_O2" then e1,"s2n_che_ctxs",el 3 args
      else failwith "S2N_CHE_STATE_GOAL_TAC" in
    let s = last args in
    let rd = snd(find (fun (_,th) ->
      is_eq(concl th) &&
      lhand(concl th) =
      list_mk_comb(`read:(armstate,num)component->armstate->num`,
        [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                   (int64->byte,num)component->(armstate,num)component`,
                   `memory`),
                 mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                         mk_pair(st,`432`))); s])) asl) in
    let hb = rhs(concl rd) in
    let ab = list_mk_comb(mk_const(abs,[]),butlast args @ [hb]) in
    let ab = try snd(find (fun (_,th) -> aconv (concl th) ab) asl)
             with Failure _ -> failwith "S2N_CHE_STATE_GOAL_TAC: no fact" in
    ACCEPT_TAC(MATCH_MP elim (CONJ ab rd)));;

let S2N_CHE_FRAME_POST_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      (Const("s2n_hmac_frame",_),[_;_;m0;_;mN]) ->
        let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
            (Const("s2n_hmac_frame",_),[_;_;a;_;b]) -> (a,(b,th))
          | _ -> fail()) asl in
        let rec chain m =
          if m = mN then [] else
          let (b,th) = assoc m frs in th :: chain b in
        MAP_EVERY MP_TAC (chain m0) THEN
        REWRITE_TAC[s2n_hmac_frame; MEM] THEN MESON_TAC[]
    | _ -> failwith "S2N_CHE_FRAME_POST_TAC");;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stacks of the callees (ALLOC_CONTAINED_TAC).             *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_CONTAINED_ADD = prove
 (`!(a:int64) d c n. d < 2 EXP 64 /\ d + c <= n
                     ==> contained (word_add a (word d),c) (a,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a (word d)) a:int64 = word d`] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]);;

let S2N_CHE_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (S2N_CHE_CONTAINED_TAC ORELSE
     (MATCH_MP_TAC S2N_CHE_CONTAINED_ADD THEN S2N_VAL_ARITH_TAC)) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_CHE_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> S2N_CHE_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CHE_FRAME_TAC =
  let pth = prove
   (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_CHE_SUBSUMED_TAC;;

(* The stack facts: the frame (stackpointer,400) and the region of the       *)
(* callees' stacks, without the other parts that ALLOC_STACK_TAC adds        *)

let S2N_CHE_DROP_TAC p =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> p(concl th))));;

let S2N_CHE_IS_REGION r t =
  match t with
    Comb(Comb(Const("nonoverlapping",_),a),b) -> a = r || b = r
  | _ -> false;;

let S2N_CHE_LOOP_PREP1_TAC =
  ALLOC_STACK_TAC THEN
  S2N_CHE_DROP_TAC (fun t ->
    S2N_CHE_IS_REGION `word_sub stackpointer (word sk):int64,sk` t ||
    S2N_CHE_IS_REGION
      `word_sub (word_add stackpointer (word 400)) (word sk):int64,sk` t) THEN
  S2N_CHE_STACK_TAC 400 208;;

let S2N_CHE_LOOP_PREP2_TAC =
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

(* The facts about the stack window of a callee whose region has sk + l      *)
(* bytes and starts j bytes above the bottom (j = 0: the region of           *)
(* s2n_hmac_init), added for its call and removed after it                   *)

let S2N_CHE_WIN_REGION (j,l) =
  if j = 0 then
    mk_pair(`word_sub stackpointer (word sk):int64`,
            mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral l))
  else
    mk_pair(mk_comb(mk_comb(`word_sub:int64->int64->int64`,
              mk_comb(mk_comb(`word_add:int64->int64->int64`,
                              `stackpointer:int64`),
                      mk_comb(`word:num->int64`,mk_small_numeral j))),
              `word sk:int64`),
            mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral l));;

let S2N_CHE_WIN_TAC (j,l) =
  if j = 0 then S2N_CHE_SUBSTACK_TAC 400 l
  else S2N_CHE_GWINDOW_TAC j l 400 THEN S2N_CHE_ABOVE2_TAC j l 400;;

let S2N_CHE_UNWIN_TAC (j,l) =
  let r = S2N_CHE_WIN_REGION (j,l) in
  S2N_CHE_DROP_TAC (S2N_CHE_IS_REGION r);;

(* Replace the fact read c s = v by read c s = t, with v rewritten by ths *)

let S2N_CHE_RESTATE_TAC c s t ths =
  let l = mk_comb(c,s) in
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = l then
      let th' = CONV_RULE(RAND_CONV(REWRITE_CONV ths THENC
                                    REWRITE_CONV ths)) th in
      if rand(concl th') = t then ASSUME_TAC th'
      else failwith "S2N_CHE_RESTATE_TAC: form"
    else failwith "S2N_CHE_RESTATE_TAC");;

(* S2N_RUN_TAC with a list of offsets to stop at, as in                      *)
(* s2n_hmac_init_proof.ml                                                    *)

let S2N_CHE_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_CHE_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_CHE_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_CHE_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_CHE_RUN_TAC: TLS variable")
              | None -> failwith "S2N_CHE_RUN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* The loop body: the calls keyed by their entry addresses, for the length   *)
(* catt of the copy of this iteration; stops at the loop header              *)

let S2N_CHE_BODY_RUN_TAC catt =
  let ex = S2N_CHE_EXEC in
  let len = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                 (len, ex, CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let hi = sim (S2N_CHE_REBASE 208 S2N_CHE_INIT)
  and hu = sim (S2N_CHE_REBASE2 112 96 S2N_CHE_UPDATE)
  and hdg = sim (S2N_CHE_REBASE2 48 160 S2N_CHE_DIGEST)
  and hr = sim (S2N_CHE_REBASE2 96 112 S2N_CHE_RESET)
  and mm = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let common = [`mds:num->int64`; `H:num->byte list->byte list`] in
  let ctxs = [`ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`] in
  let tail = [`sk:num`; `ka:int64`; `kl:num`;
              `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
              `read (memory :> bytes(st:int64,432)) s`] in
  let kam = `read (memory :> bytes(ka:int64,kl)) s` in
  let algn = `val(alg:int32)` in
  let prev = `word_add stackpointer (word 336):int64`
  and ctr = `word_add stackpointer (word 335):int64` in
  let st_of k = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let init_tac k =
    S2N_CHE_WREG_TAC `W1` k `alg:int32` [] THEN
    S2N_CHE_WREG_TAC `W3` k `psize:int32` [] THEN
    S2N_CHE_WIN_TAC (0,208) THEN
    hi ([`st:int64`; `alg:int32`; `pdata:int64`; `psize:int32`;
         `pb:byte list`] @ ctxs @ common @
        [`HL:num->num`; kam; `pc:num`; `read X30 s`; `stackpointer:int64`;
         `tga:int64`; `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`;
         `fnf:int64`; `xff:int64`; `cpf:int64`; `mmf:int64`] @ tail) k THEN
    S2N_CHE_UNWIN_TAC (0,208)
  and update_tac k (asl,w as g) =
    let s = st_of k in
    let x1 = S2N_CHE_VALUE asl `read X1:armstate->int64` s in
    let _,args = S2N_CHE_HMAC_FACT asl `st:int64` s in
    let key = el 11 args and msg = el 12 args in
    let ths = S2N_CHE_HLTHS g in
    let vth = CONJUNCT2(CONJUNCT2(hd ths)) in
    let call data size d =
      S2N_CHE_WIN_TAC (112,96) THEN
      hu ([`st:int64`; data; size; d] @ ctxs @ [algn; key; msg] @ common @
          [kam; `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
           `mdf:int64`; `duf:int64`] @ tail) k THEN
      S2N_CHE_UNWIN_TAC (112,96) in
    (if x1 = prev then
       S2N_CHE_WREG_TAC `W2` k `word hl:int32` ths THEN
       ASSUME_TAC vth THEN
       call prev `word hl:int32` `s2n_che_t H (val(alg:int32)) pb ib (i - 1)`
       THEN FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl vth))
     else if x1 = ctr then
       let b8 = mk_comb(`read (memory :> bytes8 (word_add stackpointer
                           (word 335))):armstate->byte`,s) in
       let bth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                         lhand(concl th) = b8) asl) in
       let lth = REWRITE_RULE[S2N_CHE_ZXB]
                   (MATCH_MP S2N_CHE_BYTE1 bth) in
       ASSUME_TAC lth THEN ASSUME_TAC S2N_CHE_VAL1 THEN
       S2N_CHE_WREG_TAC `W2` k `word 1:int32` [] THEN
       call ctr `word 1:int32` `[word i:byte]` THEN
       FIRST_X_ASSUM(K ALL_TAC o check (fun t ->
         concl t = concl S2N_CHE_VAL1))
     else
       S2N_CHE_WREG_TAC `W2` k `isize:int32` [] THEN
       call `idata:int64` `isize:int32` `ib:byte list`) g
  and digest_tac k (asl,w as g) =
    let s = st_of k in
    let _,args = S2N_CHE_HMAC_FACT asl `st:int64` s in
    let key = el 11 args and msg = el 12 args in
    let ths = S2N_CHE_HLTHS g in
    let vth = CONJUNCT2(CONJUNCT2(hd ths)) in
    (S2N_CHE_WREG_TAC `W2` k `word hl:int32` ths THEN
     ASSUME_TAC vth THEN S2N_CHE_WIN_TAC (48,160) THEN
     hdg ([`st:int64`; prev; `word hl:int32`] @ ctxs @ [algn; key; msg] @
          common @
          [`HL:num->num`; kam; `pc:num`; `read X30 s`; `stackpointer:int64`;
           `tga:int64`; `mdf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
           `cpf:int64`; `duf:int64`] @ tail) k THEN
     S2N_CHE_UNWIN_TAC (48,160) THEN
     FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl vth))) g
  and reset_tac k (asl,w as g) =
    let s = st_of k in
    let _,args = S2N_CHE_HMAC_FACT asl `st:int64` s in
    let key = el 11 args in
    (S2N_CHE_WIN_TAC (96,112) THEN
     hr ([`st:int64`] @ ctxs @ [algn; key] @ common @
        [kam; `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
         `cpf:int64`] @ tail) k THEN
     S2N_CHE_UNWIN_TAC (96,112)) g
  and memmove_tac k (asl,w as g) =
    let s = st_of k in
    let dt = `word_add odata (word((i - 1) * hl)):int64` in
    let lt = mk_comb(`word:num->int64`,catt) in
    let pl = mk_comb(`read (memory :> bytelist(word_add stackpointer
                        (word 336),hl)):armstate->byte list`,s) in
    let pvf = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = pl) asl) in
    let le = ASSUME(mk_binop `(<=):num->num->bool` catt `hl:num`) in
    let pth = MATCH_MP S2N_CHE_PREFIX_BYTES (CONJ pvf le) in
    let xt = rand(concl(CONJUNCT1 pth)) in
    let cth = MATCH_MP S2N_CHE_ZXW
                (ASSUME (mk_binop `(<):num->num->bool` catt `2 EXP 32`)) in
    let vth = last(CONJUNCTS cth) in
    let dth = MATCH_MP S2N_CHE_ZXW (ASSUME `(i - 1) * hl < 2 EXP 32`) in
    (S2N_CHE_RESTATE_TAC `read X0:armstate->int64` s dt
       [dth; WORD_ZX_ZX_32_64] THEN
     S2N_CHE_RESTATE_TAC `read X2:armstate->int64` s lt
       [cth; WORD_ZX_ZX_32_64] THEN
    ASSUME_TAC(CONJUNCT1 pth) THEN ASSUME_TAC vth THEN
    mm [dt; prev; lt; xt; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl vth)) THEN
    (fun g' -> 
      let s' = mk_var("s"^string_of_int k,`:armstate`) in
      let ol = mk_comb(`read (memory :> bytelist(odata,(i - 1) * hl)):
                         armstate->byte list`,s') in
      let oth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhand(concl th) = ol) (fst g')) in
      let bl = list_mk_comb(`read:(armstate,num)component->armstate->num`,
                 [mk_comb(`(:>) memory:(int64->byte,num)component->
                            (armstate,num)component`,
                          mk_comb(`bytes:int64#num->(int64->byte,num)
                                   component`,mk_pair(dt,catt))); s']) in
      let bth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhand(concl th) = bl) (fst g')) in
      ASSUME_TAC(MATCH_MP S2N_CHE_OUT_STEP
        (CONJ oth (CONJ bth (CONJUNCT2 pth)))) g')) g in
  fun stops ->
    S2N_CHE_RUN_TAC (ex,
     [layout "s2n_calculate_stacktrace",
      (fun k -> cs [`pc:num`; `read X30 s`] k);
      layout "s2n_hmac_init", init_tac;
      layout "s2n_hmac_update", update_tac;
      layout "s2n_hmac_digest", digest_tac;
      layout "s2n_ensure_memmove_trace", memmove_tac;
      layout "s2n_hmac_reset", reset_tac], stops);;

(* Arithmetic of an iteration: with d = (i - 1) * hl, the facts about d,     *)
(* hl and the length catt of the copy (hl before the last iteration,         *)
(* val osize - d = cc in the last)                                           *)

let S2N_CHE_ARITH_LT = prove
 (`!i nr hl L. 1 <= i /\ i < nr /\ (nr - 1) * hl < L /\ hl <= 64 /\
               L < 2 EXP 32
               ==> (i - 1) * hl + hl <= L /\ (i - 1) * hl < L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i - 1) * hl + hl = i * hl` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 MULT_CLAUSES)] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i * hl <= (nr - 1) * hl` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(i - 1) * hl <= i * hl` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_CHE_ARITH_EQ = prove
 (`!i nr hl L. 1 <= i /\ i <= nr /\ nr <= i /\ (nr - 1) * hl < L /\
               L <= nr * hl
               ==> L <= (i - 1) * hl + hl /\ (i - 1) * hl < L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i:num = nr` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(nr - 1) * hl + hl = nr * hl` SUBST1_TAC THENL
   [UNDISCH_TAC `1 <= nr` THEN SPEC_TAC(`nr:num`,`nr:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[ARITH; SUC_SUB1; MULT_CLAUSES] THEN
    ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_CHE_FACTS_TAC catt =
  let dt = `(i - 1) * hl` in
  (* d and d + catt in the bounds *)
  SUBGOAL_THEN `val(osize:int32) < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32];
    ALL_TAC] THEN
  (W(fun (asl,w) ->
     if can (find (fun (_,th) -> concl th = `i < nr`)) asl then
       MP_TAC(SPECL [`i:num`; `nr:num`; `hl:num`; `val(osize:int32)`]
                    S2N_CHE_ARITH_LT)
     else
       MP_TAC(SPECL [`i:num`; `nr:num`; `hl:num`; `val(osize:int32)`]
                    S2N_CHE_ARITH_EQ)) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC])
   [`(i - 1) * hl < 2 EXP 32`; `(i - 1) * hl + hl < 2 EXP 32`;
    `(i - 1) * hl <= val(osize:int32)`;
    mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` dt catt)
      `val(osize:int32)`;
    mk_binop `(<):num->num->bool` catt `2 EXP 32`;
    mk_binop `(<=):num->num->bool` catt `hl:num`;
    mk_neg(mk_eq(catt,`0`));
    mk_binop `(<=):num->num->bool` catt `64`] THEN
  (* the destination of the copy *)
  ASSUM_LIST(fun ths ->
    let le = ASSUME (mk_binop `(<=):num->num->bool`
                       (mk_binop `(+):num->num->num` dt catt)
                       `val(osize:int32)`) in
    let one th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),_)
          when a = `odata:int64,val(osize:int32)` ->
          MATCH_MP S2N_CHE_INSIDE (CONJ th le)
      | Comb(Comb(Const("nonoverlapping",_),_),b)
          when b = `odata:int64,val(osize:int32)` ->
          S2N_CHE_FLIP(MATCH_MP S2N_CHE_INSIDE
                         (CONJ (S2N_CHE_FLIP th) le))
      | _ -> failwith "S2N_CHE_FACTS_TAC" in
    MAP_EVERY (fun th -> try ASSUME_TAC(one th) with Failure _ -> ALL_TAC)
              ths) THEN
  MP_TAC(SPECL [`odata:int64`; dt; catt] S2N_CHE_ADJACENT) THEN
  ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`odata:int64`; `val(osize:int32)`; dt] S2N_CHE_NONZERO) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_VAL_ARITH_TAC]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `400`; `336`] S2N_CHE_NONZERO) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; DISCH_TAC];;

let S2N_CHE_IHL = prove
 (`!i hl. 1 <= i ==> (i - 1) * hl + hl = i * hl`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH; SUC_SUB1; MULT_CLAUSES] THEN
  ARITH_TAC);;

let S2N_CHE_STATE_CTXS = prove
 (`!pc mds mdr H m st ictx ikctx octx okctx alg key msg hb.
     s2n_che_state pc mds mdr H m st ictx ikctx octx okctx alg key msg hb
     ==> s2n_che_ctxs pc mdr m st ictx ikctx octx okctx hb`,
  REWRITE_TAC[s2n_che_state; s2n_che_ctxs; s2n_hmac_state_gcc13_O2;
              s2n_hmac_keyed_gcc13_O2] THEN MESON_TAC[]);;

(* The block of the iteration i: the digest written into the buffer *)

let S2N_CHE_BLOCK_TAC =
  REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN
  W(fun (asl,w) -> REWRITE_TAC[MATCH_MP S2N_CHE_T_STEP (ASSUME `1 <= i`)]) THEN
  TRY(FIRST_ASSUM(fun th ->
        if concl th = `s2n_che_t H (val(alg:int32)) pb ib (i - 1) = []`
        then REWRITE_TAC[th] else NO_TAC)) THEN
  REWRITE_TAC[APPEND; GSYM APPEND_ASSOC];;

(* At the loop header after the iteration i < nr: the facts in the forms of  *)
(* the precondition for i + 1, and the induction hypothesis as a big step    *)

let S2N_CHE_BACK_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let k = int_of_string(let n = fst(dest_var s) in
                          String.sub n 1 (String.length n - 1)) in
    let zxi = MATCH_MP S2N_CHE_ZXW
      (MP (ARITH_RULE `i < 256 ==> i < 2 EXP 32`) (ASSUME `i < 256`))
    and zxi1 = MATCH_MP S2N_CHE_ZXW
      (MP (ARITH_RULE `i < 256 ==> i + 1 < 2 EXP 32`) (ASSUME `i < 256`))
    and dth = MATCH_MP S2N_CHE_ZXW (ASSUME `(i - 1) * hl < 2 EXP 32`)
    and dhth = MATCH_MP S2N_CHE_ZXW (ASSUME `(i - 1) * hl + hl < 2 EXP 32`)
    and ihl = MP (SPECL [`i:num`; `hl:num`] S2N_CHE_IHL)
                 (ASSUME `1 <= i`) in
    let ihlt = MATCH_MP S2N_CHE_ZXW
      (REWRITE_RULE[ihl] (ASSUME `(i - 1) * hl + hl < 2 EXP 32`)) in
    (* the block T_i in the buffer and its length *)
    let pl = mk_comb(`read (memory :> bytelist(word_add stackpointer
                        (word 336),hl)):armstate->byte list`,s) in
    let pvf = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = pl) asl) in
    let tb = rand(concl pvf) in
    let lth = MATCH_MP S2N_CHE_BYTELIST_LENGTH pvf in
    let bth = TAC_PROOF((asl,mk_eq(tb,`s2n_che_t H (val(alg:int32)) pb ib i`)),
                        S2N_CHE_BLOCK_TAC) in
    (* the output so far *)
    let ol = mk_comb(`read (memory :> bytelist(odata,(i - 1) * hl + hl)):
                       armstate->byte list`,s) in
    let oth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = ol) asl) in
    let srefl = MATCH_MP SUB_LIST_REFL
                  (MATCH_MP (ARITH_RULE `x = n ==> x <= n`) lth) in
    let oth' = CONV_RULE(LAND_CONV(REWRITE_CONV[ihl]) THENC
                         RAND_CONV(REWRITE_CONV[srefl] THENC
                                   REWRITE_CONV[bth] THENC
                                   REWRITE_CONV[GSYM(MATCH_MP S2N_CHE_TS_STEP
                                     (ASSUME `1 <= i`))])) oth in
    (* the HMAC state and the frame *)
    let rd = mk_comb(`read (memory :> bytes(st:int64,432)):armstate->num`,s)
    and ka = mk_comb(`read (memory :> bytes(ka:int64,kl)):armstate->num`,s) in
    let hb = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = rd) asl)))
    and mk = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = ka) asl))) in
    let sth = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        (Const("s2n_che_state",_),args) -> last args = hb
      | _ -> false) asl) in
    let cth = MATCH_MP S2N_CHE_STATE_CTXS sth in
    let fgoal = list_mk_comb(`s2n_hmac_frame (mdr:num->int64->num->byte list
                    ->bool) (ko:num->K) m0 [ictx; ikctx; octx; okctx]`,[mk]) in
    S2N_CHE_RESTATE_TAC `read X20:armstate->int64` s `word(i + 1):int64`
      [zxi; GSYM WORD_ADD; zxi1] THEN
    S2N_CHE_RESTATE_TAC `read X21:armstate->int64` s `word(i * hl):int64`
      [dth; WORD_ZX_ZX_32_64; GSYM WORD_ADD; ihl; ihlt] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl oth)) THEN
    ASSUME_TAC oth' THEN ASSUME_TAC cth THEN
    SUBGOAL_THEN fgoal ASSUME_TAC THENL
     [S2N_CHE_FRAME_POST_TAC; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i + 1`; mk; tb; hb] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
          (concl th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ADD_SUB] THEN ASM_REWRITE_TAC[bth] THEN
      UNDISCH_TAC `i < nr` THEN UNDISCH_TAC `i + SUC n = nr + 1` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ADD_SUB] THEN
    ARM_BIGSTEP_TAC S2N_CHE_EXEC ("s"^string_of_int(k+1)));;

let S2N_CHE_LOOP_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM;
              UNWIND_THM1; UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_CHE_FRAME_TAC; S2N_CHE_STATE_GOAL_TAC; S2N_CHE_FRAME_POST_TAC;
         CONV_TAC WORD_RULE];;

(* Resolution of a branch by S2N_PC_TAC ths, failing if it stays open *)

let S2N_CHE_PC_COND (asl,w) =
  match w with
    Comb(Comb(Comb(Const("eventually",_),_),_),(Var(_,_) as s)) ->
      let l = mk_comb(`read PC:armstate->int64`,s) in
      (try is_cond(rhs(concl(snd(find (fun (_,th) ->
             is_eq(concl th) && lhand(concl th) = l) asl))))
       with Failure _ -> false)
  | _ -> false;;

let S2N_CHE_RES_TAC ths =
  S2N_PC_TAC ths THEN
  (fun g -> if S2N_CHE_PC_COND g then failwith "S2N_CHE_RES_TAC"
            else ALL_TAC g);;

(* The branches of the loop body: i = 1 (from the case fact), the length of  *)
(* the copy (CAT_TAC), the result of the copy, and the end of the loop       *)

let S2N_CHE_BRANCH_TAC catt =
  W(fun (asl,w) ->
    let zxi = MATCH_MP S2N_CHE_ZXW
      (MP (ARITH_RULE `i < 256 ==> i < 2 EXP 32`) (ASSUME `i < 256`))
    and zxi1 = MATCH_MP S2N_CHE_ZXW
      (MP (ARITH_RULE `i < 256 ==> i + 1 < 2 EXP 32`) (ASSUME `i < 256`))
    and zxnr = MATCH_MP S2N_CHE_ZXW
      (MP (ARITH_RULE `nr <= 255 ==> nr < 2 EXP 32`) (ASSUME `nr <= 255`)) in
    let ncase =
      if exists (fun (_,th) -> concl th = `i < nr`) asl then
        MP (ARITH_RULE `i < nr ==> (i + 1 <= nr <=> T)`) (ASSUME `i < nr`)
      else
        MP (ARITH_RULE `nr <= i ==> (i + 1 <= nr <=> F)`) (ASSUME `nr <= i`) in
    FIRST [S2N_CHE_RES_TAC [];
           S2N_CHE_CAT_TAC catt;
           S2N_CHE_RES_TAC [VAL_EQ_0];
           S2N_CHE_RES_TAC [NOCARRY_WORD_SUB; WORD_ZX_ZX_32_64; zxi;
                            GSYM WORD_ADD; zxi1; zxnr; ncase]]);;

let S2N_CHE_DRIVE_TAC catt =
  let stops = [layout "s2n_custom_hkdf_expand_loop1"] in
  let run = S2N_CHE_BODY_RUN_TAC catt stops in
  let rec drive n g =
    if S2N_CHE_PC_COND g then
      if n = 0 then failwith "S2N_CHE_DRIVE_TAC: unresolved branch"
      else (S2N_CHE_BRANCH_TAC catt THEN run THEN drive (n - 1)) g
    else ALL_TAC g in
  run THEN drive 8;;

(* At the end of the last iteration: the output as the first osize bytes     *)
(* of the blocks                                                             *)

let S2N_CHE_EXIT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let pl = mk_comb(`read (memory :> bytelist(word_add stackpointer
                        (word 336),hl)):armstate->byte list`,s) in
    match filter (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pl)
                 asl with
      [] -> ALL_TAC
    | (_,pvf)::_ ->
    let tb = rand(concl pvf) in
    let bth = TAC_PROOF((asl,mk_eq(tb,`s2n_che_t H (val(alg:int32)) pb ib i`)),
                        S2N_CHE_BLOCK_TAC) in
    let ol = mk_comb(`read (memory :> bytelist(odata,(i - 1) * hl + cc)):
                       armstate->byte list`,s) in
    let oth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = ol) asl) in
    let lts = ASSUME `LENGTH(s2n_che_ts H (val(alg:int32)) pb ib (i - 1)) =
                      (i - 1) * hl` in
    let eqn = TAC_PROOF((asl,
      `SUB_LIST(0,val(osize:int32)) (s2n_che_ts H (val(alg:int32)) pb ib nr) =
       APPEND (s2n_che_ts H (val alg) pb ib (i - 1))
              (SUB_LIST(0,cc) (s2n_che_t H (val alg) pb ib i))`),
      SUBGOAL_THEN `nr:num = i` SUBST1_TAC THENL
       [UNDISCH_TAC `i <= nr` THEN UNDISCH_TAC `nr <= i` THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[MATCH_MP S2N_CHE_TS_STEP (ASSUME `1 <= i`)] THEN
      W(fun (asl,w) -> MP_TAC(ISPECL
        [`s2n_che_ts H (val(alg:int32)) pb ib (i - 1)`;
         `s2n_che_t H (val(alg:int32)) pb ib i`; `val(osize:int32)`]
        S2N_CHE_SUB_LIST_APPEND)) THEN
      REWRITE_TAC[lts] THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      S2N_VAL_ARITH_TAC) in
    let lth = TAC_PROOF((asl,`(i - 1) * hl + cc = val(osize:int32)`),
                        S2N_VAL_ARITH_TAC) in
    let oth' = CONV_RULE(LAND_CONV(REWRITE_CONV[lth]) THENC
                         RAND_CONV(REWRITE_CONV[bth; GSYM eqn])) oth in
    FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl oth)) THEN
    ASSUME_TAC oth');;

(* One case of the iteration i: whether i = 1 and whether i < nr *)

let S2N_CHE_CASE_TAC one last =
  let catt = if last then `cc:num` else `hl:num` in
  (if last then
     SUBGOAL_THEN `nr <= i` ASSUME_TAC THENL
      [UNDISCH_TAC `~(i < nr)` THEN ARITH_TAC; ALL_TAC] THEN
     ABBREV_TAC `cc = val(osize:int32) - (i - 1) * hl`
   else ALL_TAC) THEN
  (if one then
     SUBGOAL_THEN `val(word_sub (word_zx(word i:int64):int32) (word 1)) = 0`
      ASSUME_TAC THENL
      [MP_TAC(SPEC `i:num` S2N_CHE_IEQ1) THEN ANTS_TAC THENL
        [MAP_EVERY UNDISCH_TAC [`1 <= i`; `i < 256`] THEN ARITH_TAC;
         ALL_TAC] THEN
       DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     SUBGOAL_THEN `s2n_che_t H (val(alg:int32)) pb ib (i - 1) = []`
      ASSUME_TAC THENL
      [ASM_REWRITE_TAC[ARITH; S2N_CHE_T0]; ALL_TAC] THEN
     FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `i = 1`))
   else
     SUBGOAL_THEN `~(val(word_sub (word_zx(word i:int64):int32) (word 1)) =
                     0)` ASSUME_TAC THENL
      [MP_TAC(SPEC `i:num` S2N_CHE_IEQ1) THEN ANTS_TAC THENL
        [MAP_EVERY UNDISCH_TAC [`1 <= i`; `i < 256`] THEN ARITH_TAC;
         ALL_TAC] THEN
       DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
  S2N_CHE_LOOP_PREP1_TAC THEN S2N_CHE_FACTS_TAC catt THEN
  S2N_CHE_LOOP_PREP2_TAC THEN
  (* the length of the output so far *)
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CHE_BYTELIST_LENGTH o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) = `read (memory :> bytelist(odata,(i - 1) * hl)) s0`)) THEN
  ARM_STEPS_TAC S2N_CHE_EXEC (1--5) THEN
  S2N_CHE_DRIVE_TAC catt THEN
  (if last then TRY S2N_CHE_EXIT_TAC THEN S2N_CHE_LOOP_END_TAC
   else
     W(fun (asl,w) ->
       let l = mk_comb(`read PC:armstate->int64`,rand w) in
       let pcv = try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)))
                 with Failure _ -> `T` in
       if pcv = S2N_CHE_LOOP_PC then S2N_CHE_BACK_TAC
       else ALL_TAC) THEN
     S2N_CHE_LOOP_END_TAC);;

let S2N_CHE_LOOP_INTRO_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(alg:int32) = 7) /\ ~(val(alg:int32) = 8)`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(alg:int32) <= 6` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(HL:num->num)(val(alg:int32)) = hl` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `HL:num->num`)) (concl th))) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`val(osize:int32)`; `hl:num`] S2N_CHE_NR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `i + 0 = nr + 1` THEN UNDISCH_TAC `i <= nr` THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `m:num`; `pv:byte list`; `hb:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `i < 256` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`i <= nr`; `nr <= 255`] THEN ARITH_TAC;
    ALL_TAC];;

let S2N_CHE_LOOP = prove
 (S2N_CHE_LOOP_STMT,
  S2N_CHE_LOOP_INTRO_TAC THEN
  ASM_CASES_TAC `i = 1` THENL
   [ASM_CASES_TAC `i < nr` THENL
     [S2N_CHE_CASE_TAC true false; S2N_CHE_CASE_TAC true true];
    SUBGOAL_THEN `1 < i` ASSUME_TAC THENL
     [UNDISCH_TAC `1 <= i` THEN UNDISCH_TAC `~(i = 1)` THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `1 < i`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_CASES_TAC `i < nr` THENL
     [S2N_CHE_CASE_TAC false false; S2N_CHE_CASE_TAC false true]]);;

(* ------------------------------------------------------------------------- *)
(* The number of blocks: the division and the remainder of the code.         *)
(* ------------------------------------------------------------------------- *)

let S2N_CHE_DIVMOD = prove
 (`!(x:int32) d.
     ~(d = 0) /\ d < 2 EXP 32
     ==> word_udiv x (word d) = word(val x DIV d) /\
         word_sub x (word_mul (word_udiv x (word d)) (word d)) =
         word(val x MOD d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int32) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word_udiv x (word d):int32 = word(val x DIV d)`
   ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_UDIV] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    MP_TAC(SPECL [`val(x:int32)`; `d:num`] DIV_LE) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`val(x:int32)`; `d:num`] DIVISION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_MUL] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
  SUBGOAL_THEN `val x DIV d * d <= val(x:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[WORD_SUB2; ASSUME `val x DIV d * d <= val(x:int32)`] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_CHE_NBLOCKS = prove
 (`!L hl. ~(hl = 0)
          ==> (L + hl - 1) DIV hl =
              (if L MOD hl = 0 then L DIV hl else L DIV hl + 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `if L MOD hl = 0 then hl - 1 else L MOD hl - 1` THEN
  MP_TAC(SPECL [`L:num`; `hl:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_CHE_SIZES16 = prove
 (`!a. a <= 6 /\ ~(a = 0) ==> 16 <= EL a s2n_hmac_digest_sizes_gcc13_O2`,
  REWRITE_TAC[IMP_CONJ; ARITH_RULE `a <= 6 <=> a < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHE_QBOUND = prove
 (`!L hl. L < 2 EXP 32 /\ 2 <= hl ==> L DIV hl < 2 EXP 31`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_RULE `2 <= hl ==> ~(hl = 0)`] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 31 * 2` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[LE_MULT_LCANCEL] THEN
                  ASM_ARITH_TAC]);;

let S2N_CHE_NB_LIMIT = prove
 (`!L hl. ~(hl = 0)
          ==> (L <= 255 * hl <=>
               if L MOD hl = 0 then L DIV hl <= 255 else L DIV hl + 1 <= 255)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `hl:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = L DIV hl` THEN ABBREV_TAC `r = L MOD hl` THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[];
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `q * hl < 255 * hl` MP_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[LT_MULT_RCANCEL] THEN ARITH_TAC];
      SUBGOAL_THEN `(q + 1) * hl <= 255 * hl` MP_TAC THENL
       [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
      REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC]]);;

let S2N_CHE_HI255 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 255:int32`] S2N_WORD_HI_LEMMA));;

let S2N_CHE_NTHS (asl,w) =
  let hths = S2N_CHE_HLTHS (asl,w) in
  let lt = MP (ARITH_RULE `hl <= 64 ==> hl < 2 EXP 32`) (ASSUME `hl <= 64`) in
  let dm0 = MP (SPECL [`osize:int32`; `hl:num`] S2N_CHE_DIVMOD)
              (CONJ (ASSUME `~(hl = 0)`) lt) in
  let dm = CONJ (CONJUNCT1 dm0)
                (REWRITE_RULE[CONJUNCT1 dm0] (CONJUNCT2 dm0)) in
  let vbd = REWRITE_RULE[DIMINDEX_32] (ISPEC `osize:int32` VAL_BOUND) in
  let qb = MP (SPECL [`val(osize:int32)`; `hl:num`] S2N_CHE_QBOUND)
              (CONJ vbd (MP (ARITH_RULE `16 <= hl ==> 2 <= hl`)
                            (ASSUME `16 <= hl`))) in
  let mlt = CONJUNCT2(MP (SPECL [`val(osize:int32)`; `hl:num`] DIVISION)
                         (ASSUME `~(hl = 0)`)) in
  let zd = MATCH_MP S2N_CHE_ZXW (MATCH_MP (ARITH_RULE
             `!x. x < 2 EXP 31 ==> x < 2 EXP 32`) qb)
  and zd1 = MATCH_MP S2N_CHE_ZXW (MATCH_MP (ARITH_RULE
             `!x. x < 2 EXP 31 ==> x + 1 < 2 EXP 32`) qb)
  and zm = MATCH_MP S2N_CHE_ZXW (MATCH_MP (ARITH_RULE
             `!x. x < hl /\ hl <= 64 ==> x < 2 EXP 32`)
             (CONJ mlt (ASSUME `hl <= 64`))) in
  hths @ [IWORD_INT_SUB; IWORD_INT_MUL; IWORD_IVAL; WORD_ZX_ZX_32_64;
          S2N_CHE_ZXV8; S2N_CHE_ZXV32; dm; zd; zd1; zm; GSYM WORD_ADD];;

let S2N_CHE_MAIN_PREP_TAC =
  ALLOC_STACK_TAC THEN
  S2N_CHE_DROP_TAC (fun t ->
    S2N_CHE_IS_REGION `word_sub stackpointer (word sk):int64,sk` t ||
    S2N_CHE_IS_REGION
      `word_sub (word_add stackpointer (word 400)) (word sk):int64,sk` t) THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 400):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `400`; `334`] S2N_CHE_NONZERO) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; DISCH_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
  ENSURES_PRESERVED_TAC "x27_init" `X27` THEN
  ENSURES_PRESERVED_TAC "x28_init" `X28` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `alg:int32` `x1:int64` THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 S2N_CHE_INTRO) o
    check (fun th -> match strip_comb(concl th) with
             (Const("s2n_hmac_ctxs_gcc13_O2",_),_) -> true | _ -> false)) THEN
  ABBREV_TAC `hb0 = read (memory :> bytes(st:int64,432)) s0` THEN
  DISCH_TAC;;

let S2N_CHE_MAIN_RUN_TAC =
  let ex = S2N_CHE_EXEC in
  let len = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let ds = S2N_SUBROUTINE_SIM_TAC (len, ex,
    S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_CHE_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_hmac_digest_size_fn",
    (fun k -> S2N_CHE_WREG_TAC `W0` k `word_zx(x1:int64):int32` [] THEN
              ds [`word_zx(x1:int64):int32`; `read X1 s`; `pc:num`;
                  `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`] k)],
   [layout "s2n_custom_hkdf_expand_loop1"]);;

(* At the loop header: X27 as the number nr of blocks, and the loop lemma    *)
(* as a big step                                                             *)

let S2N_CHE_USE_LOOP_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let k = int_of_string(let n = fst(dest_var s) in
                          String.sub n 1 (String.length n - 1)) in
    let nths = S2N_CHE_NTHS (asl,w) in
    let nb = MP (SPECL [`val(osize:int32)`; `hl:num`] S2N_CHE_NBLOCKS)
                (ASSUME `~(hl = 0)`) in
    let x27 = mk_comb(`read X27:armstate->int64`,s) in
    let old = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = x27) asl) in
    let goal = mk_eq(x27,`word nr:int64`) in
    let th = TAC_PROOF((asl,goal),
      REWRITE_TAC[old] THEN REWRITE_TAC nths THEN REWRITE_TAC nths THEN
      AP_TERM_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(val(osize:int32) + hl - 1) DIV hl = nr`)) THEN
      REWRITE_TAC[nb] THEN ASM_REWRITE_TAC[]) in
    FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl old)) THEN
    ASSUME_TAC th THEN
    MP_TAC(SPECL
     [`st:int64`; `word_zx(x1:int64):int32`; `prk:int64`; `info:int64`;
      `out:int64`; `pdata:int64`; `psize:int32`; `pb:byte list`;
      `idata:int64`; `isize:int32`; `ib:byte list`; `odata:int64`;
      `osize:int32`; `ictx:int64`; `ikctx:int64`; `octx:int64`;
      `okctx:int64`; `mds:num->int64`; `H:num->byte list->byte list`;
      `HL:num->num`; `m:num`; `pc:num`; `stackpointer:int64`; `tga:int64`;
      `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
      `xff:int64`; `cpf:int64`; `mmf:int64`; `sk:num`; `ka:int64`; `kl:num`;
      `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`; `hl:num`; `nr:num`;
      `x19_init:int64`; `x20_init:int64`; `x21_init:int64`;
      `x22_init:int64`; `x23_init:int64`; `x24_init:int64`;
      `x25_init:int64`; `x26_init:int64`; `x27_init:int64`;
      `x28_init:int64`; `x29_init:int64`; `returnaddress:int64`]
     S2N_CHE_LOOP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST
       [UNDISCH_TAC `~(hl = 0)` THEN ARITH_TAC;
        UNDISCH_TAC `~(255 * hl < val(osize:int32))` THEN ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`nr:num`; `1`; `m:num`;
      mk_comb(`read (memory :> bytelist(word_add stackpointer (word 336),
                hl)):armstate->byte list`,s);
      `hb0:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[S2N_HMAC_FRAME_REFL; ARITH] THEN
      MP_TAC(SPECL [`val(osize:int32)`; `hl:num`] S2N_CHE_NR) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [UNDISCH_TAC `~(hl = 0)` THEN ARITH_TAC;
                        UNDISCH_TAC `~(255 * hl < val(osize:int32))` THEN
                        ARITH_TAC];
        ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[ARITH; MULT_CLAUSES; S2N_CHE_T0] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC S2N_CHE_EXEC ("s"^string_of_int(k+1)));;

let S2N_CHE_LE_MOD0 = prove
 (`!L hl. ~(hl = 0) /\ L MOD hl = 0 ==> (hl <= L <=> ~(L = 0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`L:num`; `hl:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(L DIV hl = 0)` MP_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `L = L DIV hl * hl + 0` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    DISCH_TAC THEN
    MP_TAC(SPECL [`1`; `L DIV hl`; `hl:num`] LE_MULT_RCANCEL) THEN
    ASM_ARITH_TAC]);;

(* The branches of the main path: the length of the digests, the remainder,  *)
(* the test L < hl and the limits on the number of blocks                    *)

let S2N_CHE_MAIN_BRANCH_TAC =
  W(fun (asl,w) ->
    let nths = S2N_CHE_NTHS (asl,w) in
    let has t = exists (fun (_,th) -> concl th = t) asl in
    let modz = has `val(osize:int32) MOD hl = 0` in
    let extra =
      (if modz then
         [MATCH_MP S2N_CHE_LE_MOD0
            (CONJ (ASSUME `~(hl = 0)`)
                  (ASSUME `val(osize:int32) MOD hl = 0`))]
       else []) @
      (if has `val(osize:int32) = 0` then
         [MP (ARITH_RULE `~(hl = 0) ==> (hl <= 0 <=> F)`)
             (ASSUME `~(hl = 0)`)]
       else []) in
    let lim =
      try
        let t = if modz then `255 < val(osize:int32) DIV hl`
                else `255 < val(osize:int32) DIV hl + 1` in
        let bigl = has `val(osize:int32) = 0 \/ 255 * hl < val osize` in
        let g = if bigl then t else mk_neg t in
        [TAC_PROOF((asl,g),
          (if modz then ALL_TAC else
           SUBGOAL_THEN `~(val(osize:int32) = 0)` ASSUME_TAC THENL
            [DISCH_TAC THEN
             FIRST_X_ASSUM(MP_TAC o check (fun th ->
               concl th = `~(val(osize:int32) MOD hl = 0)`)) THEN
             ASM_REWRITE_TAC[MOD_0]; ALL_TAC]) THEN
          MP_TAC(SPECL [`val(osize:int32)`; `hl:num`] S2N_CHE_NB_LIMIT) THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            can (find_term ((=) `255 * hl`)) (concl th) &&
            not(can (find_term ((=) `memory`)) (concl th))))) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC)]
      with Failure _ -> [] in
    FIRST
     [S2N_CHE_RES_TAC ([S2N_CHE_ZXV8; S2N_CHE_ZXV32; ASSUME `~(hl = 0)`] @
                       S2N_CHE_HLTHS (asl,w));
      S2N_CHE_RES_TAC (nths @ [VAL_WORD_0]);
      S2N_CHE_RES_TAC (nths @ [DIV_0; MOD_0; WORD_MUL_0; WORD_SUB_0]);
      S2N_CHE_RES_TAC (nths @ [NOCARRY_WORD_SUB] @ extra);
      S2N_CHE_RES_TAC (nths @ [S2N_CHE_HI255] @ lim)]);;

let S2N_CHE_MAIN_DRIVE_TAC =
  let rec drive n g =
    if S2N_CHE_PC_COND g then
      if n = 0 then failwith "S2N_CHE_MAIN_DRIVE_TAC: unresolved branch"
      else (S2N_CHE_MAIN_BRANCH_TAC THEN S2N_CHE_MAIN_RUN_TAC THEN
            drive (n - 1)) g
    else ALL_TAC g in
  S2N_CHE_MAIN_RUN_TAC THEN drive 6;;

let S2N_CHE_MAIN_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[tls_hkdf_expand; s2n_che_ts] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM;
              UNWIND_THM1; UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_CHE_FRAME_TAC; S2N_CHE_STATE_GOAL_TAC; S2N_CHE_FRAME_POST_TAC;
         CONV_TAC WORD_RULE];;

let S2N_CHE_MAIN_PATH_TAC =
  S2N_CHE_MAIN_PREP_TAC THEN S2N_CHE_MAIN_DRIVE_TAC THEN
  W(fun (asl,w) ->
    let l = mk_comb(`read PC:armstate->int64`,rand w) in
    let pcv = try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                 lhand(concl th) = l) asl)))
              with Failure _ -> `T` in
    if pcv = S2N_CHE_LOOP_PC then S2N_CHE_USE_LOOP_TAC
    else ALL_TAC) THEN
  S2N_CHE_MAIN_END_TAC;;

let S2N_CUSTOM_HKDF_EXPAND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CUSTOM_HKDF_EXPAND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `alg:int32`; `prk:int64`; `info:int64`; `out:int64`;
    `pdata:int64`; `psize:int32`; `pb:byte list`; `idata:int64`;
    `isize:int32`; `ib:byte list`; `odata:int64`; `osize:int32`;
    `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 400 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `dif:int64`; `mdf:int64`;
    `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
    `mmf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  (* An algorithm above 8: the error of s2n_hmac_digest_size *)
  ASM_CASES_TAC `8 < val(alg:int32)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CHE_MAIN_PATH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(alg:int32) <= 6` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(8 < val(alg:int32))`; `~(val(alg:int32) = 7)`;
                           `~(val(alg:int32) = 8)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_CHE_SIZES) THEN
  ABBREV_TAC `hl = EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2` THEN
  (* The algorithm 0: no hash, the error S2N_ERR_SAFETY *)
  ASM_CASES_TAC `val(alg:int32) = 0` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `hl = 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    S2N_CHE_MAIN_PATH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && can (find_term ((=) `HL:num->num`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(hl = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `val(alg:int32)` S2N_CHE_SIZES16) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `nr = (val(osize:int32) + hl - 1) DIV hl` THEN
  (* The output length 0 or above 255 hl, and the loop *)
  ASM_CASES_TAC `val(osize:int32) = 0 \/ 255 * hl < val(osize:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `val(osize:int32) MOD hl = 0` THENL
     [ASM_CASES_TAC `val(osize:int32) = 0` THEN S2N_CHE_MAIN_PATH_TAC;
      S2N_CHE_MAIN_PATH_TAC];
    RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
      concl th = `~(val(osize:int32) = 0) /\ ~(255 * hl < val osize)`)) THEN
    ASM_CASES_TAC `val(osize:int32) MOD hl = 0` THEN
    S2N_CHE_MAIN_PATH_TAC]);;
