(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_RFV_TAIL (statement S2N_RFV_TAIL_STMT of                     *)
(* s2n_read_full_record_parts_spec.ml): the tail of s2n_read_full_record,    *)
(* from the test of the flag isSSLv2 (at s2n_read_full_record + 513888, with *)
(* the flag 0 and the 5 bytes of the header in header_in) to the return or   *)
(* to the stop before the error blinding of a failed record parse (at +      *)
(* 514296). The code asks s2n_early_data_is_trial_decryption_allowed         *)
(* whether the record may be a trial decryption of early data, calls         *)
(* s2n_record_parse, and on its failure reports S2N_ERR_EARLY_DATA_TRIAL_    *)
(* DECRYPT (if the trial decryption is allowed) or stops; on its success it  *)
(* calls the error blinding with its guard cleared (which returns at once)   *)
(* and, for a TLS 1.3 record of type application_data, takes the real        *)
(* content type from the end of the plaintext with                           *)
(* s2n_tls13_parse_record_type.                                              *)
(*                                                                           *)
(* The statement is that of S2N_RFC_TAIL (s2n_read_full_record_codes_proof.  *)
(* ml) with the byte of the flag record_version_recorded (at conn + 3586) in *)
(* the precondition and more clauses in the postcondition, on every outcome: *)
(* the bits 1 to 7 of that byte are kept, the blob of in is still the view   *)
(* (pd, len), the flags byte of in is 0 or 4, the region of AWS-LC is framed *)
(* (s2n_hmac_frame or aead_frame), the pointers client and server are kept,  *)
(* and at the stop the code of the error is not ignored by the blinding. The *)
(* proof is that of S2N_RFC_TAIL, with the lemmas and tactics of that file   *)
(* that it uses copied here with the prefix S2N_RFW_ in place of S2N_RFC_,   *)
(* and the variant s2n_record_parse_vb of the record parse                   *)
(* (s2n_record_parse_vb_spec.ml) through a corollary of its theorem          *)
(* (S2N_RFW_PARSE): the outcome of the statement of the codes file with the  *)
(* failing code not ignored by the blinding, and the clauses of the variant  *)
(* (the version bytes, the tainted flag of in, the frame of AWS-LC).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemmas and tactics copied from s2n_read_full_record_codes_proof.ml, with  *)
(* the prefix S2N_RFW_ in place of S2N_RFC_.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_read_full_record"; "s2n_stuffer_rewind_read";
                         "s2n_connection_apply_error_blinding";
                         "plt_tls_get_addr"];;

let S2N_RFW_USHR_ISHR = prove
 (`!e:int32. word_ushr e 26 = word 3 ==> word_ishr e 26 = word 3`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_RFW_NOT_IGNORED_NB = prove
 (`!e. ~s2n_blinding_ignored_gcc13_O2 e ==> ~s2n_rfc_blocked_type e`,
  GEN_TAC THEN REWRITE_TAC[s2n_blinding_ignored_gcc13_O2;
                           s2n_rfc_blocked_type] THEN
  MATCH_MP_TAC(TAUT `(a ==> b) ==> ~b ==> ~a`) THEN
  DISCH_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_RFW_USHR_ISHR THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD; DIMINDEX_32] THEN
  FIRST_X_ASSUM(MP_TAC) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_RFW_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFW_VAL5 = prove
 (`val(word 5:int32) = 5`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The test of a byte (loaded with ldrb) against a constant *)

let S2N_RFW_BYTE_EQ = prove
 (`!x:byte n.
     n < 256
     ==> (val(word_sub (word_zx(word_zx(word_zx x:int32):int64):int32)
                       (word n):int32) = 0 <=> x = word n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 32 = val x /\
                val(x:byte) MOD 2 EXP 64 = val x /\
                n MOD 2 EXP 32 = n /\ n MOD 2 EXP 8 = n`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFW_BYTE_EQ_34 =
  GEN `x:byte` (MP (SPECL [`x:byte`; `34`] S2N_RFW_BYTE_EQ)
                   (ARITH_RULE `34 < 256`))
and S2N_RFW_BYTE_EQ_23 =
  GEN `x:byte` (MP (SPECL [`x:byte`; `23`] S2N_RFW_BYTE_EQ)
                   (ARITH_RULE `23 < 256`));;

(* Subregions of a region and a pointer into a blob *)

let S2N_RFW_NONOVERLAPPING_SUB = prove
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

let S2N_RFW_LENGTH_BYTELIST = prove
 (`!(a:int64) n s. LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the weakening of a postcondition, the fields of the peer in the   *)
(* crypto parameters p (regions inside p), and the keyed MAC state, which    *)
(* depends only on its 432 bytes (as in s2n_record_parse_proof.ml): it is    *)
(* carried through the code frozen, as a fact about any state with those     *)
(* bytes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_POST_MONO = prove
 (`!(step:A->A->bool) (P:A->bool) (C:A->A->bool) (Q:A->bool) (Q':A->bool).
     (!x. Q x ==> Q' x) ==> ensures step P Q C ==> ensures step P Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

let S2N_RFW_PEER_SUB = prove
 (`!mode (p:int64) a b n (x:int64) k.
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     nonoverlapping (p,s2n_crypto_parameters_size) (x,k)
     ==> nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n) (x,k) /\
         nonoverlapping (x,k) (s2n_record_parse_peer_gcc13_O2 mode p a b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  MATCH_MP_TAC S2N_RFW_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `s2n_crypto_parameters_size:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RFW_PEER_ADD = prove
 (`!mode (p:int64) a b c.
     word_add (s2n_record_parse_peer_gcc13_O2 mode p a b) (word c) =
     s2n_record_parse_peer_gcc13_O2 mode p (a + c) (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let S2N_RFW_SUBREAD = prove
 (`!(a:int64) n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add a (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add a (word k),l)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_RFW_SUBREADS = prove
 (`!(a:int64) n k s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s'
     ==> (k + 8 <= n
          ==> read (memory :> bytes64(word_add a (word k))) s =
              read (memory :> bytes64(word_add a (word k))) s') /\
         (k + 4 <= n
          ==> read (memory :> bytes32(word_add a (word k))) s =
              read (memory :> bytes32(word_add a (word k))) s') /\
         (k + 2 <= n
          ==> read (memory :> bytes16(word_add a (word k))) s =
              read (memory :> bytes16(word_add a (word k))) s') /\
         (k + 1 <= n
          ==> read (memory :> bytes8(word_add a (word k))) s =
              read (memory :> bytes8(word_add a (word k))) s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC S2N_RFW_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RFW_KEYED_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st,432)) s'
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_hash_state_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  W(fun (asl,w) ->
    let sv = `s:armstate` in
    let reads = setify(find_terms (fun t ->
      match t with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const(c,_),_))),s) ->
          s = sv && mem c ["bytes8";"bytes16";"bytes32";"bytes64"]
      | _ -> false) w) in
    let eqth = hd(map snd asl) in
    let one t =
      let comp = rand(rand(rator t)) in
      let c = fst(dest_const(rator comp)) and a = rand comp in
      let st,k = match a with
          Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),n)) ->
            b, dest_small_numeral n
        | _ -> a, 0 in
      let th = SPECL [st; `432`; mk_small_numeral k; sv; `s':armstate`]
                 S2N_RFW_SUBREADS in
      let th1 = MP th eqth in
      let idx = assoc c ["bytes64",0; "bytes32",1; "bytes16",2; "bytes8",3] in
      let th2 = el idx (CONJUNCTS th1) in
      let th3 = MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2)))) in
      if k = 0 then REWRITE_RULE[WORD_ADD_0] th3 else th3 in
    REWRITE_TAC(map one reads)));;

(* The keyed state of the null cipher's MAC under a condition P (that c is  *)
(* s2n_null_cipher), frozen on the 432 bytes at mac                         *)

let S2N_RFW_KEYED_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m mac ictx ikctx octx okctx key P s0.
     (P ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m mac ictx ikctx octx okctx
              0 key s0)
     ==> (P ==> !s. read (memory :> bytes(mac,432)) s =
                    read (memory :> bytes(mac,432)) s0
                    ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m mac ictx ikctx
                          octx okctx 0 key s)`,
  MESON_TAC[S2N_RFW_KEYED_FRAME]);;

let S2N_RFW_LENGTH_READ_BYTELIST = prove
 (`!(a:int64) n (M:int64->byte). LENGTH(read (bytelist(a,n)) M) = n`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; through; read;
              LENGTH_BYTELIST_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_apply_error_blinding(guard) for a guard that holds NULL    *)
(* (the guard of s2n_read_full_record after a success): it returns 0. It     *)
(* uses 80 bytes of stack.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_BLIND0 = prove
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
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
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

let S2N_RFW_PRT =
  let th = SPEC_ALL
    S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = INST [`word 0:int32`,`rc:int32`] th in
  GENL [`stuffer:int64`; `rt:int64`; `bdata:int64`; `bsize:int32`;
        `wc:int32`; `l:byte list`; `pc:num`; `returnaddress:int64`;
        `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[VAL_WORD_0; SUB_0; LE_0] th');;

let S2N_RFW_VAL_ZX16 = prove
 (`!len:int16. val(word_zx len:int32) = val len`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the calls: S2N_RFW_AT t k is t at the state sk; S2N_RFW_SIM   *)
(* calls an image function by its theorem, S2N_RFW_NSIM by its theorem with  *)
(* the arguments named by the theorem's variables; S2N_RFW_COND_TAC splits  *)
(* on the condition of a conditional assumption left by a callee.            *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_RFW_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, th);;

let S2N_RFW_NSIM th alist k =
  let vs = fst(strip_forall(concl th)) in
  let args = map (fun v ->
    try assoc (fst(dest_var v)) alist
    with Failure _ -> v) vs in
  S2N_RFW_SIM th args k;;

let S2N_RFW_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) then
      let p,_ = dest_cond(concl th) in
      ASM_CASES_TAC p THENL
       [MP_TAC(REWRITE_RULE[ASSUME p] th);
        MP_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)] THEN
      STRIP_TAC
    else failwith "S2N_RFC_COND_TAC");;

(* ------------------------------------------------------------------------- *)
(* S2N_RFW_RUN_TAC stops: S2N_RUN_TAC of common.ml, stopping also at the     *)
(* offsets in stops (the calls of the error blinding, which the entry does). *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RFC_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_RFC_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RFC_RUN_TAC: no decoding" in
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
                           failwith "S2N_RFC_RUN_TAC: TLS variable")
              | None -> failwith "S2N_RFC_RUN_TAC: TLS variable" in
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
(* disjoint from each region that p is disjoint from: S2N_RFW_PEER_FACTS_TAC *)
(* adds those facts for the nonoverlapping assumptions about p.              *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_PEER_FACTS_TAC =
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
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RFW_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      MAP_EVERY (fun rth ->
        let r = rand(concl rth) in
        let th = SPECL [mode; `p:int64`; a; b; n; fst(dest_pair r);
                        snd(dest_pair r)] S2N_RFW_PEER_SUB in
        let th1 = REWRITE_RULE[eqth] th in
        let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth)) in
        STRIP_ASSUME_TAC th2) regths in
    MAP_EVERY one fields);;

(* ------------------------------------------------------------------------- *)
(* The tail, from the test of isSSLv2 (at 513888, with the record type t     *)
(* stored at rt, isSSLv2 0, header_in holding the header with read cursor 0  *)
(* and in the view (pd, len) of the fragment ct, with no flags):             *)
(* s2n_early_data_is_trial_decryption_allowed, s2n_record_parse, and on its  *)
(* failure the error report (S2N_ERR_EARLY_DATA_TRIAL_DECRYPT if trial       *)
(* decryption is allowed), or the stop before the error blinding at 514296;  *)
(* on its success, the error blinding with the guard cleared and, for TLS    *)
(* 1.3 application data, s2n_tls13_parse_record_type. The registers saved by *)
(* the code are in the frame at stackpointer - 96, and X22 holds the address *)
(* of the guard of the error blinding (at stackpointer - 8). The MAC state   *)
(* of the null cipher is given frozen on the 432 bytes fz at mac.            *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_TRIAL_TM =
 `(eds:int32) = word 4 /\ (t:byte) = word TLS_APPLICATION_DATA /\
  (mode:int32) = word S2N_SERVER /\
  ~(s2n_conn_message_type_gcc13_O2 (sm:int32) (hs12:num)
     (val(htype:int32)) (val(mn:int32)) = APPLICATION_DATA)`;;

let S2N_RFW_EDTA =
 S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* Addresses in a region disjoint from (word 0,1) are not NULL *)

let S2N_RFW_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The guard of the error blinding, at stackpointer - 8, is not NULL *)

let S2N_RFW_GUARD_NONZERO_TAC =
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 96)) (word 88):int64 = word 0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_sub stackpointer (word 4624):int64`; `4624`;
                  `4616`] S2N_RFW_NONZERO) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    REWRITE_TAC[WORD_RULE
     `word_add (word_sub x (word 4624)) (word 4616):int64 =
      word_add (word_sub x (word 96)) (word 88)`];
    ALL_TAC];;

(* The keyed MAC state: thawed from its frozen form at the current state,  *)
(* and frozen after s2n_record_parse (the old frozen form removed)          *)

let s2n_rfw_is_frozen tm =
  is_imp tm && is_forall(rand tm) &&
  can (find_term ((=) `s2n_hmac_keyed_gcc13_O2`)) tm;;

let S2N_RFW_THAW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    match filter (fun (_,th) -> s2n_rfw_is_frozen(concl th)) asl with
      [] -> ALL_TAC
    | (_,fzth)::_ ->
        let bv,bod = dest_forall(rand(concl fzth)) in
        let req' = vsubst [s,bv] (lhand bod) in
        match filter (fun (_,th) -> concl th = req') asl with
          [] -> ALL_TAC
        | (_,rth)::_ ->
            let th = DISCH (lhand(concl fzth))
                       (MP (SPEC s (UNDISCH fzth)) rth) in
            ASSUME_TAC th);;

let S2N_RFW_FREEZE_TAC name =
  W(fun (asl,w) ->
    let s = rand w in
    let kth = snd(find (fun (_,th) ->
      let c = concl th in
      is_imp c && not(is_forall(rand c)) &&
      (match strip_comb(rand c) with
         (Const("s2n_hmac_keyed_gcc13_O2",_),args) -> last args = s
       | _ -> false)) asl) in
    let fth = MATCH_MP S2N_RFW_KEYED_FROZEN kth in
    let v = mk_var(name,`:num`) in
    let reg = vsubst [s,`s:armstate`]
                `read (memory :> bytes(mac:int64,432)) (s:armstate)` in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in
      is_imp c && can (find_term ((=) `s2n_hmac_keyed_gcc13_O2`)) c))) THEN
    ASSUME_TAC fth THEN ABBREV_TAC(mk_eq(v,reg)));;

(* The witnesses of tls_unpad 0 (REVERSE pt) and of the plaintext and the  *)
(* crypto state from the assumptions                                       *)

let S2N_RFW_UNPAD_EXISTS_TAC =
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    match l with
      Comb(Comb(Const("tls_unpad",_),_),_) when is_comb r &&
        fst(dest_const(rator r)) = "SOME" ->
        let c,tn = dest_pair(rand r) in
        let ty,np = dest_pair tn in
        MAP_EVERY EXISTS_TAC [c; ty; np]
    | _ -> failwith "S2N_RFC_UNPAD_EXISTS_TAC");;

let S2N_RFW_OPEN_EXISTS_TAC =
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("s2n_read_full_record_open_gcc13_O2",_),args) ->
        let n = length args in
        EXISTS_TAC (el (n - 1) args) THEN EXISTS_TAC (el (n - 2) args)
    | _ -> failwith "S2N_RFC_OPEN_EXISTS_TAC");;

(* At the end: the disjunct of the return or of the stop at 514296, by the  *)
(* PC of the final state                                                    *)

let S2N_RFW_EXIT_TAC =
  let stops = [`word(pc + 514296):int64`; `word(pc + 514280):int64`;
               `word_add (word pc) (word 514296):int64`;
               `word_add (word pc) (word 514280):int64`] in
  W(fun (asl,w) ->
    if not(is_disj w) ||
       not(exists (fun t -> can (find_term ((=) t)) (rand w)) stops)
    then ALL_TAC else
    if exists (fun (_,th) ->
         let c = concl th in
         is_eq c && mem (rand c) stops &&
         (match lhand c with
            Comb(Comb(Const("read",_),Const("PC",_)),_) -> true
          | _ -> false)) asl
    then DISJ2_TAC else DISJ1_TAC);;

(* ------------------------------------------------------------------------- *)
(* The failing codes of s2n_record_parse are not ignored by the error        *)
(* blinding: s2n_blinding_ignored_gcc13_O2 holds of the codes whose type     *)
(* (the code shifted right by 26 bits) is S2N_ERR_T_OK or S2N_ERR_T_BLOCKED. *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_NI_CODES = prove
 (`~s2n_blinding_ignored_gcc13_O2 (word S2N_ERR_ENCRYPT) /\
   ~s2n_blinding_ignored_gcc13_O2 (word S2N_ERR_DECRYPT) /\
   ~s2n_blinding_ignored_gcc13_O2 (word S2N_ERR_BAD_MESSAGE) /\
   ~s2n_blinding_ignored_gcc13_O2 (word S2N_ERR_RECORD_LIMIT) /\
   ~s2n_blinding_ignored_gcc13_O2 (word S2N_ERR_SAFETY) /\
   ~s2n_blinding_ignored_gcc13_O2 (word S2N_ERR_INTEGER_OVERFLOW)`,
  REWRITE_TAC[s2n_blinding_ignored_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_RFW_PARSE_FAIL_TAC =
  FIRST [STRIP_TAC THEN ASM_REWRITE_TAC[S2N_RFW_NI_CODES] THEN NO_TAC;
         MESON_TAC[S2N_RFW_NI_CODES]];;

(* ------------------------------------------------------------------------- *)
(* The corollary of the variant of s2n_record_parse: the outcome of the      *)
(* statement of the codes file (the failures merged, the success stated with *)
(* the plaintext), with the failing code not ignored by the blinding, and    *)
(* the clauses of the variant.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_PARSE_POST =
  subst [`s2n_blinding_ignored_gcc13_O2`,`s2n_rfc_blocked_type`]
    S2N_RFV_PARSE_POST;;

let () = if S2N_RFW_PARSE_POST = S2N_RFV_PARSE_POST
         then failwith "S2N_RFW_PARSE_POST";;

let S2N_RFW_PARSE_STMT =
  let vs,bod =
    strip_forall S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let hyp,ens = dest_imp bod in
  let f,args = strip_comb ens in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; S2N_RFW_PARSE_POST;
                             el 3 args]) in
  list_mk_forall(vs,mk_imp(hyp,ens'));;

let () = if frees S2N_RFW_PARSE_STMT <> [] then failwith "S2N_RFW_PARSE_STMT";;

let S2N_RFW_MONO_MID = GEN_ALL(TAUT
 `(r ==> q)
  ==> ((a1 /\ a2 /\ a3 /\ a4 /\ r) /\ e
       ==> (a1 /\ a2 /\ a3 /\ a4 /\ q) /\ e)`);;

let S2N_RFW_PARSE = prove
 (S2N_RFW_PARSE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (SPEC_ALL S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) THEN
  MATCH_MP_TAC S2N_RFW_POST_MONO THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RFW_MONO_MID THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_record_parse_result_gcc13_O2")) (concl th)))
  THEN
  REWRITE_TAC[s2n_record_parse_result_gcc13_O2;
              s2n_record_parse_stream_result_gcc13_O2;
              s2n_record_parse_aead_result_gcc13_O2;
              s2n_read_full_record_open_gcc13_O2] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_CASES_TAC `c = word(pc + data_s2n_null_cipher):int64` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `t:byte = word 23` THEN ASM_REWRITE_TAC[] THENL
     [S2N_RFW_PARSE_FAIL_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `tls_num(seq:byte list) + 1 < 2 EXP 64` THEN
    ASM_REWRITE_TAC[] THENL [ALL_TAC; S2N_RFW_PARSE_FAIL_TAC] THEN
    ASM_CASES_TAC `17535 < val(len:int16)` THEN ASM_REWRITE_TAC[] THENL
     [S2N_RFW_PARSE_FAIL_TAC; ALL_TAC] THEN
    STRIP_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`ct:byte list`; `m':num`] THEN
    SUBGOAL_THEN `LENGTH(ct:byte list) = val(len:int16)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `ct:byte list` &&
           can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "bytelist")) (lhand(concl th))
        then SUBST1_TAC(SYM th) else failwith "") THEN
      REWRITE_TAC[S2N_RFW_LENGTH_BYTELIST];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `s2n_hmac_keyed_gcc13_O2`)) (concl th))) THEN
    REFL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `apv:byte = word 34 /\ ~(t:byte = word 23)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_RFW_PARSE_FAIL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(len:int16) < 16` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RFW_PARSE_FAIL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `~(t:byte = word 23) \/ ~(v:int16 = word 0x303)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_RFW_PARSE_FAIL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `0x4100 < val(len:int16)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RFW_PARSE_FAIL_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_RFW_NI_CODES] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_CASES_TAC `tls_num(seq:byte list) + 1 < 2 EXP 64` THEN
  ASM_REWRITE_TAC[S2N_RFW_NI_CODES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_RFW_NI_CODES] THEN
  DISJ2_TAC THEN
  EXISTS_TAC `read (memory :> bytelist(idata:int64,val(len:int16) - 16)) s`
  THEN EXISTS_TAC `m':num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM; NOT_LT]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_RFW_LENGTH_READ_BYTELIST] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the clauses of the variant: the flags byte of the tainted      *)
(* flag as an unsplittable fact, the bits of a byte with its bit 0 set, and  *)
(* the stack pointers of the return and of the stop at 514296.               *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_OR04 = prove
 (`word_or (word 0:byte) (word 4) = word 4`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_RFW_DISJ_ND = GEN_ALL(TAUT
 `((x:byte) = a \/ x = b) <=> ~(~(x = a) /\ ~(x = b))`);;

let S2N_RFW_BITS_OR1 = prove
 (`!(x:byte) i. 1 <= i /\ i < 8 ==> (bit i (word_or x (word 1)) <=> bit i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let S2N_RFW_SP96 = prove
 (`!sp:int64.
     ~(word_add (word_sub sp (word 96)) (word 96) = word_sub sp (word 96))`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y:int64 = x`] THEN
  DISCH_THEN(fun th ->
    MP_TAC(WORD_RULE
      `word 96:int64 = word_sub sp (word_sub sp (word 96))`) THEN
    REWRITE_TAC[SYM th; WORD_SUB_REFL] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]));;

let S2N_RFW_PARSE0 =
  let th = SPEC_ALL S2N_RFW_PARSE in
  let th' = INST [`word_add conn (word 1624):int64`,`hdata:int64`;
                  `word 5:int32`,`hsize:int32`; `word 0:int32`,`hrc:int32`;
                  `word 5:int32`,`hwc:int32`;
                  `word_zx(len:int16):int32`,`isize:int32`;
                  `word_zx(len:int16):int32`,`iwc:int32`;
                  `word 0:byte`,`ifl:byte`] th in
  let th'' = REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; S2N_RFW_VAL5;
                          S2N_RFW_VAL_ZX16; LT_REFL; LE_REFL; LE_0;
                          WORD_OR_0; S2N_RFW_OR04; S2N_RFW_DISJ_ND] th' in
  let vs = frees(concl th'') in
  let order = fst(strip_forall S2N_RFW_PARSE_STMT) in
  let vs' = filter (fun v -> mem v vs) order in
  GENL vs' th'';;

(* ------------------------------------------------------------------------- *)
(* The run of the tail, as in the statement of the codes file, with the      *)
(* byte of the flag record_version_recorded rvb in the precondition and the  *)
(* corollary of the variant of s2n_record_parse.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_RFW_TAIL_RUN_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RFW_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_early_data_is_trial_decryption_allowed",
    (fun k ->
       SUBGOAL_THEN
        (S2N_RFW_AT `read (W1 :> bottom_16 :> bottom_8) s = (t:byte)` (k-1))
       ASSUME_TAC THENL
        [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                     READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                     READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
       S2N_RFW_SIM S2N_RFW_EDTA
        [`conn:int64`; `t:byte`; `eds:int32`; `mode:int32`; `sm:int32`;
         `htype:int32`; `mn:int32`; `hs12:num`; `pc:num`; `read X30 s`;
         `read SP s`] k);
    layout "s2n_record_parse",
    (fun k ->
       S2N_RFW_THAW_TAC THEN
       S2N_RFW_NSIM S2N_RFW_PARSE0
        ["rvr",`rvb:byte`;
         "lrv",`read (memory :> bytes8(word_add conn (word 3585))) s`;
         "hfl",`cfl:int32`; "idata",`pd:int64`; "m",`am:num`;
         "returnaddress",`read X30 s`; "stackpointer",`read SP s`] k THEN
       TRY(S2N_RFW_FREEZE_TAC "fz'"));
    layout "s2n_connection_apply_error_blinding",
    (fun k ->
       S2N_RFW_SIM S2N_RFW_BLIND0
        [`word_add (word_sub (stackpointer:int64) (word 96)) (word 88)`;
         `pc:num`; `read X30 s`; `read SP s`] k);
    layout "s2n_tls13_parse_record_type",
    (fun k ->
       SUBGOAL_THEN `val(word(LENGTH(pt:byte list)):int32) = LENGTH pt`
       ASSUME_TAC THENL
        [MATCH_MP_TAC S2N_RFW_VAL_WORD32 THEN
         MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN
         REWRITE_TAC[DIMINDEX_16] THEN
         UNDISCH_TAC `LENGTH(pt:byte list) <= val(len:int16)` THEN ARITH_TAC;
         ALL_TAC] THEN
       ASSUME_TAC(SPEC `len:int16` S2N_RFW_VAL_ZX16) THEN
       ASM_CASES_TAC `16401 < LENGTH(pt:byte list)` THEN
       S2N_RFW_SIM S2N_RFW_PRT
        [`word_add (conn:int64) (word 1712)`; `rt:int64`; `pd:int64`;
         `word_zx(len:int16):int32`; `word(LENGTH(pt:byte list)):int32`;
         `pt:byte list`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
         `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
         `ev:num`] k THEN
       REPEAT S2N_RFW_COND_TAC)])
   [514296];;

let S2N_RFW_TTEST_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pcth = snd(find (fun (_,th) -> is_eq(concl th) &&
                         lhand(concl th) = pct) asl) in
    if is_cond(rand(concl pcth)) &&
       can (find_term ((=) `word 23:int32`)) (rand(concl pcth))
    then ASM_CASES_TAC `t:byte = word 23` THEN
         S2N_PC_TAC[S2N_RFW_BYTE_EQ_23] THEN S2N_RFW_TAIL_RUN_TAC
    else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the final state of the statement of the codes file     *)
(* and the clauses of the variant.                                           *)
(* ------------------------------------------------------------------------- *)

(* The facts that the blinding does not ignore the code of an error give    *)
(* the facts that it is not of the blocked type (the statement of the codes  *)
(* file has the latter at the stop)                                          *)

let S2N_RFW_NB_FACT_TAC =
  W(fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if is_neg c && is_comb(rand c) && is_const(rator(rand c)) &&
         fst(dest_const(rator(rand c))) = "s2n_blinding_ignored_gcc13_O2"
      then ASSUME_TAC(MP (SPEC (rand(rand c)) S2N_RFW_NOT_IGNORED_NB) th)
      else ALL_TAC) asl);;

(* An equation of two variables that are the contents of one region *)

let S2N_RFW_EQ_VIA_READ_TAC =
  W(fun (asl,w) ->
    if not(is_eq w) then failwith "S2N_RFW_EQ_VIA_READ_TAC" else
    let a = lhand w and b = rand w in
    let eqs = filter (fun th -> is_eq(concl th)) (map snd asl) in
    let tha = filter (fun th -> rand(concl th) = a) eqs
    and thb = filter (fun th -> rand(concl th) = b) eqs in
    let th1,th2 = find (fun (x,y) -> lhand(concl x) = lhand(concl y))
                       (allpairs (fun x y -> (x,y)) tha thb) in
    ACCEPT_TAC(TRANS (SYM th1) th2));;

let S2N_RFW_NEW_TAC =
  W(fun (asl,w) ->
    let has_const n t = can (find_term (fun u -> is_const u &&
                                         fst(dest_const u) = n)) t in
    if is_forall w && has_const "bit" w then
      MESON_TAC[S2N_RFW_BITS_OR1]
    else if is_imp w && has_const "s2n_blinding_ignored_gcc13_O2" w then
      REWRITE_TAC[S2N_RFW_SP96]
    else if is_exists w then
      (let _,bod = dest_exists w in
       let c1 = fst(dest_conj bod) in
       let wit =
         if is_eq c1 && is_var(lhand c1) then lhand c1
         else
           let l = lhand c1 in
           rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                  lhand(concl th) = l) asl))) in
       EXISTS_TAC wit THEN ASM_REWRITE_TAC[] THEN
       TRY S2N_RFW_EQ_VIA_READ_TAC)
    else if is_disj w then
      FIRST_X_ASSUM(fun th ->
        let c = concl th in
        if is_neg c && is_conj(rand c) && lhand(rand c) = mk_neg(lhand w)
        then MP_TAC th THEN CONV_TAC TAUT else failwith "NEW_TAC")
    else if is_eq w then S2N_RFW_EQ_VIA_READ_TAC
    else ALL_TAC);;

let S2N_RFW_TAIL_FINAL_TAC =
  S2N_RFW_THAW_TAC THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `t:byte = word 23`))) THEN
  S2N_RFW_NB_FACT_TAC THEN
  ABBREV_TAC `lenn = val(len:int16)` THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN S2N_RFW_EXIT_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY((S2N_RFW_OPEN_EXISTS_TAC ORELSE
       (DISJ2_TAC THEN S2N_RFW_OPEN_EXISTS_TAC)) THEN ASM_REWRITE_TAC[]) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY(S2N_RFW_UNPAD_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY S2N_RFW_NEW_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_RFV_TAIL = prove
 (S2N_RFV_TAIL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN
   `~(word_add conn (word 1712):int64 = word 0) /\
    ~(word_add conn (word 1624):int64 = word 0) /\
    val(word_add conn (word 1624):int64) + 5 <= 2 EXP 64 /\
    ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `val(conn:int64) + 4280 <= 2 EXP 64` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(conn:int64) + 1712 < 18446744073709551616 /\
                  val(conn:int64) + 1624 < 18446744073709551616`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    UNDISCH_TAC `~(conn:int64 = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  S2N_RFW_GUARD_NONZERO_TAC THEN S2N_RFW_PEER_FACTS_TAC THEN
  ABBREV_TAC(mk_eq(`trial:bool`,S2N_RFW_TRIAL_TM)) THEN
  ASM_CASES_TAC `trial:bool` THEN ASM_CASES_TAC `apv:byte = word 34` THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFW_TAIL_RUN_TAC THEN
  TRY(S2N_PC_TAC[S2N_RFW_BYTE_EQ_34] THEN S2N_RFW_TAIL_RUN_TAC) THEN
  S2N_RFW_TTEST_TAC THEN
  S2N_RFW_TAIL_FINAL_TAC);;
