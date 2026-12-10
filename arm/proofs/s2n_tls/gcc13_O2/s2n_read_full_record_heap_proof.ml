(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the statement of s2n_read_full_record_heap_spec.ml:              *)
(* s2n_read_full_record(conn, record_type, isSSLv2) in the image for the     *)
(* states of the handshake driver that the statement of the codes file       *)
(* excludes (the first call of a connection, whose first receive allocates   *)
(* buffer_in, the resumption after a blocked read of a fragment, and a       *)
(* buffer_in without room after its read cursor), with the allocator of the  *)
(* drivers.                                                                  *)
(*                                                                           *)
(* The proof is of a statement with a window variable sw for the stack       *)
(* region (s2n_rfh_internal, S2N_RFH_T2_INT_STMT); the theorem of the file   *)
(* is its case sw = skh + cbw - 256 (S2N_RFH_T2_FINAL_TAC). The paths are    *)
(* the cases of in_status (1: the function returns at once) and of the       *)
(* number hwc of header bytes already read (5: the header is complete in     *)
(* header_in, and the code goes to the parse of the header after the label   *)
(* at s2n_read_full_record + 88 with nothing received; less than 5: the      *)
(* prefix of the function, a call of the theorem of its statement            *)
(* (S2N_RFH_PFX, the proof of s2n_read_full_record_prefix_proof.ml),         *)
(* receives the bytes that the header lacks, or fails, or ends the input or  *)
(* blocks, and reaches the same label).                                      *)
(*                                                                           *)
(* From the label the proof calls the theorem of the rest of the function    *)
(* (S2N_RFH_HDR2 of s2n_read_full_record_parts_spec.ml: the header parse,    *)
(* the receive of the fragment, the record parse), whose outcomes are the    *)
(* header rejected (the error blinding), the fragment incomplete, the record *)
(* that does not parse and the complete record, in the two shapes of         *)
(* buffer_in (A: the block that the first receive allocates, B: an owned     *)
(* block). Each outcome is closed by the allocator tactics of                *)
(* utils/alloc_call.ml (the snapshot of the live blocks other than the block *)
(* of buffer_in) and by arithmetic on the lengths of the stream: the bytes   *)
(* of header_in, of the unread bytes of buffer_in and of the received bytes  *)
(* (the lemmas S2N_RFH_STREAM_* and S2N_RFH_INP_COMPOSE).                    *)
(*                                                                           *)
(* The steps of each route are lists of named tactics that are applied to    *)
(* the first goal that is left by the steps before them (S2N_RFH_SEQ_TAC),   *)
(* in the order in which the proof goes through the outcomes: the lists      *)
(* S2N_RFH_HWC5_STEPS, S2N_RFH_LB_STEPS (hwc < 5, shape B) and               *)
(* S2N_RFH_LA_STEPS (shape A).                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_prefix_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_heap_cbw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_codes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;


(* ------------------------------------------------------------------------- *)
(* Helpers copied from s2n_read_full_record_codes_proof.ml (the lemmas and   *)
(* tactics of the proof of the statement of the codes file that this proof   *)
(* uses, with the prefix S2N_RFK_ in place of S2N_RFC_).                     *)
(* ------------------------------------------------------------------------- *)



let S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_read_full_record"; "s2n_stuffer_rewind_read";
                         "s2n_connection_apply_error_blinding";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The codes of the failing outcomes of the callees are not of the blocked   *)
(* type, and a code that the error blinding does not ignore is not either.   *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_NB_CODES = prove
 (`~s2n_rfc_blocked_type (word S2N_ERR_ENCRYPT) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_DECRYPT) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_BAD_MESSAGE) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_RECORD_LIMIT) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_STUFFER_OUT_OF_DATA) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_SAFETY) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_INTEGER_OVERFLOW) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_CLOSED) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_IO)`,
  REWRITE_TAC[s2n_rfc_blocked_type; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_RFK_USHR_ISHR = prove
 (`!e:int32. word_ushr e 26 = word 3 ==> word_ishr e 26 = word 3`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_RFK_NOT_IGNORED_NB = prove
 (`!e. ~s2n_blinding_ignored_gcc13_O2 e ==> ~s2n_rfc_blocked_type e`,
  GEN_TAC THEN REWRITE_TAC[s2n_blinding_ignored_gcc13_O2;
                           s2n_rfc_blocked_type] THEN
  MATCH_MP_TAC(TAUT `(a ==> b) ==> ~b ==> ~a`) THEN
  DISCH_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_RFK_USHR_ISHR THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD; DIMINDEX_32] THEN
  FIRST_X_ASSUM(MP_TAC) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_RFK_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFK_VAL5 = prove
 (`val(word 5:int32) = 5`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Subregions of a region and a pointer into a blob *)

let S2N_RFK_NONOVERLAPPING_SUB = prove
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

(* ------------------------------------------------------------------------- *)
(* Lemmas about lists and byte lists in memory, and the stream of the        *)
(* record: the header bytes hb in header_in, then the unread bytes ub of     *)
(* buffer_in, then the input of the receive callback.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n m p.
     m + p <= n ==> SUB_LIST(m,p) (SUB_LIST(j,n) l) = SUB_LIST(j + m,p) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN
  INDUCT_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES] THEN
  INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `0`; `p:num`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES] THEN GEN_TAC THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `m:num`; `p:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_RFK_SUB_LIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 i n.
     SUB_LIST(LENGTH l1 + i,n) (APPEND l1 l2) = SUB_LIST(i,n) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RFK_SUB_LIST_APPEND_LEFT = prove
 (`!(l:A list) m p q.
     p + q <= LENGTH l ==> SUB_LIST(p,q) (APPEND l m) = SUB_LIST(p,q) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; LE_SUC] THEN
    ASM_SIMP_TAC[]]);;

let S2N_RFK_SUB_LIST_APPEND_0 = prove
 (`!(l1:A list) l2 n.
     SUB_LIST(0,LENGTH l1 + n) (APPEND l1 l2) = APPEND l1 (SUB_LIST(0,n) l2)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RFK_LENGTH_BYTELIST = prove
 (`!(a:int64) n s. LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_RFK_PEER_SUB = prove
 (`!mode (p:int64) a b n (x:int64) k.
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     nonoverlapping (p,s2n_crypto_parameters_size) (x,k)
     ==> nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n) (x,k) /\
         nonoverlapping (x,k) (s2n_record_parse_peer_gcc13_O2 mode p a b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  MATCH_MP_TAC S2N_RFK_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `s2n_crypto_parameters_size:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RFK_PEER_ADD = prove
 (`!mode (p:int64) a b c.
     word_add (s2n_record_parse_peer_gcc13_O2 mode p a b) (word c) =
     s2n_record_parse_peer_gcc13_O2 mode p (a + c) (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let S2N_RFK_SUBREAD = prove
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

let S2N_RFK_SUBREADS = prove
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
  MATCH_MP_TAC S2N_RFK_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RFK_KEYED_FRAME = prove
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
                 S2N_RFK_SUBREADS in
      let th1 = MP th eqth in
      let idx = assoc c ["bytes64",0; "bytes32",1; "bytes16",2; "bytes8",3] in
      let th2 = el idx (CONJUNCTS th1) in
      let th3 = MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2)))) in
      if k = 0 then REWRITE_RULE[WORD_ADD_0] th3 else th3 in
    REWRITE_TAC(map one reads)));;

(* The keyed state of the null cipher's MAC under a condition P (that c is  *)
(* s2n_null_cipher), frozen on the 432 bytes at mac                         *)

let S2N_RFK_KEYED_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m mac ictx ikctx octx okctx key P s0.
     (P ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m mac ictx ikctx octx okctx
              0 key s0)
     ==> (P ==> !s. read (memory :> bytes(mac,432)) s =
                    read (memory :> bytes(mac,432)) s0
                    ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m mac ictx ikctx
                          octx okctx 0 key s)`,
  MESON_TAC[S2N_RFK_KEYED_FRAME]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the calls: S2N_RFC_AT t k is t at the state sk; S2N_RFC_SIM   *)
(* calls an image function by its theorem, S2N_RFC_NSIM by its theorem with  *)
(* the arguments named by the theorem's variables; S2N_RFC_CONTRACT_TAC lab  *)
(* args k calls by the contract labelled lab (args at the state of the call, *)
(* before the step k); S2N_RFC_COND_TAC splits on the condition of a         *)
(* conditional assumption left by a callee; S2N_RFC_WREG_TAC proves a fact   *)
(* about a W register from those about the X registers.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_RFK_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, th);;

(* ------------------------------------------------------------------------- *)
(* S2N_RFC_RUN_TAC stops: S2N_RUN_TAC of common.ml, stopping also at the     *)
(* offsets in stops (the calls of the error blinding, which the entry does). *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_RUN_TAC =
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
(* disjoint from each region that p is disjoint from: S2N_RFC_PEER_FACTS_TAC *)
(* adds those facts for the nonoverlapping assumptions about p.              *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_PEER_FACTS_TAC =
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
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RFK_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      MAP_EVERY (fun rth ->
        let r = rand(concl rth) in
        let th = SPECL [mode; `p:int64`; a; b; n; fst(dest_pair r);
                        snd(dest_pair r)] S2N_RFK_PEER_SUB in
        let th1 = REWRITE_RULE[eqth] th in
        let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth)) in
        STRIP_ASSUME_TAC th2) regths in
    MAP_EVERY one fields);;

(* Addresses in a region disjoint from (word 0,1) are not NULL *)

let S2N_RFK_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The bytes of the view and after it in buffer_in, from those from its read *)
(* cursor brc (u, then the first m bytes received from l)                    *)

let S2N_RFK_SUB_LIST_PREFIX = prove
 (`!(u:A list) l m p q.
     p + q <= LENGTH u + m /\ m <= LENGTH l
     ==> SUB_LIST(p,q) (APPEND u (SUB_LIST(0,m) l)) =
         SUB_LIST(p,q) (APPEND u l)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM(ISPECL [`l:A list`; `m:num`] SUB_LIST_TOPSPLIT)] THEN
  REWRITE_TAC[APPEND_ASSOC] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_RFK_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`]);;

(* The disjunct of the outcome of s2n_record_parse: the error (X0 = -1) or *)
(* the plaintext, from the assumptions                                     *)

(* The code after the error blinding is that before or is not ignored: not  *)
(* of the blocked type if the code before is not                             *)

let S2N_RFK_BLIND_NB_TAC =
  FIRST
   [ASM_REWRITE_TAC[S2N_RFK_NB_CODES] THEN NO_TAC;
    MATCH_MP_TAC S2N_RFK_NOT_IGNORED_NB THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
      let c = concl th in
      is_disj c &&
      can (find_term (fun u -> is_const u &&
            fst(dest_const u) = "s2n_blinding_ignored_gcc13_O2")) c)) THENL
     [ASM_REWRITE_TAC[S2N_RFK_NB_CODES];
      MATCH_MP_TAC S2N_RFK_NOT_IGNORED_NB THEN ASM_REWRITE_TAC[]]];;

let S2N_RFK_REREAD_TAC k =
  S2N_RFK_SIM S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word 1632):int64`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* The call of the contract of the error blinding: as S2N_RFC_CONTRACT_TAC,  *)
(* with the implications of its precondition (the facts about the data of in *)
(* and the configuration hold when these are not NULL) introduced.           *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_CONTRACT2_TAC lab args k =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL (map (fun t -> S2N_RFK_AT t (k - 1)) args) th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT(CONJ_TAC ORELSE DISCH_TAC) THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC; ALL_TAC] THEN
    ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC
     ("s"^string_of_int k) THEN
    LABEL_TAC lab th);;

let S2N_RFK_MAIN_BLIND_TAC k =
  ABBREV_TAC
   (mk_eq(`ebl:int32`,
          S2N_RFK_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  S2N_RFK_CONTRACT2_TAC "bl"
   [`word_add (word_sub (stackpointer:int64) (word 96)) (word 88)`;
    `read X30 s`; `read SP s`; `ebl:int32`;
    `read (memory :> bytes64(word_add (conn:int64) (word 1712))) s`;
    `read (memory :> bytes32(word_add (conn:int64) (word 1744))) s`;
    `read (memory :> bytes8(word_add (conn:int64) (word 1748))) s`;
    `read (memory :> bytes32(cfg:int64)) s`;
    `read (memory :> bytes32(word_add (cfg:int64)
                              (word s2n_config__max_blinding))) s`;
    `read (memory :> bytes32(word_add (conn:int64)
                              (word s2n_connection__blinding))) s`;
    `read (memory :> bytes(ka:int64,kl:num)) s`] k;;

let s2n_rfk_main_subs =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_stuffer_reread", S2N_RFK_REREAD_TAC;
   layout "s2n_connection_apply_error_blinding", S2N_RFK_MAIN_BLIND_TAC];;

let S2N_RFK_MAIN_RUN_TAC =
  S2N_RFK_RUN_TAC
   (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC,s2n_rfk_main_subs) [];;

(* Split a conditional assumption about the final state (the outcome of the *)
(* fragment, with the PC in its branches)                                   *)

let S2N_RFK_PC_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_cond c &&
       can (find_term (fun t -> t = `read PC:armstate->int64`)) c then
      let p,_ = dest_cond c in
      ASM_CASES_TAC p THENL
       [STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME p] th);
        STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)]
    else failwith "S2N_RFC_PC_COND_TAC");;
(* ------------------------------------------------------------------------- *)
(* The tactics and lemmas of the proof of the statements of the heap file    *)
(* (the allocator snapshots, the calls of the prefix and of the rest of the  *)
(* function, the blocks of the connection).                                  *)
(* ------------------------------------------------------------------------- *)



(* ------------------------------------------------------------------------- *)
(* A sequence of steps on the stack of goals: each step is applied to the    *)
(* first goal that is left by the steps before it (as in an interactive      *)
(* proof), a rotation of the goals is a step too.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RFH_STEP (name:string) (tac:tactic) : string * refinement =
  name,by tac;;

let S2N_RFH_ROT (n:int) : string * refinement =
  "rotate",rotate n;;

let S2N_RFH_SEQ_TAC (steps:(string * refinement) list) : tactic =
  fun g ->
    List.fold_left
      (fun gs (name,step) ->
         try step gs
         with Failure e -> failwith ("S2N_RFH_SEQ_TAC: " ^ name ^ ": " ^ e))
      (mk_goalstate g) steps;;

(* The block of buffer_in (or its empty region when it has no data) is      *)
(* disjoint from what is disjoint from all the regions                      *)

let S2N_RFH_BLOCK_NONOV = prove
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

(* The facts that the block of buffer_in is disjoint from the regions that *)
(* the regions are disjoint from, at the state sv (s0)                     *)

let S2N_RFH_BLOCK_FACTS_TAC sv =
  SUBGOAL_THEN `bdata:int64 = word 0 ==> bsize:int32 = word 0` ASSUME_TAC
  THENL
   [FIRST_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `bdata:int64 = word 0` then MP_TAC th
      else failwith "BLOCK_FACTS1") THEN CONV_TAC TAUT; ALL_TAC] THEN
  SUBGOAL_THEN `~(bdata:int64 = word 0)
                ==> MEM (bdata,val(ball:int32)) (live (h:H)) /\
                    val(bsize:int32) <= val ball` ASSUME_TAC
  THENL
   [FIRST_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `~(bdata:int64 = word 0)` then MP_TAC th
      else failwith "BLOCK_FACTS2") THEN CONV_TAC TAUT; ALL_TAC] THEN
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h:H)`,sv)) in
    let i1 = find_th (fun c -> c = `bdata:int64 = word 0 ==> bsize:int32 = word
      0`) in
    let i2 = find_th (fun c -> c = `~(bdata:int64 = word 0)
                ==> MEM (bdata,val(ball:int32)) (live (h:H)) /\
                    val(bsize:int32) <= val ball`) in
    let regs = el 0 (snd(strip_comb(concl model))) in
    let facts = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                                      Comb(Comb(Const(",",_),_),_))),r) ->
          r = regs
      | _ -> false) asl in
    let lem = SPECL [el 0 (snd(strip_comb(concl model)));
                     el 1 (snd(strip_comb(concl model)));
                     el 2 (snd(strip_comb(concl model)));
                     el 3 (snd(strip_comb(concl model)));
                     el 4 (snd(strip_comb(concl model)));
                     el 5 (snd(strip_comb(concl model)));
                     `h:H`; sv; `bdata:int64`; `bsize:int32`; `ball:int32`]
                    S2N_RFH_BLOCK_NONOV in
    MAP_EVERY (fun (_,fth) ->
      let a,n = dest_pair(rand(rand(rator(concl fth)))) in
      ignore(a,n);
      let th = SPECL [a;n] lem in
      ASSUME_TAC(MP th (CONJ model (CONJ hr (CONJ i1 (CONJ i2 fth))))))
     facts);;

let S2N_RFH_FRAME_SPLIT_CONV =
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

let S2N_RFH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_RFH_FRAME_SPLIT_CONV tm in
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

let S2N_RFH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_RFH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_RFH_STACK_BOUND = prove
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

let S2N_RFH_STACK_NORM_CONV =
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


let S2N_RFH_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ALL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_RFH_SNAPSHOT_TAC sv =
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
                       S2N_RFH_ALL_FILTER) cth]
              with Failure _ -> [])
         | _ -> []) in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_RFH_SIDE_TAC =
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

(* The fields of the parameters p that the code reads or writes (the keys,  *)
(* the sequence number, the MAC state) are apart from the regions of the    *)
(* allocator, if p is: the calls carry the facts about them only if they    *)
(* can show that                                                            *)

let S2N_RFH_ALL_PEER = prove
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
                `k:num`] S2N_RFK_PEER_SUB) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_RFH_PEER_ALL_TAC =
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
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RFK_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      let th = SPECL [mode; `p:int64`; a; b; n; regs] S2N_RFH_ALL_PEER in
      let th1 = REWRITE_RULE[eqth] th in
      ASSUME_TAC(MP th1 (CONJ (le a n) (CONJ (le b n) allp))) in
    MAP_EVERY one fields);;

(* The proof of the prefix *)

let S2N_RFH_PFX_PREP1_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4624):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sw + 4624 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFH_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  S2N_RFK_PEER_FACTS_TAC THEN S2N_RFH_PEER_ALL_TAC;;

(* BODY2: the introduction (the hypotheses are kept as they are: a           *)
(* disjunction among them must not split the goal) and the facts about the   *)
(* words                                                                     *)

let S2N_RFH_B2_INTRO_TAC =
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
  S2N_RFH_PFX_PREP1_TAC;;

(* The block (bd, val ball) of buffer_in is disjoint from what is disjoint *)
(* from all the regions of the allocator, at the state sv                  *)

let S2N_RFH_BLOCK_NONOV2 = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H) s
    (bd:int64) (n:num) (xa:int64) (xn:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     MEM (bd,n) (live h) /\
     ALL (nonoverlapping (xa,xn)) regions
     ==> nonoverlapping (bd,n) (xa,xn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ
    (ASSUME `allocator_model regions align (heap_repr:H->armstate->bool)
              live alloc free`)
    (ASSUME `(heap_repr:H->armstate->bool) (h:H) s`))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(bd:int64,n:num)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;
let norm_str s = String.concat " " (List.filter (fun x -> x <> "")
  (String.split_on_char ' ' (String.concat " " (String.split_on_char '\n'
  s))));;

(* Frames: a copy of the tactics of alloc_call.ml that show that a range is  *)
(* contained in a region of the frame, with ALLOC_CONTAINED_TAC extended to  *)
(* an address that is the sum of the base of the region and a symbolic       *)
(* offset (word_add b0 (word(c + e)) in the region at word_add b0 (word c))  *)

let S2N_RFH_CONTAINED_TAC =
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
              | _ -> failwith "S2N_RFH_CONTAINED_TAC") in
            let sk = rand wsk in
            match a with
              _ when a = sp -> sk
            | Comb(Comb(Const("word_add",_),sp'),Comb(Const("word",_),j))
                when sp' = sp -> mk_binop plus sk j
            | Comb(Comb(Const("word_sub",_),
                        Comb(Comb(Const("word_add",_),sp'),
                             Comb(Const("word",_),j))),wsk')
                when sp' = sp && wsk' = wsk -> j
            | _ -> failwith "S2N_RFH_CONTAINED_TAC" in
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
    | _ -> failwith "S2N_RFH_CONTAINED_TAC");;

let S2N_RFH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_RFH_CONTAINED_TAC in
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

let S2N_RFH_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RFH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RFH_FINAL_STATE_TAC sv =
  S2N_RFH_IDEMPOT_TAC THEN
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_RFH_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* The snapshot gives ALL P l; the goal may want ALL P (FILTER Q l): add   *)
(* the instances of S2N_RFH_ALL_FILTER that the goal wants                  *)

let S2N_RFH_FILTER_FACTS_TAC =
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
        Some th -> ASSUME_TAC(MP (ISPECL [p;q;l] S2N_RFH_ALL_FILTER) th)
      | None -> ALL_TAC) fts);;
let S2N_RFH_FINAL_TAC =
  W(fun (asl,w) -> S2N_RFH_FINAL_STATE_TAC (rand w)) THEN
  S2N_RFH_FILTER_FACTS_TAC THEN ASM_REWRITE_TAC[];;

let S2N_RFH_VAL_ADD = prove
 (`!(a:int64) k. val a + k < 2 EXP 64
                 ==> val(word_add a (word k)) = val a + k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFH_NZ_ADD = prove
 (`!(a:int64) k. 0 < k /\ val a + k < 2 EXP 64
                 ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN
  MP_TAC(SPECL [`a:int64`; `k:num`] S2N_RFH_VAL_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_RFH_NZ1632_TAC =
  SUBGOAL_THEN `~(word_add conn (word 1632):int64 = word 0) /\
                ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RFH_NZ_ADD THEN
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      REWRITE_TAC[VAL_EQ_0] THEN
      UNDISCH_TAC `~(conn:int64 = word 0)` THEN REWRITE_TAC[]];
    ALL_TAC];;

(* the call tactic of the heap proofs *)
let s2n_rfh_tm (name:string) : tactic = ALL_TAC;;

(* The call tactic of the heap proofs with a tactic applied just before the  *)
(* facts are carried across the call (the facts that are not needed after   *)
(* the call can be dropped: the cost of the carrying is the number of facts *)
(* times the number of components of the frame of the callee)               *)

let S2N_RFH_SUB4_TAC (hook:term->tactic) (execth,subth) =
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
    S2N_RFH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL; PAIRWISE;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_RFH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_RFH_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN s2n_rfh_tm "rebased" THEN
    hook sv THEN s2n_rfh_tm "hooked" THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN s2n_rfh_tm "updated" THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_RFH_SNAPSHOT_TAC sv') THEN s2n_rfh_tm "snapshotted" THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* Drop the facts about the memory at the state sv that the predicate says  *)
(* are not needed (by the component that the fact reads)                    *)

let S2N_RFH_DROP_MEM_TAC (needed:string->bool) (sv:term) =
  W(fun (asl,w) ->
    MAP_EVERY (fun (n,th) ->
      let c = concl th in
      match c with
        Comb(Comb(Const("=",_),
              (Comb(Comb(Const("read",_),cmp),s) as lhs)),_)
        when s = sv &&
             can (find_term (fun t -> t =
               `memory:(armstate,int64->byte)component`)) cmp
             && not(needed(norm_str(string_of_term lhs))) ->
          (fun g -> FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = c)) g)
      | _ -> ALL_TAC) asl);;

let s2n_rfh_args th alist =
  let vs = fst(strip_forall(concl th)) in
  map (fun v -> try assoc (fst(dest_var v)) alist with Failure _ -> v) vs;;

(* The statements of the proof have a window variable sw for the stack      *)
(* region (sw + 4624 bytes), with skh + cbw <= sw + 256: the statements of   *)
(* the files are the case sw = skh + cbw - 256 (the region skh + 4368 + cbw) *)

let s2n_rfh_internal (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let old_r = `(word_sub (stackpointer:int64) (word(skh + 4368 + cbw)),
                skh + 4368 + cbw)` in
  let new_r = `(word_sub (stackpointer:int64) (word(sw + 4624)),sw + 4624)` in
  let f = rfc_map (fun t -> t = old_r) (fun _ -> new_r) in
  list_mk_forall(vs @ [`sw:num`],
    mk_imp(list_mk_conj(conjuncts(f hyp) @ [`skh + cbw = sw + 256`]),
           f ens));;

(* the frame of the proof: the fields of the connection that the paths write *)
let rfp_full_frame (f:term) : term =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
  (if isv:int32 = word 1
   then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96);
                   memory :> bytes(rt,1); memory :> bytes(ssl2,4)]
   else (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
        MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4624),4624);
                   memory :> bytes(tlsb,libs2n_tls_size);
                   memory :> bytes(word_add conn
                     (word s2n_connection__header_in_data),5);
                   memory :> bytes(word_add conn
                     (word s2n_connection__header_in__read_cursor),4);
                   memory :> bytes(word_add conn
                     (word s2n_connection__header_in__write_cursor),8);
                   memory :> bytes(word_add conn
                     (word s2n_connection__buffer_in),40);
                   memory :> bytes(word_add conn
                     (word s2n_connection__wire_bytes_in),8);
                   memory :> bytes(word_add conn
                     (word s2n_connection__read_closed),4);
                   memory :> bytes(io,iol); memory :> bytes(eloc,4);
                   memory :> bytes(ssl2,4)])) ,,
  MAYCHANGE (MAP (\r. memory :> bytes r) regions)`;;

(* the label of the proof: the state that the header lemma needs *)
let rfp_full_label (s1:term) (m:term) : term =
  mk_conj(rfp_min_label s1 m,
   rfh_at s1
   `read SP s = word_sub stackpointer (word 96) /\
    read X19 s = conn /\ read X20 s = ssl2 /\ read X21 s = rt /\
    read X23 s = x23_0 /\
    read (memory :> bytes64(word_sub stackpointer (word 96))) s = x29_0 /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 8))) s = returnaddress /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 16))) s = x19_0 /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 24))) s = x20_0 /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 32))) s = x21_0 /\
    read (memory :> bytes64(word_add (word_sub stackpointer (word 96))
                              (word 40))) s = x22_0`);;

let S2N_RFH_PFX_STMT0 = rfp_build rfp_full_label rfp_full_frame;;
let S2N_RFH_PFX_STMT = s2n_rfh_internal S2N_RFH_PFX_STMT0;;
let S2N_RFH_PFX = assume_spec S2N_RFH_PFX_STMT;;
(* a tactic run without the assumptions (the facts of the preservation of  *)
(* the registers are about the goal only; with the hypotheses of the       *)
(* statement as assumptions they take about 100 s each)                    *)

let S2N_RFH_NOASM_TAC (tac:tactic) : tactic = fun (asl,w) ->
  let (mv,inst),gls,just = tac ([],w) in
  (mv,inst), map (fun (asl',w') -> (asl' @ asl, w')) gls, just;;

let S2N_RFH_T2_PRESERVE_TAC =
  S2N_RFH_NOASM_TAC
   (REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
    ALLOC_PRESERVED_TAC "x23_init" `X23`);;

(* in_status = 1: the function returns at once *)
let S2N_RFH_T2_ISV1_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  S2N_RFH_T2_PRESERVE_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFH_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_RFK_MAIN_RUN_TAC THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_RFK_MAIN_RUN_TAC THEN S2N_RFH_FINAL_TAC;;

(* the index of the state after the next step, and the state of the heap *)
let S2N_RFH_B2_CURK (asl,w) =
  let n = fst(dest_var(rand w)) in
  int_of_string(String.sub n 1 (String.length n - 1));;

let S2N_RFH_AUTOK (f:int->tactic) : tactic =
  fun g -> f (S2N_RFH_B2_CURK g + 1) g;;

(* the theorem BODY2 with the bottom of the stack as the variable *)
let s2n_rfh_bottom th =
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
let S2N_RFH_HDR2_B = s2n_rfh_bottom S2N_RFH_HDR2;;
let t2_hdr2_alist =
  ["bd",`bdata:int64`; "bsz",`bsize:int32`; "ubb",`ub:byte list`;
   "fz",`macv:num`;
   "x29v",`x29_init:int64`; "x30v",`returnaddress:int64`;
   "x19v",`x19_init:int64`; "x20v",`x20_init:int64`;
   "x21v",`x21_init:int64`; "x22v",`x22_init:int64`];;
let t2_hdr2_alist_lt5A =
  ["bd",`pb:int64`; "bsz",`word 16384:int32`; "ball",`word 16384:int32`;
   "bg",`bg1:byte`;
   "h",`h1:H`; "pb",`FST((alloc:H->num->int64#H) (h1:H) 16384)`;
   "h1",`SND((alloc:H->num->int64#H) (h1:H) 16384)`;
   "brc",`word rcF:int32`; "bwc",`word wcF:int32`; "bhwm",`word hF:int32`;
   "ubb",`SUB_LIST (5,(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) -
     5)
           (APPEND hb (APPEND ub (SUB_LIST (0,m) ((inp:num->byte list) st))))`;
   "ir",`iw:int32`; "ucnt",`wcF - rcF`; "st",`st1:num`;
   "wb",`word_add wb (word m):int64`;
   "fz",`macv:num`;
   "cont",`cont2:int64#num->num`;
   "x29v",`x29_init:int64`; "x30v",`returnaddress:int64`;
   "x19v",`x19_init:int64`; "x20v",`x20_init:int64`;
   "x21v",`x21_init:int64`; "x22v",`x22_init:int64`];;
(* ------------------------------------------------------------------------- *)
(* The routes: the tactics of their outcomes and the lists of their steps.   *)
(* ------------------------------------------------------------------------- *)



let S2N_RFH_SUBSUMED_LEAF2_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE S2N_RFH_CONTAINED_TAC) in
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

let S2N_RFH_SUBSUMED_MAYCHANGE2_TAC =
  let lemma_step = prove
   (`(D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
     ==> (D ,, D = D ==> (C1 ,, C2) subsumed D)`,
    MESON_TAC[SUBSUMED_FOR_SEQ])
  and lemma_start = prove
   (`D ,, D = D /\
     (D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
    ==> (C1 ,, C2) subsumed D`,
    MESON_TAC[SUBSUMED_FOR_SEQ]) in
  let rec tac gl =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; SUBSUMED_ID_MAYCHANGE_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [SUBSUMED_ID_MAYCHANGE_TAC; tac]) ORELSE
    S2N_RFH_SUBSUMED_LEAF2_TAC) gl in
  MATCH_ACCEPT_TAC SUBSUMED_TRIVIAL ORELSE (
  CONV_TAC(BINOP_CONV MAYCHANGE_CANON_CONV) THEN
  TRY(MATCH_MP_TAC lemma_start THEN CONJ_TAC THENL
       [MAYCHANGE_IDEMPOT_TAC THEN NO_TAC; CONJ_TAC] THEN
      REPEAT(MATCH_MP_TAC lemma_step THEN CONJ_TAC) THEN
      DISCH_THEN(K ALL_TAC)) THEN
  (tac));;

let S2N_RFH_STACK_NORM2_CONV (tm:term) : thm =
  match tm with
    Comb(Comb(Const("word_sub",_),
              Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
         Comb(Const("word",_),k))
      when is_numeral c && is_numeral k && type_of x = `:int64` ->
      let cn = dest_numeral c and kn = dest_numeral k in
      if cn </ kn then failwith "STACK_NORM2_CONV" else
      let r = if cn =/ kn then x
              else mk_comb(mk_comb(`word_add:int64->int64->int64`,x),
                           mk_comb(`word:num->int64`,mk_numeral(cn -/ kn))) in
      prove(mk_eq(tm,r),CONV_TAC WORD_RULE)
  | _ -> failwith "STACK_NORM2_CONV";;

let S2N_RFH_SUB6_TAC (hook:term->tactic) (execth,subth) =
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
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_RFH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL; PAIRWISE;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(DEPTH_CONV S2N_RFH_STACK_NORM2_CONV)
              (CONV_RULE(ONCE_DEPTH_CONV
                S2N_RFH_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [REPEAT(CONJ_TAC ORELSE DISCH_TAC) THEN
                           S2N_RFH_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (fun th -> MAP_EVERY (fun c ->
                   if is_disj(concl c) then ASSUME_TAC c
                   else STRIP_ASSUME_TAC c) (CONJUNCTS th))
      ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN s2n_rfh_tm "rebased" THEN
    hook sv THEN s2n_rfh_tm "hooked" THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv' THEN s2n_rfh_tm "snapshot-updated" THEN
    FIRST_X_ASSUM(MP_TAC o check (is_frame_between sv sv')) THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
    CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT_GEN_ALPHA_TAC THEN
    NONSELFMODIFYING_STATE_UPDATE_TAC
      (MATCH_MP aligned_bytes_loaded_update (fst execth)) THEN
    ASSUMPTION_STATE_UPDATE_TAC THEN
    DISCH_THEN(K ALL_TAC) THEN s2n_rfh_tm "updated" THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th))));;

let S2N_RFH_NONOV_SYM = prove
 (`!x y:int64#num. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_RFH_ALL_FILTER_GEN = prove
 (`!(P:A->bool) (Q:A->bool) l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN ASM_SIMP_TAC[]);;

let S2N_RFH_PAIRWISE_FILTER = prove
 (`!(l:(int64#num)list) x.
     PAIRWISE nonoverlapping l /\ MEM x l
     ==> ALL (nonoverlapping x) (FILTER (\b. ~(b = x)) l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; ALL; FILTER] THEN
  X_GEN_TAC `x:int64#num` THEN STRIP_TAC THENL
   [(* x = h *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_RFH_ALL_FILTER_GEN THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `h:int64#num = x` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_RFH_ALL_FILTER_GEN THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[S2N_RFH_NONOV_SYM] THEN
        UNDISCH_TAC `ALL (nonoverlapping (h:int64#num)) t` THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN
        DISCH_THEN(MP_TAC o SPEC `x:int64#num`) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN
        ASM_REWRITE_TAC[]]]]);;

let S2N_RFH_BLOCK_FILTER_TAC bdv sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h:H)`,sv)) in
    let memtm = vsubst [bdv,`bd:int64`] `MEM (bd:int64,val(ball:int32)) (live
      (h:H))` in
    let mem = find_th (fun c -> c = memtm) in
    let am = REWRITE_RULE[allocator_model] model in
    let ax = CONJUNCT1 am in
    let th1 = MP (SPECL [`h:H`; sv] ax) hr in
    let pw = CONJUNCT1(CONJUNCT2 th1) in
    let live_tm = el 3 (snd(strip_comb(concl model)))
    and h_tm = rand(rator(concl hr)) in
    let th2 = MP (ISPECL [mk_comb(live_tm,h_tm);
      mk_pair(bdv,`val(ball:int32)`)]
                         S2N_RFH_PAIRWISE_FILTER)
                 (CONJ pw mem) in
    ASSUME_TAC th2);;

let S2N_RFH_BLW3 =
  let defth = SPEC_ALL s2n_blinding_contract_ek_gcc13_O2 in
  let l,r = dest_eq(concl defth) in
  let vs,bod = strip_forall r in
  let h,ens = dest_imp bod in
  let c,args = strip_comb ens in
  let frame = el 3 args and post = el 2 args in
  let (sv,postb) = dest_abs post in
  let comp = `memory :> bytes(idata:int64,val(hwm:int32))` in
  let frame' = rfc_map (fun t -> t = comp)
                 (fun _ -> `memory :> bytes(bk:int64,bn:num)`) frame in
  let pcs = conjuncts postb in
  let ifc = find is_cond pcs in
  let (_,(_,rest1)) = dest_cond ifc in
  let (_,(_,rest2)) = dest_cond rest1 in
  let (_,(_,d)) = dest_cond rest2 in
  let dcs = conjuncts d in
  let dcs' = fst(chop_list (length dcs - 1) dcs) in
  let postb' = list_mk_conj (map (fun t ->
    if t = ifc then list_mk_conj dcs' else t) pcs) in
  let post' = mk_abs(sv,postb') in
  let ens' = list_mk_comb(c,[el 0 args; el 1 args; post'; frame']) in
  let bk = `bk:int64` and bn = `bn:num` in
  let casehyps =
   `~(guard:int64 = word 0) /\ ~(conn:int64 = word 0) /\
    ~s2n_blinding_ignored_gcc13_O2 (e:int32) /\
    ~(~(hwm:int32 = word 0) /\ (idata:int64) = word 0)` in
  let wk = list_mk_forall(vs @ [bk;bn],
    mk_imp(list_mk_conj [h;
       `contained (idata:int64,val(hwm:int32)) (bk:int64,bn:num)`;
       casehyps],
           ens')) in
  let stmt = list_mk_forall(frees l,mk_imp(l,wk)) in
  prove(stmt,
    REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blinding_contract_ek_gcc13_O2] THEN
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC (vs @ [bk;bn]) THEN STRIP_TAC THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC TAUT;
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN
      CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_RFH_SUBSUMED_MAYCHANGE2_TAC;
        FIRST_X_ASSUM(fun bl ->
          if is_forall(concl bl) then
            MATCH_MP_TAC(SPECL vs bl) THEN ASM_REWRITE_TAC[]
          else failwith "BLW3")]]);;

let S2N_RFH_IN_NZ_GEN = prove
 (`!(idata:int64) (hwm:int32) (bk:int64) (bn:num).
     contained (idata,val hwm) (bk,bn) /\
     nonoverlapping (bk,bn) (word 0,1)
     ==> ~(~(hwm = word 0) /\ idata = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `hwm:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `nonoverlapping (idata:int64,val(hwm:int32)) (word 0,1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(bk:int64,bn:num)` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ONCE_REWRITE_TAC[S2N_RFH_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`idata:int64`; `val(hwm:int32)`; `0`] S2N_RFK_NONZERO) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `~(hwm:int32 = word 0)` THEN
      REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC];
    REWRITE_TAC[WORD_ADD_0]]);;

let S2N_RFH_BAD_NI = prove
 (`~s2n_blinding_ignored_gcc13_O2 (word 335544322)`,
  REWRITE_TAC[s2n_blinding_ignored_gcc13_O2] THEN BITBLAST_TAC);;

let S2N_RFH_BLOCK_IN_REGIONS_TAC bdv sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h:H)`,sv)) in
    let memtm = vsubst [bdv,`bd:int64`] `MEM (bd:int64,val(ball:int32)) (live
      (h:H))` in
    let mem = find_th (fun c -> c = memtm) in
    let th1 = CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model hr)) in
    let th2 = REWRITE_RULE[GSYM ALL_MEM] th1 in
    let th3 = SPEC (mk_pair(bdv,`val(ball:int32)`)) th2 in
    ASSUME_TAC(MP th3 mem));;

let S2N_RFH_BLOCK_FACTS2_TAC bdv sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h:H)`,sv)) in
    let memtm = vsubst [bdv,`bd:int64`] `MEM (bd:int64,val(ball:int32)) (live
      (h:H))` in
    let mem = find_th (fun c -> c = memtm) in
    let regs = el 0 (snd(strip_comb(concl model))) in
    let facts = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                                      Comb(Comb(Const(",",_),_),_))),r) ->
          r = regs
      | _ -> false) asl in
    let lem = SPECL [el 0 (snd(strip_comb(concl model)));
                     el 1 (snd(strip_comb(concl model)));
                     el 2 (snd(strip_comb(concl model)));
                     el 3 (snd(strip_comb(concl model)));
                     el 4 (snd(strip_comb(concl model)));
                     el 5 (snd(strip_comb(concl model)));
                     `h:H`; sv; bdv; `val(ball:int32)`]
                    S2N_RFH_BLOCK_NONOV2 in
    MAP_EVERY (fun (_,fth) ->
      let a,n = dest_pair(rand(rand(rator(concl fth)))) in
      let th = SPECL [a;n] lem in
      ASSUME_TAC(MP th (CONJ model (CONJ hr (CONJ mem fth)))))
     facts);;

let S2N_RFH_T2_BLW_TAC =
  FIRST_ASSUM(fun th -> match strip_comb(concl th) with
     (Const("s2n_blinding_contract_ek_gcc13_O2",_),args) ->
        LABEL_TAC "blw" (MATCH_MP S2N_RFH_BLW3 th)
   | _ -> failwith "T2_BLW");;

let S2N_RFH_BL_CALL6_TAC k =
  ABBREV_TAC
   (mk_eq(`ebl:int32`,
          S2N_RFK_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  W(fun (asl,w) ->
    let blw = snd(find (fun (n,_) -> n = "blw") asl) in
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    S2N_RFH_SUB6_TAC (S2N_RFH_DROP_MEM_TAC (fun _ -> true))
      (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, blw)
      (map (vsubst [sv,`s:armstate`])
        [`word_add (stackpointer:int64) (word 4616)`;
         `read X30 s`; `read SP s`; `ebl:int32`;
         `read (memory :> bytes64(word_add (conn:int64) (word 1712))) s`;
         `read (memory :> bytes32(word_add (conn:int64) (word 1744))) s`;
         `read (memory :> bytes8(word_add (conn:int64) (word 1748))) s`;
         `read (memory :> bytes32(cfg:int64)) s`;
         `read (memory :> bytes32(word_add (cfg:int64)
                                  (word s2n_config__max_blinding))) s`;
         `read (memory :> bytes32(word_add (conn:int64)
                                  (word s2n_connection__blinding))) s`;
         `read (memory :> bytes(ka:int64,kl:num)) s`;
         `bdata:int64`; `val(ball:int32)`]) k);;

let S2N_RFH_BL_CASEFACTS_TAC =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let nov = find_th (fun c ->
      c = `nonoverlapping (stackpointer:int64,4624) (word 0,1)`) in
    let guard = MP (SPECL [`stackpointer:int64`; `4624`; `4616`]
                          S2N_RFK_NONZERO)
                   (CONJ nov (EQT_ELIM(NUM_REDUCE_CONV `4616 < 4624`))) in
    let bnz = find_th (fun c ->
      c = `nonoverlapping (bdata:int64,val(ball:int32)) (word 0,1)`) in
    let cont = find_th (fun c ->
      c = `contained (idata:int64,val(ihwm:int32))
        (bdata:int64,val(ball:int32))`) in
    let innz = MP (SPECL [`idata:int64`; `ihwm:int32`; `bdata:int64`;
                          `val(ball:int32)`] S2N_RFH_IN_NZ_GEN)
                  (CONJ cont bnz) in
    MAP_EVERY ASSUME_TAC [guard; innz]);;

let S2N_RFH_T2_FREEZE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let kth = snd(find (fun (_,th) ->
      let c = concl th in
      is_imp c && not(is_forall(rand c)) &&
      (match strip_comb(rand c) with
         (Const("s2n_hmac_keyed_gcc13_O2",_),args) -> last args = s
       | _ -> false)) asl) in
    let fth = MATCH_MP S2N_RFK_KEYED_FROZEN kth in
    let reg = vsubst [s,`s:armstate`]
                `read (memory :> bytes(mac:int64,432)) (s:armstate)` in
    let mfact = snd(find (fun (_,th) -> concl th = mk_eq(reg,`macv:num`)) asl)
      in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in
      is_imp c && can (find_term ((=) `s2n_hmac_keyed_gcc13_O2`)) c))) THEN
    ASSUME_TAC (REWRITE_RULE[mfact] fth));;

let S2N_RFH_SW_NORM = prove
 (`!x:int64 sw. word_add x (word_add (word 4624) (word_neg (word (sw + 4624))))
   =
               word_sub x (word sw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_RFH_HDR2_B2 = CONV_RULE (DEPTH_CONV (REWR_CONV S2N_RFH_SW_NORM))
  S2N_RFH_HDR2_B;;

let s2n_rfh_main_subs6 =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_stuffer_reread", S2N_RFK_REREAD_TAC;
   layout "s2n_connection_apply_error_blinding", S2N_RFH_BL_CALL6_TAC];;

let S2N_RFH_MAIN_RUN6_TAC =
  S2N_RFK_RUN_TAC
   (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC,s2n_rfh_main_subs6) [];;

let S2N_RFH_SUB_LIST_ALL = prove
 (`!(l:A list). SUB_LIST(0,LENGTH l) l = l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; SUB_LIST_CLAUSES]);;

let S2N_RFH_BAD_CLOSE_TAC =
  REWRITE_TAC[ADD_CLAUSES; SUB_0; ARITH_RULE `!x. ~(5 + x < 5)`;
              ARITH_RULE `!x. 5 <= 5 + x`; S2N_RFH_SUB_LIST_ALL; LE_0] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_RFK_BLIND_NB_TAC; (ASM_REWRITE_TAC[] THEN NO_TAC);
         (EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN NO_TAC)];;

let S2N_RFH_STRIP_ND_TAC : thm_tactic =
  REPEAT_TCL (FIRST_TCL [CONJUNCTS_THEN; CHOOSE_THEN]) ASSUME_TAC;;

let S2N_RFH_PC_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_cond c &&
       can (find_term (fun t -> t = `read PC:armstate->int64`)) c then
      let p,_ = dest_cond c in
      ASM_CASES_TAC p THENL
       [S2N_RFH_STRIP_ND_TAC(REWRITE_RULE[ASSUME p] th);
        S2N_RFH_STRIP_ND_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)]
    else failwith "S2N_RFH_PC_COND_TAC");;

let S2N_RFH_FRAG_LIST_LEMMA = prove
 (`!(hb:byte list) (ub:byte list) (l:byte list) m x.
     LENGTH hb = 5 /\ LENGTH ub = x
     ==> APPEND ub (SUB_LIST(0,m) l) = SUB_LIST(5,x + m) (APPEND hb (APPEND ub
       l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `5 = LENGTH(hb:byte list) + 0` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_RFK_SUB_LIST_APPEND_RIGHT] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `x:num`)) THEN
  REWRITE_TAC[S2N_RFK_SUB_LIST_APPEND_0]);;

let S2N_RFH_HB_LEN = prove
 (`!(t:byte) (v:int16) (len:int16).
     LENGTH(CONS t (APPEND (tls_u16 v) (tls_u16 len))) = 5`,
  REWRITE_TAC[LENGTH; LENGTH_APPEND; LENGTH_TLS_U16] THEN ARITH_TAC);;

let S2N_RFH_OFF_CLOSE_TAC =
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && is_neg(lhand(concl th)) &&
       can (find_term ((=) `off:num`)) (concl th)
    then MATCH_MP_TAC th else failwith "off") THEN
  ASM_REWRITE_TAC[NOT_LT];;

let S2N_RFH_FRAG_TAC =
  S2N_RFH_SNAPSHOT_TAC `s24:armstate` THEN S2N_RFH_FINAL_TAC THEN
  EXISTS_TAC `m:num` THEN EXISTS_TAC `off:num` THEN
  EXISTS_TAC `hF:num` THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[ADD_SUB2; ARITH_RULE `!x. ~(5 + x < 5)`;
              ARITH_RULE `!a b. 5 + a < 5 + b <=> a < b`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RFH_FRAG_LIST_LEMMA THEN ASM_REWRITE_TAC[S2N_RFH_HB_LEN];
    EXISTS_TAC `hF:num` THEN ASM_REWRITE_TAC[];
    S2N_RFH_OFF_CLOSE_TAC];;

let S2N_RFH_VIEW_CONT = prove
 (`!(bd:int64) off n bn.
     off + n <= bn ==> contained (word_add bd (word off),n) (bd,bn)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add (bd:int64) (word off)) bd = word off`
  SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[LE_REFL]
    (ISPECL [`off:num`; `off:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
  ASM_ARITH_TAC);;

let S2N_RFH_ZX16_32 = prove
 (`!len:int16. val(word_zx len:int32) = val len`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_RFH_ARITH_VARS_TAC (extra:term list) =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="] in
  let ok tm = is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm)) in
  W(fun (asl,w) ->
    let vs = frees w @ extra in
    let sel = filter (fun (_,th) -> let c = concl th in
                ok c && subset (frees c) vs) asl in
    MAP_EVERY (MP_TAC o snd) sel THEN CONV_TAC ARITH_RULE);;

let S2N_RFH_TAIL_SPLIT_TAC =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_disj c && can (find_term ((=) `word(pc + 514296):int64`)) c
    then DISJ_CASES_THEN2 S2N_RFH_STRIP_ND_TAC S2N_RFH_STRIP_ND_TAC th
    else failwith "TAIL_SPLIT");;

let S2N_RFH_NI_TAC =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_imp c &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_blinding_ignored_gcc13_O2")) c
    then
      (if lhand c = `read PC s24 = word(pc + 514296)`
       then ASSUME_TAC(MP th (ASSUME `read PC s24 = word(pc + 514296)`))
       else if is_conj(lhand c) &&
               lhand(lhand c) = `read PC s24 = word(pc + 514296)`
       then ASSUME_TAC(MP th (CONJ (ASSUME (lhand(lhand c)))
                                   (ASSUME (rand(lhand c)))))
       else failwith "NI")
    else failwith "NI");;

let S2N_RFH_BL_CASEFACTS_GEN_TAC (idt:term) (hwt:term) =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let nov = find_th (fun c ->
      c = `nonoverlapping (stackpointer:int64,4624) (word 0,1)`) in
    let guard = MP (SPECL [`stackpointer:int64`; `4624`; `4616`]
                          S2N_RFK_NONZERO)
                   (CONJ nov (EQT_ELIM(NUM_REDUCE_CONV `4616 < 4624`))) in
    let bnz = find_th (fun c ->
      c = `nonoverlapping (bdata:int64,val(ball:int32)) (word 0,1)`) in
    let cont = find_th (fun c ->
      c = mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,
                          mk_pair(idt,mk_comb(`val:int32->num`,hwt))),
                  `(bdata:int64,val(ball:int32))`)) in
    let innz = MP (SPECL [idt; hwt; `bdata:int64`; `val(ball:int32)`]
                         S2N_RFH_IN_NZ_GEN)
                  (CONJ cont bnz) in
    MAP_EVERY ASSUME_TAC [guard; innz]);;

let S2N_RFH_BL_CALL7_TAC k =
  W(fun (asl,w) ->
    let blw = snd(find (fun (n,_) -> n = "blw") asl) in
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    S2N_RFH_SUB6_TAC (S2N_RFH_DROP_MEM_TAC (fun _ -> true))
      (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, blw)
      (map (vsubst [sv,`s:armstate`])
        [`word_add (stackpointer:int64) (word 4616)`;
         `read X30 s`; `read SP s`; `ebl:int32`;
         `read (memory :> bytes64(word_add (conn:int64) (word 1712))) s`;
         `read (memory :> bytes32(word_add (conn:int64) (word 1744))) s`;
         `ifl1:byte`;
         `read (memory :> bytes32(cfg:int64)) s`;
         `read (memory :> bytes32(word_add (cfg:int64)
                                  (word s2n_config__max_blinding))) s`;
         `read (memory :> bytes32(word_add (conn:int64)
                                  (word s2n_connection__blinding))) s`;
         `read (memory :> bytes(ka:int64,kl:num)) s`;
         `bdata:int64`; `val(ball:int32)`]) k);;

let S2N_RFH_VIEW_NONOV_TAC (idt:term) (hwt:term) =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let blk = `(bdata:int64,val(ball:int32))` in
    let view = mk_pair(idt,mk_comb(`val:int32->num`,hwt)) in
    let cont = find_th (fun c ->
      c = mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,view),blk)) in
    let ths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),y) when a = blk ->
          let th' = PURE_ONCE_REWRITE_RULE[S2N_RFH_NONOV_SYM] th in
          MP (ISPECL [view; y; blk] CONTAINED_NONOVERLAPPING) (CONJ cont th')
      | Comb(Comb(Const("nonoverlapping",_),y),b) when b = blk ->
          MP (ISPECL [view; y; blk] CONTAINED_NONOVERLAPPING) (CONJ cont th)
      | _ -> failwith "no") asl in
    MAP_EVERY (fun th -> ASSUME_TAC th THEN
                 ASSUME_TAC (REWRITE_RULE[NONOVERLAPPING_CLAUSES] th)) ths);;

let S2N_RFH_RET_SPLIT_TAC =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_disj c && can (find_term ((=) `OPEN:num->byte list->byte list->byte
      list->byte list->(byte list)option`)) c
    then DISJ_CASES_THEN2 S2N_RFH_STRIP_ND_TAC S2N_RFH_STRIP_ND_TAC th
    else failwith "RET_SPLIT");;

let S2N_RFH_C2_TAC =
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~bit 21 (cfl:int32) /\ ~(m = 0)`
      &&
       can (find_term ((=) `len:int16`)) (rand(concl th))
    then MP_TAC(MP th (ASSUME `~bit 21 (cfl:int32) /\ ~(m = 0)`))
    else failwith "c2") THEN ARITH_TAC;;

let S2N_RFH_SUB_LIST_HB = prove
 (`!(t:byte) (v:int16) (len:int16) (l:byte list) i n.
     SUB_LIST(5 + i,n) (APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) l) =
     SUB_LIST(i,n) l`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))`;
                 `l:byte list`; `i:num`; `n:num`]
         S2N_RFK_SUB_LIST_APPEND_RIGHT) THEN
  REWRITE_TAC[S2N_RFH_HB_LEN]);;

let S2N_RFH_SUB_LIST_HB0 = prove
 (`!(t:byte) (v:int16) (len:int16) (l:byte list) n.
     SUB_LIST(5,n) (APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) l) =
     SUB_LIST(0,n) l`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`t:byte`; `v:int16`; `len:int16`; `l:byte list`; `0`; `n:num`]
         S2N_RFH_SUB_LIST_HB) THEN REWRITE_TAC[ADD_CLAUSES]);;

let S2N_RFH_RET_FIN_TAC =
  S2N_RFH_SNAPSHOT_TAC `s24:armstate` THEN S2N_RFH_FINAL_TAC THEN
  EXISTS_TAC `m:num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC `hF:num` THEN
  TRY(EXISTS_TAC `0`) THEN
  REWRITE_TAC[ADD_SUB2; ARITH_RULE `!x. ~(5 + x < 5)`;
              ARITH_RULE `!a b. 5 + a < 5 + b <=> a < b`] THEN
  ASM_REWRITE_TAC[LE_REFL];;

let S2N_RFH_ARITH_BODY_TAC =
  S2N_RFH_ARITH_VARS_TAC [`hF:num`; `bsize:int32`; `m:num`; `off:num`;
                          `bwc:int32`; `brc:int32`; `iw:int32`; `ir:int32`];;

let S2N_RFH_EARLY_CLOSE_TAC =
  REPEAT CONJ_TAC THENL
   [S2N_RFH_ARITH_BODY_TAC;
    S2N_RFH_C2_TAC;
    DISJ1_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[S2N_RFK_NB_CODES];
      EXISTS_TAC `am':num` THEN REWRITE_TAC[] THEN EXISTS_TAC `am':num` THEN
      ASM_REWRITE_TAC[]];
    S2N_RFH_OFF_CLOSE_TAC];;

let S2N_RFH_OPEN_CLOSE_TAC =
  REPEAT CONJ_TAC THENL
   [S2N_RFH_ARITH_BODY_TAC;
    S2N_RFH_C2_TAC;
    DISJ2_TAC THEN EXISTS_TAC `pt:byte list` THEN EXISTS_TAC `am'':num` THEN
    REWRITE_TAC[S2N_RFH_SUB_LIST_HB0; S2N_RFH_SUB_LIST_HB;
                ARITH_RULE `!a b. (5 + a) - (5 + b) = a - b`] THEN
    ASM_REWRITE_TAC[];
    S2N_RFH_OFF_CLOSE_TAC];;

let S2N_RFH_KA_EQ_TAC =
  W(fun (asl,w) ->
    let l,r = dest_eq w in
    let ka_eq x = fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match lhand c with
         Comb(Comb(Const("read",_),cm),_) -> cm = `memory :>
           bytes(ka:int64,kl:num)`
       | _ -> false) in
    let th1 = snd(find (ka_eq l) asl) and th2 = snd(find (ka_eq r) asl) in
    ACCEPT_TAC(TRANS (SYM th1) th2));;

let S2N_RFH_HWC5_SEG1 = [
  S2N_RFH_STEP "nz"
   (S2N_RFH_NZ1632_TAC);
  S2N_RFH_STEP "shapeB"
   ((SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
      [DISCH_TAC THEN
       FIRST_ASSUM(fun th -> if is_imp(concl th) &&
           lhand(concl th) = `bdata:int64 = word 0` &&
           can (find_term ((=) `val(hwc:int32) < 5`)) (rand(concl th))
         then STRIP_ASSUME_TAC(MP th (ASSUME `bdata:int64 = word 0`))
         else failwith "HWC5_0") THEN
       UNDISCH_TAC `val(hwc:int32) < 5` THEN
       UNDISCH_TAC `val(hwc:int32) = 5` THEN ARITH_TAC;
       ALL_TAC] THEN
     FIRST_ASSUM(fun th -> if is_imp(concl th) &&
         lhand(concl th) = `~(bdata:int64 = word 0)` &&
         can (find_term ((=) `5 <= val(bsize:int32)`)) (rand(concl th))
       then STRIP_ASSUME_TAC(MP th (ASSUME `~(bdata:int64 = word 0)`))
       else failwith "HWC5_1")));
  S2N_RFH_STEP "hwcw"
   ((SUBGOAL_THEN `hwc:int32 = word 5` SUBST_ALL_TAC THENL
      [ONCE_REWRITE_TAC[GSYM WORD_VAL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     RULE_ASSUM_TAC(REWRITE_RULE[S2N_RFK_VAL5]) THEN
     REWRITE_TAC[S2N_RFK_VAL5] THEN
     SUBGOAL_THEN `hhwm:int32 = word 5` SUBST_ALL_TAC THENL
      [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
       CONV_TAC NUM_REDUCE_CONV THEN
       UNDISCH_TAC `5 <= val(hhwm:int32)` THEN
       UNDISCH_TAC `val(hhwm:int32) <= 5` THEN ARITH_TAC;
       ALL_TAC]));
  S2N_RFH_STEP "peer"
   ((S2N_RFK_PEER_FACTS_TAC THEN S2N_RFH_PEER_ALL_TAC));
  S2N_RFH_STEP "preserve"
   (S2N_RFH_T2_PRESERVE_TAC);
  S2N_RFH_STEP "init"
   ((ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC));
  S2N_RFH_STEP "freeze"
   (S2N_RFH_T2_FREEZE_TAC);
  S2N_RFH_STEP "snap"
   ((S2N_RFH_SNAPSHOT_TAC `s0:armstate`));
  S2N_RFH_STEP "block"
   ((S2N_RFH_BLOCK_FACTS_TAC `s0:armstate`));
  S2N_RFH_STEP "hbfacts"
   ((SUBGOAL_THEN `LENGTH(hb:byte list) = 5` ASSUME_TAC THENL
      [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
         lhand(concl th) =
         `read (memory :> bytelist(word_add conn (word 1624),5)) s0`)) THEN
       REWRITE_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC] THEN
      SUBGOAL_THEN `hb = CONS t (APPEND (tls_u16 v) (tls_u16 len))`
      ASSUME_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         can (find_term ((=) `tls_u16 len`)) (concl th))) THEN
       ASM_REWRITE_TAC[LENGTH_APPEND] THEN
       ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
       ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_REFL];
       ALL_TAC] THEN
      SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32) +
        val(iw:int32) - val(ir:int32)` ASSUME_TAC THENL
      [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
         rand(concl th) = `ub:byte list` &&
         lhand(concl th) = `read (memory :> bytelist(word_add (bdata:int64)
             (word(val(brc:int32) - (val(iw:int32) - val(ir:int32)))),
             val(bwc:int32) - val brc + val iw - val ir)) s0`)) THEN
       REWRITE_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC]));
  S2N_RFH_STEP "run1"
   (S2N_RFK_MAIN_RUN_TAC);
  S2N_RFH_STEP "pc1"
   ((S2N_PC_TAC[WORD_ZX_ZX_32_64]));
  S2N_RFH_STEP "run2"
   (S2N_RFK_MAIN_RUN_TAC);
  S2N_RFH_STEP "pc2"
   ((S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]));
  S2N_RFH_STEP "run3"
   ((S2N_RFK_RUN_TAC (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC,
     s2n_rfk_main_subs) [513704]));
  S2N_RFH_STEP "hdr2call"
   ((S2N_RFH_AUTOK (fun k ->
        S2N_RFH_SUB4_TAC (S2N_RFH_DROP_MEM_TAC (fun _ -> true))
          (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, S2N_RFH_HDR2_B2)
          (s2n_rfh_args S2N_RFH_HDR2_B2 t2_hdr2_alist) k)));
  S2N_RFH_STEP "pcond"
   (S2N_RFK_PC_COND_TAC);
  S2N_RFH_STEP "blw"
   (S2N_RFH_T2_BLW_TAC);
  S2N_RFH_STEP "cont"
   ((SUBGOAL_THEN `contained (idata:int64,val(ihwm:int32))
     (bdata:int64,val(ball:int32))` ASSUME_TAC THENL
      [ASM_CASES_TAC `val(isize:int32) = 0` THENL
        [SUBGOAL_THEN `val(ihwm:int32) = 0` SUBST1_TAC THENL
          [UNDISCH_TAC `val(ihwm:int32) <= val(isize:int32)` THEN
           ASM_REWRITE_TAC[] THEN ARITH_TAC;
           REWRITE_TAC[CONTAINED] THEN ARITH_TAC];
         FIRST_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) =
           `~(val(isize:int32) = 0)` &&
             can (find_term (fun u -> is_const u && fst(dest_const u) =
               "contained")) (rand(concl th)) then
             MP_TAC(MP th (ASSUME `~(val(isize:int32) = 0)`)) else failwith
               "cont") THEN
         REWRITE_TAC[CONTAINED] THEN
         UNDISCH_TAC `val(ihwm:int32) <= val(isize:int32)` THEN
         MESON_TAC[LT_TRANS; LTE_TRANS; LET_TRANS; LE_TRANS]];
       ALL_TAC]));
  S2N_RFH_STEP "snap24"
   ((S2N_RFH_SNAPSHOT_TAC `s24:armstate`));
  S2N_RFH_STEP "blockreg"
   ((S2N_RFH_BLOCK_IN_REGIONS_TAC `bdata:int64` `s24:armstate`));
  S2N_RFH_STEP "blockfacts"
   ((S2N_RFH_BLOCK_FACTS2_TAC `bdata:int64` `s24:armstate`));
  S2N_RFH_STEP "blockfilter"
   ((S2N_RFH_BLOCK_FILTER_TAC `bdata:int64` `s24:armstate`));
  S2N_RFH_STEP "casefacts"
   ((S2N_RFH_BL_CASEFACTS_TAC THEN ASSUME_TAC S2N_RFH_BAD_NI));
  S2N_RFH_STEP "steps"
   ((ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (25--26)));
  S2N_RFH_STEP "blcall6"
   ((S2N_RFH_BL_CALL6_TAC 27));
  S2N_RFH_STEP "run"
   (S2N_RFH_MAIN_RUN6_TAC);
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "wit"
   ((EXISTS_TAC `0` THEN EXISTS_TAC `0`));
  S2N_RFH_STEP "close"
   (S2N_RFH_BAD_CLOSE_TAC);
  S2N_RFH_STEP "split2"
   (S2N_RFH_PC_COND_TAC);
  S2N_RFH_STEP "frag"
   (S2N_RFH_FRAG_TAC);
  S2N_RFH_STEP "tailsplit"
   (S2N_RFH_TAIL_SPLIT_TAC);
  S2N_RFH_ROT 1;
  S2N_RFH_STEP "ni"
   (S2N_RFH_NI_TAC);
  S2N_RFH_STEP "abbrev"
   ((ABBREV_TAC `ebl = read (memory :> bytes32(word_add tlsb (word
     tls_s2n_errno))) s24` THEN
      ABBREV_TAC `ifl1 = read (memory :> bytes8(word_add conn (word
        s2n_connection__in__alloced))) s24`));
  S2N_RFH_STEP "offlen"
   ((SUBGOAL_THEN `off + val(len:int16) <= val(ball:int32)` ASSUME_TAC THENL
      [S2N_RFH_ARITH_VARS_TAC [`hF:num`; `m:num`; `off:num`; `bwc:int32`;
        `brc:int32`; `iw:int32`; `ir:int32`; `bsize:int32`; `ball:int32`;
        `len:int16`];
       ALL_TAC]));
  S2N_RFH_STEP "cont"
   ((SUBGOAL_THEN `contained (word_add (bdata:int64) (word off),
                               val(word_zx(len:int16):int32))
                              (bdata,val(ball:int32))` ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_RFH_VIEW_CONT THEN REWRITE_TAC[S2N_RFH_ZX16_32] THEN
       FIRST_ASSUM ACCEPT_TAC; ALL_TAC]));
  S2N_RFH_STEP "snap24"
   ((S2N_RFH_SNAPSHOT_TAC `s24:armstate`));
  S2N_RFH_STEP "blw"
   (S2N_RFH_T2_BLW_TAC);
  S2N_RFH_STEP "blockreg"
   ((S2N_RFH_BLOCK_IN_REGIONS_TAC `bdata:int64` `s24:armstate`));
  S2N_RFH_STEP "blockfacts"
   ((S2N_RFH_BLOCK_FACTS2_TAC `bdata:int64` `s24:armstate`));
  S2N_RFH_STEP "blockfilter"
   ((S2N_RFH_BLOCK_FILTER_TAC `bdata:int64` `s24:armstate`));
  S2N_RFH_STEP "casefacts"
   ((S2N_RFH_BL_CASEFACTS_GEN_TAC `word_add (bdata:int64) (word off)`
     `word_zx(len:int16):int32`));
  S2N_RFH_STEP "steps"
   ((ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (25--26)));
  S2N_RFH_STEP "viewnonov"
   ((S2N_RFH_VIEW_NONOV_TAC `word_add (bdata:int64) (word off)`
     `word_zx(len:int16):int32`));
  S2N_RFH_STEP "blcall7"
   ((S2N_RFH_BL_CALL7_TAC 27));
  S2N_RFH_STEP "run"
   (S2N_RFH_MAIN_RUN6_TAC);
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "wit"
   ((EXISTS_TAC `m:num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC `hF:num` THEN
     EXISTS_TAC `0`));
  S2N_RFH_STEP "simp"
   ((REWRITE_TAC[ADD_SUB2; ARITH_RULE `!x. ~(5 + x < 5)`;
                  ARITH_RULE `!a b. 5 + a < 5 + b <=> a < b`] THEN
      ASM_REWRITE_TAC[LE_REFL]));
  S2N_RFH_STEP "conjs"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "c1"
   ((S2N_RFH_ARITH_VARS_TAC [`hF:num`; `bsize:int32`; `m:num`; `off:num`;
     `bwc:int32`; `brc:int32`; `iw:int32`; `ir:int32`]));
  S2N_RFH_STEP "c2"
   ((DISCH_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if is_imp(concl th) && lhand(concl th) = `~bit 21 (cfl:int32) /\ ~(m =
          0)` &&
           can (find_term ((=) `len:int16`)) (rand(concl th))
        then MP_TAC(MP th (ASSUME `~bit 21 (cfl:int32) /\ ~(m = 0)`))
        else failwith "c2") THEN ARITH_TAC));
  S2N_RFH_STEP "disj"
   ((DISJ1_TAC THEN REPEAT CONJ_TAC));
  S2N_RFH_STEP "nb"
   (S2N_RFK_BLIND_NB_TAC);
  S2N_RFH_STEP "wa"
   ((FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
         can (find_term ((=) `ifl1:byte`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN BITBLAST_TAC));
  S2N_RFH_STEP "am"
   ((EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `am':num` THEN
     ASM_REWRITE_TAC[]));
  S2N_RFH_STEP "off"
   (S2N_RFH_OFF_CLOSE_TAC);
  S2N_RFH_STEP "retsplit"
   (S2N_RFH_RET_SPLIT_TAC);
  S2N_RFH_STEP "early"
   ((S2N_RFH_RET_FIN_TAC THEN S2N_RFH_EARLY_CLOSE_TAC));
  S2N_RFH_STEP "open"
   ((S2N_RFH_RET_FIN_TAC THEN S2N_RFH_OPEN_CLOSE_TAC));
  S2N_RFH_STEP "kaeq"
   (S2N_RFH_KA_EQ_TAC);
  ];;

let S2N_RFH_HWC5_STEPS = S2N_RFH_HWC5_SEG1;;

let S2N_RFH_T2_FREEZE2_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let kth = snd(find (fun (_,th) ->
      let c = concl th in
      is_imp c && not(is_forall(rand c)) &&
      (match strip_comb(rand c) with
         (Const("s2n_hmac_keyed_gcc13_O2",_),args) -> last args = s
       | _ -> false)) asl) in
    let fth = MATCH_MP S2N_RFK_KEYED_FROZEN kth in
    let reg = vsubst [s,`s:armstate`]
                `read (memory :> bytes(mac:int64,432)) (s:armstate)` in
    let mfact = snd(find (fun (_,th) -> concl th = mk_eq(reg,`macv:num`)) asl)
      in
    ASSUME_TAC (REWRITE_RULE[mfact] fth));;

let S2N_RFH_AEAD_GHOST_TAC =
  W(fun (asl,w) ->
    let imp = snd(find (fun (_,th) ->
      let c = concl th in
      is_imp c && lhand c = `~(c:int64 = word(pc + 1017784))` &&
      can (find_term (fun t -> t = `s0:armstate`)) c) asl) in
    let reads = setify(find_terms (fun t ->
        match t with
          Comb(Comb(Const("read",_),_),s) -> s = `s0:armstate`
        | _ -> false) (concl imp)) in
    let idx = zip (0 -- (length reads - 1)) reads in
    MAP_EVERY (fun (i,t) ->
      let v = mk_var("cg" ^ string_of_int i,type_of t) in
      ABBREV_TAC (mk_eq(v,t))) idx);;

let S2N_RFH_AEAD_RESTORE_TAC (sv:term) =
  W(fun (asl,w) ->
    let is_cg t = (match t with
                     Var(n,_) -> String.length n > 2 && String.sub n 0 2 = "cg"
                   | _ -> false) in
    let is_read t = (match t with
                       Comb(Comb(Const("read",_),_),_) -> true | _ -> false) in
    let imp = snd(find (fun (_,th) ->
      let c = concl th in
      is_imp c && lhand c = `~(c:int64 = word(pc + 1017784))` &&
      not(can (find_term is_read) c) &&
      can (find_term is_cg) c) asl) in
    let gs = filter is_cg (frees (concl imp)) in
    let subs = map (fun g ->
      let th = snd(find (fun (_,th) ->
        let c = concl th in
        is_eq c && rand c = g &&
        (match lhand c with
           Comb(Comb(Const("read",_),_),s) -> s = sv
         | _ -> false)) asl) in
      (lhand(concl th),g)) gs in
    let tgt = vsubst subs (concl imp) in
    SUBGOAL_THEN tgt ASSUME_TAC THENL
     [DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY(FIRST_ASSUM(fun th ->
        if is_imp(concl th) &&
           lhand(concl th) = `~(c:int64 = word(pc + 1017784))` &&
           not(can (find_term is_read) (concl th)) &&
           can (find_term is_cg) (concl th)
        then ACCEPT_TAC(MP th (ASSUME `~(c:int64 = word(pc + 1017784))`))
        else failwith "AEAD_RESTORE"));
      ALL_TAC]);;

let S2N_RFH_LT5_LEN_TAC =
  SUBGOAL_THEN `LENGTH(hb:byte list) = val(hwc:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
       lhand(concl th) =
       `read (memory :> bytelist(word_add (conn:int64) (word 1624),
                                 val(hwc:int32))) s0` &&
       rand(concl th) = `hb:byte list`)) THEN
    REWRITE_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
   ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
       lhand(concl th) =
       `read (memory :> bytelist(word_add (bdata:int64) (word(val(brc:int32))),
                                 val(bwc:int32) - val brc)) s0` &&
       rand(concl th) = `ub:byte list`)) THEN
    REWRITE_TAC[S2N_RFK_LENGTH_BYTELIST]; ALL_TAC];;

let S2N_RFH_PFX_B = s2n_rfh_bottom S2N_RFH_PFX;;

let S2N_RFH_PFX_B2 = CONV_RULE (DEPTH_CONV (REWR_CONV S2N_RFH_SW_NORM))
  S2N_RFH_PFX_B;;

let t2_pfx_alist =
  ["ic",`iw:int32`; "x19_0",`x19_init:int64`; "x20_0",`x20_init:int64`;
   "x21_0",`x21_init:int64`; "x22_0",`x22_init:int64`;
   "x23_0",`x23_init:int64`; "x29_0",`x29_init:int64`];;

let S2N_RFH_COND_ON_TAC (p:term) =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_cond c && fst(dest_cond c) = p then
      ASM_CASES_TAC p THENL
       [S2N_RFH_STRIP_ND_TAC(REWRITE_RULE[ASSUME p] th);
        S2N_RFH_STRIP_ND_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)]
    else failwith "S2N_RFH_COND_ON_TAC");;

let S2N_RFH_INC_COMMON_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `w = val(bwc:int32) + m`)) THEN
  S2N_RFH_SNAPSHOT_TAC `s1:armstate` THEN S2N_RFH_FINAL_TAC THEN
  SUBGOAL_THEN `!k. val(hwc:int32) + (val(bwc:int32) - val(brc:int32) +
    val(iw:int32) - val iw) + k = val hwc + val bwc - val brc + k` ASSUME_TAC
    THENL
   [GEN_TAC THEN S2N_RFH_ARITH_VARS_TAC [`bwc:int32`; `brc:int32`; `hwc:int32`;
     `iw:int32`; `k:num`]; ALL_TAC] THEN
  EXISTS_TAC `m:num` THEN EXISTS_TAC `0` THEN EXISTS_TAC `0` THEN
  EXISTS_TAC `val(bwc:int32) + m` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `hh:num` THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_RFH_INC_A_TAC =
  S2N_RFH_INC_COMMON_TAC THEN
  EXISTS_TAC `hq:num` THEN
  MP_TAC(ASSUME `hq <= val (if bdata:int64 = word 0 then word 16384:int32 else
    (bsize:int32))`) THEN
  REWRITE_TAC[ASSUME `bdata:int64 = word 0`; COND_CLAUSES; VAL_WORD;
    DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

let S2N_RFH_INC_B_TAC =
  S2N_RFH_INC_COMMON_TAC THEN
  EXISTS_TAC `hq:num` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(REWRITE_RULE[ASSUME `~(bdata:int64 = word 0)`; COND_CLAUSES]
      (ASSUME `hq <= val (if bdata:int64 = word 0 then word 16384:int32 else
        (bsize:int32))`)) THEN
    REWRITE_TAC[];
    REWRITE_TAC[]];;

let S2N_RFH_SIDE_X_TAC (extra:thm list) =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC extra THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

let S2N_RFH_SUB4X_TAC (extra:thm list) (hook:term->tactic) (execth,subth) =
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
    S2N_RFH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL; PAIRWISE;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth] @ extra) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_RFH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_RFH_SIDE_X_TAC extra; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC extra THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN s2n_rfh_tm "rebased" THEN
    hook sv THEN s2n_rfh_tm "hooked" THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN s2n_rfh_tm "updated" THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_RFH_SNAPSHOT_TAC sv') THEN s2n_rfh_tm "snapshotted" THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_RFH_ALL_CONT_UPD = prove
 (`!(f:A->num) (g:A->num) (x:A) l.
     ALL (\b. f b = g b) (FILTER (\b. ~(b = x)) l)
     ==> ALL (\b. f b = (if b = x then f x else g b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN STRIP_TAC THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `b:A = x` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[]);;

let S2N_RFH_INP_COMPOSE = prove
 (`!(l:A list) m1 m2.
     m1 + m2 <= LENGTH l
     ==> SUB_LIST(m2,LENGTH(SUB_LIST(m1,LENGTH l - m1) l) - m2)
                 (SUB_LIST(m1,LENGTH l - m1) l) =
         SUB_LIST(m1 + m2,LENGTH l - (m1 + m2)) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(m1,LENGTH(l:A list) - m1) l) = LENGTH l - m1`
   SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A list`; `m1:num`; `LENGTH(l:A list) - m1`; `m2:num`;
                 `(LENGTH(l:A list) - m1) - m2`] S2N_RFK_SUB_LIST_SUB_LIST)
                   THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `LENGTH(l:A list) - m1 - m2 = LENGTH l - (m1 + m2)`
   SUBST1_TAC THENL [ARITH_TAC; REFL_TAC]);;

let S2N_RFH_LENGTH_INP = prove
 (`!(l:A list) m. m <= LENGTH l
                  ==> LENGTH(SUB_LIST(m,LENGTH l - m) l) = LENGTH l - m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN ARITH_TAC);;

let S2N_RFH_SUB_LIST_TAKE2 = prove
 (`!(l:A list) m1 m2.
     m1 + m2 <= LENGTH l
     ==> SUB_LIST (0,m2) (SUB_LIST (m1,LENGTH l - m1) l) = SUB_LIST (m1,m2) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `m1:num`; `LENGTH (l:A list) - m1`; `0`;
                 `m2:num`] S2N_RFK_SUB_LIST_SUB_LIST) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let S2N_RFH_SUB_LIST_SPLIT0 = prove
 (`!(l:A list) m1 m2.
     SUB_LIST (0,m1 + m2) l = APPEND (SUB_LIST (0,m1) l) (SUB_LIST (m1,m2) l)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `m1:num`; `m2:num`; `0`] SUB_LIST_SPLIT) THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let S2N_RFH_SUB_LIST_APPEND_SPLIT = prove
 (`!(w:A list) (q:A list) x m2.
     LENGTH w = 5 + x
     ==> SUB_LIST (5,x + m2) (APPEND w q) =
         APPEND (SUB_LIST (5,x) w) (SUB_LIST (0,m2) q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SUB_LIST (5 + x,m2) (APPEND (w:A list) q) = SUB_LIST (0,m2) q`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`w:A list`; `q:A list`; `0`; `m2:num`]
           S2N_RFK_SUB_LIST_APPEND_RIGHT) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `SUB_LIST (5,x) (APPEND (w:A list) q) = SUB_LIST (5,x) w`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFK_SUB_LIST_APPEND_LEFT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`APPEND (w:A list) q`; `x:num`; `m2:num`; `5`]
         SUB_LIST_SPLIT) THEN
  ASM_REWRITE_TAC[]);;

let S2N_RFH_STREAM_COMPOSE = prove
 (`!(hb:A list) (ub:A list) (l:A list) m1 m2 x.
     LENGTH hb + LENGTH ub + m1 = 5 + x /\ m1 + m2 <= LENGTH l
     ==> APPEND (SUB_LIST (5,x) (APPEND hb (APPEND ub (SUB_LIST (0,m1) l))))
                (SUB_LIST (0,m2) (SUB_LIST (m1,LENGTH l - m1) l)) =
         SUB_LIST (5,x + m2) (APPEND hb (APPEND ub (SUB_LIST (0,m1 + m2) l)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S2N_RFH_SUB_LIST_TAKE2] THEN
  REWRITE_TAC[S2N_RFH_SUB_LIST_SPLIT0; GSYM APPEND_ASSOC] THEN
  SUBGOAL_THEN `LENGTH(APPEND (APPEND (hb:A list) ub) (SUB_LIST (0,m1) (l:A
    list))) = 5 + x`
   ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`APPEND (APPEND (hb:A list) ub) (SUB_LIST (0,m1) (l:A list))`;
                 `SUB_LIST (m1,m2) (l:A list)`; `x:num`; `m2:num`]
         S2N_RFH_SUB_LIST_APPEND_SPLIT) THEN
  ASM_REWRITE_TAC[APPEND_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `m1:num`; `m2:num`; `0`; `m2:num`]
         S2N_RFK_SUB_LIST_SUB_LIST) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[ADD_CLAUSES] THEN
  MESON_TAC[]);;

let S2N_RFH_SUB_LIST_FULL1 = prove
 (`!(w:A list) (r:A list) x len.
     LENGTH w = 5 + x
     ==> SUB_LIST (0,len) (APPEND (SUB_LIST (5,x) w) r) =
         SUB_LIST (5,len) (APPEND w r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST (5,x) (w:A list)) = x` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `x <= len` THENL
   [SUBGOAL_THEN `SUB_LIST (5,len) (APPEND (w:A list) r) =
                  APPEND (SUB_LIST (5,x) w) (SUB_LIST (0,len - x) r)`
                    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`w:A list`; `r:A list`; `x:num`; `len - x`]
             S2N_RFH_SUB_LIST_APPEND_SPLIT) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x + (len - x) = len` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    MP_TAC(ISPECL [`SUB_LIST (5,x) (w:A list)`; `r:A list`; `len - x`]
           S2N_RFK_SUB_LIST_APPEND_0) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x + (len - x) = len` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `SUB_LIST (5,len) (APPEND (w:A list) r) = SUB_LIST (5,len) w`
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_RFK_SUB_LIST_APPEND_LEFT THEN ASM_ARITH_TAC; ALL_TAC]
       THEN
    SUBGOAL_THEN `SUB_LIST (0,len) (APPEND (SUB_LIST (5,x) (w:A list)) r) =
                  SUB_LIST (0,len) (SUB_LIST (5,x) w)` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_RFK_SUB_LIST_APPEND_LEFT THEN ASM_ARITH_TAC; ALL_TAC]
       THEN
    MP_TAC(ISPECL [`w:A list`; `5`; `x:num`; `0`; `len:num`]
           S2N_RFK_SUB_LIST_SUB_LIST) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;

let S2N_RFH_STREAM_FULL = prove
 (`!(hb:A list) (ub:A list) (l:A list) m1 x len.
     LENGTH hb + LENGTH ub + m1 = 5 + x /\ m1 <= LENGTH l
     ==> SUB_LIST (0,len)
           (APPEND (SUB_LIST (5,x)
                     (APPEND hb (APPEND ub (SUB_LIST (0,m1) l))))
                   (SUB_LIST (m1,LENGTH l - m1) l)) =
         SUB_LIST (5,len) (APPEND hb (APPEND ub l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(APPEND (hb:A list) (APPEND ub (SUB_LIST (0,m1) (l:A
    list)))) =
                5 + x` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC]
     THEN
  SUBGOAL_THEN `APPEND (hb:A list) (APPEND ub (l:A list)) =
                APPEND (APPEND hb (APPEND ub (SUB_LIST (0,m1) l)))
                       (SUB_LIST (m1,LENGTH l - m1) l)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[SUB_LIST_TOPSPLIT]; ALL_TAC]
      THEN
  MATCH_MP_TAC S2N_RFH_SUB_LIST_FULL1 THEN ASM_REWRITE_TAC[]);;

let S2N_RFH_STREAM_FRAG = prove
 (`!(hb:A list) (ub:A list) (l:A list) m1 m2 x.
     LENGTH hb + LENGTH ub + m1 = 5 + x /\ m1 + m2 <= LENGTH l
     ==> APPEND (SUB_LIST (5,x) (APPEND hb (APPEND ub (SUB_LIST (0,m1) l))))
                (SUB_LIST (0,m2) (SUB_LIST (m1,LENGTH l - m1) l)) =
         SUB_LIST (5,x + m2) (APPEND hb (APPEND ub l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`hb:A list`; `ub:A list`; `l:A list`; `m1:num`; `m2:num`;
                 `x:num`] S2N_RFH_STREAM_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[APPEND_ASSOC] THEN
  MP_TAC(ISPECL [`APPEND (hb:A list) ub`; `l:A list`; `m1 + m2`; `5`; `x + m2`]
         S2N_RFK_SUB_LIST_PREFIX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[]);;

let S2N_RFH_SUB_LIST_DROP5 = prove
 (`!(w:A list) (r:A list) x p n.
     LENGTH w = 5 + x
     ==> SUB_LIST (5 + p,n) (APPEND w r) =
         SUB_LIST (p,n) (APPEND (SUB_LIST (5,x) w) r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:A list`; `5`] SUB_LIST_TOPSPLIT) THEN
  ASM_REWRITE_TAC[ADD_SUB2] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN
  MP_TAC(ISPECL [`SUB_LIST (0,5) (w:A list)`;
                 `APPEND (SUB_LIST (5,x) (w:A list)) r`; `p:num`; `n:num`]
         S2N_RFK_SUB_LIST_APPEND_RIGHT) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST (0,5) (w:A list)) = 5` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_RFH_STREAM_DROP = prove
 (`!(hb:A list) (ub:A list) (l:A list) m x p n.
     LENGTH hb + LENGTH ub + m = 5 + x /\ m <= LENGTH l
     ==> SUB_LIST (5 + p,n) (APPEND hb (APPEND ub l)) =
         SUB_LIST (p,n)
           (APPEND (SUB_LIST (5,x)
                     (APPEND hb (APPEND ub (SUB_LIST (0,m) l))))
                   (SUB_LIST (m,LENGTH l - m) l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(APPEND (hb:A list) (APPEND ub (SUB_LIST (0,m) (l:A
    list)))) =
                5 + x` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC]
     THEN
  SUBGOAL_THEN `APPEND (hb:A list) (APPEND ub (l:A list)) =
                APPEND (APPEND hb (APPEND ub (SUB_LIST (0,m) l)))
                       (SUB_LIST (m,LENGTH l - m) l)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[SUB_LIST_TOPSPLIT]; ALL_TAC]
      THEN
  MATCH_MP_TAC S2N_RFH_SUB_LIST_DROP5 THEN ASM_REWRITE_TAC[]);;

let S2N_RFH_LT5B_FACTS_TAC =
  ASSUME_TAC(REWRITE_RULE[ASSUME `~(bdata:int64 = word 0)`; COND_CLAUSES]
    (ASSUME `hF <= val (if bdata:int64 = word 0 then word 16384:int32 else
      (bsize:int32))`)) THEN
  SUBGOAL_THEN `5 <= wcF /\ wcF < 2 EXP 32 /\ hF < 2 EXP 32 /\ rcF < 2 EXP 32`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    S2N_RFH_ARITH_VARS_TAC [`rcF:num`; `wcF:num`; `hF:num`; `bsize:int32`];
    ALL_TAC] THEN
  MP_TAC(MP (SPEC `wcF:num` S2N_RFK_VAL_WORD32) (ASSUME `wcF < 2 EXP 32`)) THEN
  MP_TAC(MP (SPEC `hF:num` S2N_RFK_VAL_WORD32) (ASSUME `hF < 2 EXP 32`)) THEN
  MP_TAC(MP (SPEC `rcF:num` S2N_RFK_VAL_WORD32) (ASSUME `rcF < 2 EXP 32`)) THEN
  MP_TAC(MP (SPEC `5` S2N_RFK_VAL_WORD32) (ARITH_RULE `5 < 2 EXP 32`)) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `wcF - 5 = (val(hwc:int32) + val(bwc:int32) - val(brc:int32) +
    m) - 5`
   ASSUME_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC [`rcF:num`; `wcF:num`; `m:num`; `hwc:int32`;
                            `bwc:int32`; `brc:int32`]; ALL_TAC];;

let S2N_RFH_PCNORM_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `513616 + 88`)) (concl th)
    then PURE_REWRITE_RULE[ARITH_RULE `513616 + 88 = 513704`] th else th);;

let S2N_RFH_LT5B_BL_TAC =
  W(fun (asl,w) ->
    let th33 = snd(find (fun (_,th) ->
       match concl th with
         Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),cm),s)),_) ->
           s = `s1:armstate` &&
           can (find_term ((=) `wcF - rcF`)) cm &&
           can (find_term (fun t -> is_const t &&
                  fst(dest_const t) = "bytelist")) cm
       | _ -> false) asl) in
    let e1 = snd(find (fun (_,th) -> concl th =
      `wcF - 5 = (val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) - 5`)
        asl) in
    ASSUME_TAC(REWRITE_RULE[ASSUME `~(bdata:int64 = word 0)`; COND_CLAUSES;
                            ASSUME `rcF = 5`; e1] th33));;

let S2N_RFH_NCONT2_TAC =
  SUBGOAL_THEN `!b:int64#num. ~(b = (bdata:int64,val(ball:int32))) ==>
                   (cont2:int64#num->num) b = (cont:int64#num->num) b`
                     ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "cont2" THEN BETA_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC];;

let t2_hdr2_alist_lt5B =
  ["bd",`bdata:int64`; "bsz",`bsize:int32`; "ball",`ball:int32`;
   "brc",`word rcF:int32`; "bwc",`word wcF:int32`; "bhwm",`word hF:int32`;
   "ubb",`SUB_LIST (5,(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) -
     5)
           (APPEND hb (APPEND ub (SUB_LIST (0,m) ((inp:num->byte list) st))))`;
   "ir",`iw:int32`; "ucnt",`wcF - rcF`; "st",`st1:num`;
   "wb",`word_add wb (word m):int64`;
   "fz",`macv:num`;
   "cont",`cont2:int64#num->num`;
   "x29v",`x29_init:int64`; "x30v",`returnaddress:int64`;
   "x19v",`x19_init:int64`; "x20v",`x20_init:int64`;
   "x21v",`x21_init:int64`; "x22v",`x22_init:int64`];;

let hdr2y = S2N_RFH_SUB4X_TAC [SUB_REFL; SUB_0; LE_0; ADD_CLAUSES];;

let S2N_RFH_LB_SEG1 = [
  S2N_RFH_STEP "hwclt5"
   ((SUBGOAL_THEN `val(hwc:int32) < 5` ASSUME_TAC THENL
      [UNDISCH_TAC `~(val(hwc:int32) = 5)` THEN
       UNDISCH_TAC `val(hwc:int32) <= val(hhwm:int32)` THEN
       UNDISCH_TAC `val(hhwm:int32) <= 5` THEN ARITH_TAC; ALL_TAC]));
  S2N_RFH_STEP "nz"
   (S2N_RFH_NZ1632_TAC);
  S2N_RFH_STEP "ireq"
   ((FIRST_X_ASSUM(fun th ->
        if concl th = `val(hwc:int32) < 5 ==> ir:int32 = iw` then
          SUBST_ALL_TAC(MP th (ASSUME `val(hwc:int32) < 5`))
        else failwith "ireq")));
  S2N_RFH_STEP "preserve"
   (S2N_RFH_T2_PRESERVE_TAC);
  S2N_RFH_STEP "init"
   ((ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC));
  S2N_RFH_STEP "freeze"
   (S2N_RFH_T2_FREEZE2_TAC);
  S2N_RFH_STEP "snap"
   ((S2N_RFH_SNAPSHOT_TAC `s0:armstate`));
  S2N_RFH_STEP "shapeA"
   ((SUBGOAL_THEN `bdata:int64 = word 0 ==> bsize:int32 = word 0 /\ ball:int32
     = word 0 /\ ~bit 2 (bfl:byte) /\ bit 1 bfl` ASSUME_TAC THENL
      [DISCH_TAC THEN
       FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
           lhand(concl th) = `bdata:int64 = word 0` &&
           can (find_term ((=) `val(len:int16) <= 16384`)) (rand(concl th))
         then STRIP_ASSUME_TAC(MP th (ASSUME `bdata:int64 = word 0`))
         else failwith "SHAPEA") THEN ASM_REWRITE_TAC[];
       ALL_TAC]));
  S2N_RFH_STEP "shapeB"
   ((SUBGOAL_THEN `~(bdata:int64 = word 0) ==> MEM (bdata,val(ball:int32))
     (live (h:H)) /\ val(bsize:int32) <= val ball /\ val bdata + val bsize < 2
     EXP 64 /\ 5 <= val bsize` ASSUME_TAC THENL
      [DISCH_TAC THEN
       FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
           lhand(concl th) = `~(bdata:int64 = word 0)` &&
           can (find_term ((=) `val(len:int16) <= val(bsize:int32)`))
             (rand(concl th))
         then STRIP_ASSUME_TAC(MP th (ASSUME `~(bdata:int64 = word 0)`))
         else failwith "SHAPEB") THEN ASM_REWRITE_TAC[];
       ALL_TAC]));
  S2N_RFH_STEP "ubnorm"
   ((FIRST_X_ASSUM(fun th ->
        let c = concl th in
        if is_eq c && rand c = `ub:byte list` &&
           (match lhand c with
              Comb(Comb(Const("read",_),cm),_) ->
                can (find_term ((=) `val(iw:int32) - val(iw:int32)`)) cm
            | _ -> false)
        then ASSUME_TAC(REWRITE_RULE[SUB_REFL; SUB_0; ADD_CLAUSES] th)
        else failwith "ubnorm")));
  S2N_RFH_STEP "aeadghost"
   (S2N_RFH_AEAD_GHOST_TAC);
  S2N_RFH_STEP "lenfacts"
   (S2N_RFH_LT5_LEN_TAC);
  S2N_RFH_STEP "pfxcall"
   ((S2N_RFH_SUB4_TAC (S2N_RFH_DROP_MEM_TAC (fun _ -> true))
        (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, S2N_RFH_PFX_B2)
        (s2n_rfh_args S2N_RFH_PFX_B2 t2_pfx_alist) 1));
  S2N_RFH_STEP "split-alloc"
   (S2N_RFH_PC_COND_TAC);
  S2N_RFH_ROT 1;
  S2N_RFH_STEP "split-c1"
   (S2N_RFH_PC_COND_TAC);
  S2N_RFH_STEP "shape"
   ((S2N_RFH_COND_ON_TAC `bdata:int64 = word 0`));
  S2N_RFH_STEP "incA"
   (S2N_RFH_INC_A_TAC);
  S2N_RFH_STEP "incB"
   (S2N_RFH_INC_B_TAC);
  S2N_RFH_ROT 1;
  S2N_RFH_STEP "alloc-snap"
   ((S2N_RFH_SNAPSHOT_TAC `s1:armstate`));
  S2N_RFH_STEP "alloc-final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "shape"
   ((S2N_RFH_COND_ON_TAC `bdata:int64 = word 0`));
  S2N_RFH_ROT 1;
  S2N_RFH_STEP "snap1"
   ((S2N_RFH_SNAPSHOT_TAC `s1:armstate`));
  S2N_RFH_STEP "ab1"
   ((ABBREV_TAC `st1 = read (memory :> bytes(io,iol)) s1`));
  S2N_RFH_STEP "shapeBfacts"
   ((FIRST_ASSUM(fun th -> if is_imp(concl th) &&
           lhand(concl th) = `~(bdata:int64 = word 0)` &&
           can (find_term ((=) `val(len:int16) <= val(bsize:int32)`))
             (rand(concl th))
         then STRIP_ASSUME_TAC(MP th (ASSUME `~(bdata:int64 = word 0)`))
         else failwith "SHAPEB")));
  S2N_RFH_STEP "lt5facts"
   (S2N_RFH_LT5B_FACTS_TAC);
  S2N_RFH_STEP "pcnorm"
   (S2N_RFH_PCNORM_TAC);
  S2N_RFH_STEP "aeadrestore"
   ((S2N_RFH_AEAD_RESTORE_TAC `s1:armstate`));
  S2N_RFH_STEP "blrestate"
   (S2N_RFH_LT5B_BL_TAC);
  S2N_RFH_STEP "ctb"
   ((ABBREV_TAC `ctb = read (memory :> bytes(bdata,val(ball:int32))) s1`));
  S2N_RFH_STEP "contall"
   ((W(fun (asl,w) ->
       let flt = snd(find (fun (_,th) ->
          concl th = `ALL (\blk. read (memory :> bytes blk) s1 =
            (cont:int64#num->num) blk)
                       (FILTER (\b. ~(b = (bdata:int64,val(ball:int32)))) (live
                         (h:H)))`) asl) in
       let ctbth = snd(find (fun (_,th) ->
          concl th = `read (memory :> bytes(bdata:int64,val(ball:int32))) s1 =
            ctb`) asl) in
       let th = BETA_RULE(ISPECL [`\blk:int64#num. read (memory :> bytes blk)
         s1`;
                                  `cont:int64#num->num`;
                                  `(bdata:int64,val(ball:int32))`;
                                  `(live (h:H)):(int64#num)list`]
                                    S2N_RFH_ALL_CONT_UPD) in
       ASSUME_TAC(REWRITE_RULE[ctbth] (MP th flt)))));
  S2N_RFH_STEP "cont2"
   ((ABBREV_TAC `cont2 = \b:int64#num. if b = (bdata:int64,val(ball:int32))
     then ctb
                                         else (cont:int64#num->num) b`));
  S2N_RFH_STEP "contall2"
   ((SUBGOAL_THEN `ALL (\blk. read (memory :> bytes blk) s1 =
     (cont2:int64#num->num) blk)
                        (live (h:H))` ASSUME_TAC THENL
      [EXPAND_TAC "cont2" THEN BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC]));
  S2N_RFH_STEP "filt2"
   ((SUBGOAL_THEN `ALL (\blk. read (memory :> bytes blk) s1 =
     (cont2:int64#num->num) blk)
                        (FILTER (\b. ~(b = (bdata:int64,val(ball:int32))))
                          (live (h:H)))`
                   ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_RFH_ALL_FILTER_GEN THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC]));
  S2N_RFH_STEP "ncont2"
   (S2N_RFH_NCONT2_TAC);
  S2N_RFH_STEP "snap2"
   ((S2N_RFH_SNAPSHOT_TAC `s1:armstate`));
  S2N_RFH_STEP "hdr2call"
   ((S2N_RFH_AUTOK (fun k ->
        hdr2y (S2N_RFH_DROP_MEM_TAC (fun _ -> true))
          (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, S2N_RFH_HDR2_B2)
          (s2n_rfh_args S2N_RFH_HDR2_B2 t2_hdr2_alist_lt5B) k)));
  ];;

let S2N_RFH_ALL_FILTER_CONT2 = prove
 (`!(f:A->num) (g:A->num) (h:A->num) (x:A) l.
     (!b. ~(b = x) ==> h b = g b) /\
     ALL (\b. f b = h b) (FILTER (\b. ~(b = x)) l)
     ==> ALL (\b. f b = g b) (FILTER (\b. ~(b = x)) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  STRIP_TAC THEN X_GEN_TAC `b:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_RFH_C2B_TAC =
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~bit 21 (cfl:int32) /\ ~(m = 0)`
      &&
       rand(concl th) = `(wcF:num) = rcF`
    then MP_TAC(MP th (ASSUME `~bit 21 (cfl:int32) /\ ~(m = 0)`))
    else failwith "c2b") THEN
  S2N_RFH_ARITH_VARS_TAC [`wcF:num`; `rcF:num`; `m:num`; `hwc:int32`;
    `bwc:int32`; `brc:int32`];;

let S2N_RFH_BADB_PRE_TAC =
  REWRITE_TAC[ADD_CLAUSES; SUB_0; S2N_RFH_SUB_LIST_ALL; LE_0;
              ASSUME `~(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m <
                5)`] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST [S2N_RFK_BLIND_NB_TAC; (ASM_REWRITE_TAC[] THEN NO_TAC);
         (ASM_REWRITE_TAC[NOT_LT] THEN NO_TAC);
         (EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN NO_TAC)]);;

let S2N_RFH_B_COMMON_TAC =
  SUBGOAL_THEN `LENGTH(SUB_LIST(m,LENGTH((inp:num->byte list) st) - m) (inp
    st)) =
                LENGTH(inp st) - m` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFH_LENGTH_INP THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m + m' <= LENGTH((inp:num->byte list) st)` ASSUME_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC [`m':num`; `m:num`; `inp:num->byte list`; `st:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + (m + m')
    < 5)`
   ASSUME_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC [`m':num`; `hwc:int32`; `bwc:int32`; `brc:int32`;
                            `m:num`]; ALL_TAC] THEN
  SUBGOAL_THEN `(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) - 5 + m'
    =
                (val hwc + val bwc - val brc + m + m') - 5` ASSUME_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC [`m':num`; `hwc:int32`; `bwc:int32`; `brc:int32`;
                            `m:num`]; ALL_TAC] THEN
  SUBGOAL_THEN `off + (val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) -
    5 + m' =
                off + (val hwc + val bwc - val brc + m + m') - 5` ASSUME_TAC
                  THENL
   [S2N_RFH_ARITH_VARS_TAC [`m':num`; `hwc:int32`; `bwc:int32`; `brc:int32`;
                            `m:num`; `off:num`]; ALL_TAC];;

let S2N_RFH_FRAGB_FACTS_TAC =
  S2N_RFH_B_COMMON_TAC THEN
  SUBGOAL_THEN `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + (m + m') <
                5 + val(len:int16)` ASSUME_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC [`m':num`; `hwc:int32`; `bwc:int32`; `brc:int32`;
                            `m:num`; `len:int16`]; ALL_TAC];;

let xs0 = [`m':num`; `hwc:int32`; `bwc:int32`; `brc:int32`; `m:num`;
  `off:num`];;

let S2N_RFH_FINDTH (p:term->bool) : thm_tactic -> tactic =
  fun ttac (asl,w as g) -> ttac (snd(find (fun (_,th) -> p (concl th)) asl))
    g;;

let af5 = `(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) - 5 + m' =
           (val hwc + val bwc - val brc + m + m') - 5`;;

let S2N_RFH_FRAGB_LIST_TAC =
  S2N_RFH_FINDTH (fun c -> c = af5) (fun th -> REWRITE_TAC[GSYM th]) THEN
  S2N_RFH_FINDTH (fun c -> is_eq c &&
     (match lhand c with
        Comb(Comb(Const("read",_),cm),s) ->
          s = `s2:armstate` &&
          can (find_term (fun t -> is_const t && fst(dest_const t) =
            "bytelist")) cm &&
          can (find_term ((=) `off:num`)) cm
      | _ -> false))
    (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC S2N_RFH_STREAM_FRAG THEN CONJ_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hb:byte list`; `ub:byte list`]);
    FIRST_ASSUM ACCEPT_TAC];;

let S2N_RFH_LB_SEG2 = [
  S2N_RFH_STEP "pcond"
   (S2N_RFK_PC_COND_TAC);
  S2N_RFH_STEP "blw"
   (S2N_RFH_T2_BLW_TAC);
  S2N_RFH_STEP "cont"
   ((SUBGOAL_THEN `contained (idata:int64,val(ihwm:int32))
     (bdata:int64,val(ball:int32))` ASSUME_TAC THENL
      [ASM_CASES_TAC `val(isize:int32) = 0` THENL
        [SUBGOAL_THEN `val(ihwm:int32) = 0` SUBST1_TAC THENL
          [UNDISCH_TAC `val(ihwm:int32) <= val(isize:int32)` THEN
           ASM_REWRITE_TAC[] THEN ARITH_TAC;
           REWRITE_TAC[CONTAINED] THEN ARITH_TAC];
         FIRST_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) =
           `~(val(isize:int32) = 0)` &&
             can (find_term (fun u -> is_const u && fst(dest_const u) =
               "contained")) (rand(concl th)) then
             MP_TAC(MP th (ASSUME `~(val(isize:int32) = 0)`)) else failwith
               "cont") THEN
         REWRITE_TAC[CONTAINED] THEN
         UNDISCH_TAC `val(ihwm:int32) <= val(isize:int32)` THEN
         MESON_TAC[LT_TRANS; LTE_TRANS; LET_TRANS; LE_TRANS]];
       ALL_TAC]));
  S2N_RFH_STEP "snap24"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "blockreg"
   ((S2N_RFH_BLOCK_IN_REGIONS_TAC `bdata:int64` `s2:armstate`));
  S2N_RFH_STEP "blockfacts"
   ((S2N_RFH_BLOCK_FACTS2_TAC `bdata:int64` `s2:armstate`));
  S2N_RFH_STEP "blockfilter"
   ((S2N_RFH_BLOCK_FILTER_TAC `bdata:int64` `s2:armstate`));
  S2N_RFH_STEP "casefacts"
   ((S2N_RFH_BL_CASEFACTS_TAC THEN ASSUME_TAC S2N_RFH_BAD_NI));
  S2N_RFH_STEP "steps"
   ((ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (3--4)));
  S2N_RFH_STEP "blcall6"
   ((S2N_RFH_BL_CALL6_TAC 5));
  S2N_RFH_STEP "run"
   (S2N_RFH_MAIN_RUN6_TAC);
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "ncont2"
   (S2N_RFH_NCONT2_TAC);
  S2N_RFH_STEP "bad-heap"
   ((CONJ_TAC THENL
       [MATCH_MP_TAC S2N_RFH_ALL_FILTER_CONT2 THEN EXISTS_TAC
         `cont2:int64#num->num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC]));
  S2N_RFH_STEP "wit"
   ((EXISTS_TAC `m:num` THEN EXISTS_TAC `0`));
  S2N_RFH_STEP "closepre"
   (S2N_RFH_BADB_PRE_TAC);
  S2N_RFH_STEP "g0"
   ((MP_TAC (ASSUME `~(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m <
     5)`) THEN REWRITE_TAC[NOT_LT]));
  S2N_RFH_STEP "g1"
   (S2N_RFH_C2B_TAC);
  S2N_RFH_STEP "split2"
   (S2N_RFH_PC_COND_TAC);
  S2N_RFH_STEP "snap"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "ncont2"
   (S2N_RFH_NCONT2_TAC);
  S2N_RFH_STEP "frag-heap"
   ((CONJ_TAC THENL
       [MATCH_MP_TAC S2N_RFH_ALL_FILTER_CONT2 THEN EXISTS_TAC
         `cont2:int64#num->num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC]));
  S2N_RFH_STEP "frag-wit"
   ((EXISTS_TAC `m + m':num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC
     `hF':num` THEN
      EXISTS_TAC `0`));
  S2N_RFH_STEP "frag-facts"
   (S2N_RFH_FRAGB_FACTS_TAC);
  S2N_RFH_STEP "frag-simp"
   ((REWRITE_TAC[SUB_REFL; ADD_CLAUSES] THEN
      REWRITE_TAC[ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
        + (m + m') < 5)`;
                  ASSUME `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) +
                    (m + m') < 5 + val(len:int16)`]));
  S2N_RFH_STEP "frag-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "g0"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g1"
   ((MATCH_MP_TAC S2N_RFH_INP_COMPOSE THEN FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g2"
   (S2N_RFH_ARITH_VARS_TAC xs0);
  S2N_RFH_STEP "g3"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "g4"
   (S2N_RFH_FRAGB_LIST_TAC);
  S2N_RFH_STEP "g5"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "g6"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "g7"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "g8"
   ((EXISTS_TAC `hF':num` THEN REPEAT CONJ_TAC THENL
             [S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF':num`]); FIRST_ASSUM
               ACCEPT_TAC; REFL_TAC]));
  S2N_RFH_STEP "g9"
   ((REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]));
  S2N_RFH_STEP "g10"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~(val(bsize:int32)
               < 5 + val(len:int16))` && rand c = `off = 5`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `5 + val(len:int16) <= val(bsize:int32)`) THEN
               ARITH_TAC));
  S2N_RFH_STEP "g11"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `val(bsize:int32) <
               5 + val(len:int16)` && rand c = `off = 0`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `~(5 + val(len:int16) <= val(bsize:int32))`) THEN
               ARITH_TAC));
  ];;

let S2N_RFH_NI_TAC =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    let is_pc_stop t =
      is_eq t && rand t = `word(pc + 514296):int64` &&
      (match lhand t with
         Comb(Const("read",_),_) -> false
       | Comb(Comb(Const("read",_),Const("PC",_)),_) -> true
       | _ -> false) in
    if is_imp c &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_blinding_ignored_gcc13_O2")) c
    then
      (let a = lhand c in
       if is_pc_stop a
       then ASSUME_TAC(MP th (ASSUME a))
       else if is_conj a && is_pc_stop (lhand a)
       then ASSUME_TAC(MP th (CONJ (ASSUME (lhand a)) (ASSUME (rand a))))
       else failwith "NI")
    else failwith "NI");;

let S2N_RFH_CFB_FACTS_TAC =
  S2N_RFH_B_COMMON_TAC THEN
  SUBGOAL_THEN `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) + (m + m')
    <
                  5 + val(len:int16))` ASSUME_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC [`m':num`; `hwc:int32`; `bwc:int32`; `brc:int32`;
                            `m:num`; `len:int16`]; ALL_TAC];;

let S2N_RFH_C2C_TAC =
  STRIP_TAC THEN
  S2N_RFH_FINDTH (fun c -> c = `~bit 21 (cfl:int32) /\ ~(m = 0) ==> (wcF:num) =
    rcF`)
   (fun lb ->
  S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~bit 21 (cfl:int32) /\ ~(m' =
    0)`)
   (fun hb ->
    ASM_CASES_TAC `m = 0` THENL
     [SUBGOAL_THEN `~(m' = 0)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(m + m' = 0)` THEN ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC]
         THEN
      MP_TAC(MP hb (CONJ (ASSUME `~bit 21 (cfl:int32)`) (ASSUME `~(m' = 0)`)))
        THEN
      S2N_RFH_ARITH_VARS_TAC (xs0 @ [`wcF:num`; `rcF:num`]);
      MP_TAC(MP lb (CONJ (ASSUME `~bit 21 (cfl:int32)`) (ASSUME `~(m = 0)`)))
        THEN
      ASM_CASES_TAC `m' = 0` THENL
       [S2N_RFH_ARITH_VARS_TAC (xs0 @ [`wcF:num`; `rcF:num`; `len:int16`]);
        MP_TAC(MP hb (CONJ (ASSUME `~bit 21 (cfl:int32)`) (ASSUME `~(m' =
          0)`))) THEN
        S2N_RFH_ARITH_VARS_TAC (xs0 @ [`wcF:num`; `rcF:num`;
          `len:int16`])]]));;

let S2N_RFH_LB_SEG3 = [
  S2N_RFH_STEP "tailsplit"
   (S2N_RFH_TAIL_SPLIT_TAC);
  S2N_RFH_ROT 1;
  S2N_RFH_STEP "ni"
   (S2N_RFH_NI_TAC);
  S2N_RFH_STEP "abbrev"
   ((ABBREV_TAC `ebl = read (memory :> bytes32(word_add tlsb (word
     tls_s2n_errno))) s2` THEN
      ABBREV_TAC `ifl1 = read (memory :> bytes8(word_add conn (word
        s2n_connection__in__alloced))) s2`));
  S2N_RFH_STEP "offlen"
   ((SUBGOAL_THEN `off + val(len:int16) <= val(ball:int32)` ASSUME_TAC THENL
      [S2N_RFH_ARITH_VARS_TAC [`hF':num`; `m':num`; `m:num`; `off:num`;
        `bwc:int32`; `brc:int32`; `hwc:int32`; `bsize:int32`; `ball:int32`;
        `len:int16`];
       ALL_TAC]));
  S2N_RFH_STEP "cont"
   ((SUBGOAL_THEN `contained (word_add (bdata:int64) (word off),
                               val(word_zx(len:int16):int32))
                              (bdata,val(ball:int32))` ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_RFH_VIEW_CONT THEN REWRITE_TAC[S2N_RFH_ZX16_32] THEN
       FIRST_ASSUM ACCEPT_TAC; ALL_TAC]));
  S2N_RFH_STEP "snap24"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "blw"
   (S2N_RFH_T2_BLW_TAC);
  S2N_RFH_STEP "blockreg"
   ((S2N_RFH_BLOCK_IN_REGIONS_TAC `bdata:int64` `s2:armstate`));
  S2N_RFH_STEP "blockfacts"
   ((S2N_RFH_BLOCK_FACTS2_TAC `bdata:int64` `s2:armstate`));
  S2N_RFH_STEP "blockfilter"
   ((S2N_RFH_BLOCK_FILTER_TAC `bdata:int64` `s2:armstate`));
  S2N_RFH_STEP "casefacts"
   ((S2N_RFH_BL_CASEFACTS_GEN_TAC `word_add (bdata:int64) (word off)`
     `word_zx(len:int16):int32`));
  S2N_RFH_STEP "steps"
   ((ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (3--4)));
  S2N_RFH_STEP "viewnonov"
   ((S2N_RFH_VIEW_NONOV_TAC `word_add (bdata:int64) (word off)`
     `word_zx(len:int16):int32`));
  S2N_RFH_STEP "blcall7"
   ((S2N_RFH_BL_CALL7_TAC 5));
  S2N_RFH_STEP "run"
   (S2N_RFH_MAIN_RUN6_TAC);
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "ncont2"
   (S2N_RFH_NCONT2_TAC);
  S2N_RFH_STEP "cf-heap"
   ((CONJ_TAC THENL
       [MATCH_MP_TAC S2N_RFH_ALL_FILTER_CONT2 THEN EXISTS_TAC
         `cont2:int64#num->num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC]));
  S2N_RFH_STEP "cf-wit"
   ((EXISTS_TAC `m + m':num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC
     `hF':num` THEN
      EXISTS_TAC `0`));
  S2N_RFH_STEP "cf-simp"
   ((REWRITE_TAC[SUB_REFL; ADD_CLAUSES]));
  S2N_RFH_STEP "cf-facts"
   (S2N_RFH_CFB_FACTS_TAC);
  S2N_RFH_STEP "cf-sel"
   ((REWRITE_TAC[ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) +
     (m + m') < 5)`;
                  ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
                    + (m + m') < 5 + val(len:int16))`]));
  S2N_RFH_STEP "cf-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "g0"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g1"
   ((MATCH_MP_TAC S2N_RFH_INP_COMPOSE THEN FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g2"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF':num`]));
  S2N_RFH_STEP "g3"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`; `bhwm:int32`]));
  S2N_RFH_STEP "g4"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`]));
  S2N_RFH_STEP "g5"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g6"
   (S2N_RFH_C2C_TAC);
  S2N_RFH_STEP "disj"
   ((DISJ1_TAC THEN REPEAT CONJ_TAC));
  S2N_RFH_STEP "nb"
   (S2N_RFK_BLIND_NB_TAC);
  S2N_RFH_STEP "wa"
   ((FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
         can (find_term ((=) `ifl1:byte`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN BITBLAST_TAC));
  S2N_RFH_STEP "am"
   ((EXISTS_TAC `m'':num` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `am':num` THEN
     ASM_REWRITE_TAC[]));
  S2N_RFH_STEP "g8"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~(val(bsize:int32)
               < 5 + val(len:int16))` && rand c = `off = 5`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `5 + val(len:int16) <= val(bsize:int32)`) THEN
               ARITH_TAC));
  S2N_RFH_STEP "g9"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `val(bsize:int32) <
               5 + val(len:int16)` && rand c = `off = 0`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `val(bsize:int32) < 5 + val(len:int16)`) THEN
               ARITH_TAC));
  ];;

let S2N_RFH_LB_SEG4 = [
  S2N_RFH_ROT 1;
  S2N_RFH_STEP "retsplit"
   (S2N_RFH_RET_SPLIT_TAC);
  S2N_RFH_STEP "snap"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "ncont2"
   (S2N_RFH_NCONT2_TAC);
  S2N_RFH_STEP "ret-heap"
   ((CONJ_TAC THENL
       [MATCH_MP_TAC S2N_RFH_ALL_FILTER_CONT2 THEN EXISTS_TAC
         `cont2:int64#num->num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC]));
  S2N_RFH_STEP "ret-wit"
   ((EXISTS_TAC `m + m':num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC
     `hF':num` THEN
      EXISTS_TAC `0`));
  S2N_RFH_STEP "ret-simp"
   ((REWRITE_TAC[SUB_REFL; ADD_CLAUSES]));
  S2N_RFH_STEP "ret-facts"
   (S2N_RFH_CFB_FACTS_TAC);
  S2N_RFH_STEP "ret-sel"
   ((REWRITE_TAC[ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) +
     (m + m') < 5)`;
                  ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
                    + (m + m') < 5 + val(len:int16))`]));
  S2N_RFH_STEP "ret-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "g0"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g1"
   ((MATCH_MP_TAC S2N_RFH_INP_COMPOSE THEN FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g2"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF':num`]));
  S2N_RFH_STEP "g3"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`; `bhwm:int32`]));
  S2N_RFH_STEP "g4"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`]));
  S2N_RFH_STEP "g5"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g6"
   (S2N_RFH_C2C_TAC);
  S2N_RFH_STEP "early"
   ((DISJ1_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[S2N_RFK_NB_CODES];
        EXISTS_TAC `am':num` THEN REWRITE_TAC[] THEN EXISTS_TAC `am':num` THEN
          ASM_REWRITE_TAC[]]));
  S2N_RFH_STEP "g8"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~(val(bsize:int32)
               < 5 + val(len:int16))` && rand c = `off = 5`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `5 + val(len:int16) <= val(bsize:int32)`) THEN
               ARITH_TAC));
  S2N_RFH_STEP "g9"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `val(bsize:int32) <
               5 + val(len:int16)` && rand c = `off = 0`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `~(5 + val(len:int16) <= val(bsize:int32))`) THEN
               ARITH_TAC));
  S2N_RFH_STEP "snap"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  ];;

let S2N_RFH_OPENB_G0_TAC =
  SUBGOAL_THEN `SUB_LIST (5,val(len:int16)) (APPEND (hb:byte list) (APPEND ub
    ((inp:num->byte list) st))) =
                SUB_LIST (0,val len)
                  (APPEND (SUB_LIST (5,(val(hwc:int32) + val(bwc:int32) -
                    val(brc:int32) + m) - 5)
                            (APPEND hb (APPEND ub (SUB_LIST (0,m) (inp st)))))
                          (SUB_LIST (m,LENGTH (inp st) - m) (inp st)))`
                            ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_RFH_STREAM_FULL THEN CONJ_TAC THENL
     [S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hb:byte list`; `ub:byte list`]);
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[]];;

let S2N_RFH_OPENB_G3_TAC =
  SUBGOAL_THEN `(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m + m') -
    (5 + val(len:int16)) =
                ((val hwc + val bwc - val brc + m) - 5 + m') - val len`
                  ASSUME_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC (xs0 @ [`len:int16`]); ALL_TAC] THEN
  S2N_RFH_FINDTH (fun c -> c = `(val(hwc:int32) + val(bwc:int32) -
    val(brc:int32) + m + m') - (5 + val(len:int16)) =
                ((val hwc + val bwc - val brc + m) - 5 + m') - val len`)
    (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `(inp:num->byte list) st`;
    `m:num`;
                 `(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) - 5`;
                 `val(len:int16)`;
                 `((val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) - 5 +
                   m') - val(len:int16)`]
         S2N_RFH_STREAM_DROP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hb:byte list`; `ub:byte list`]);
      FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_RFH_LB_SEG5 = [
  S2N_RFH_STEP "ncont2"
   (S2N_RFH_NCONT2_TAC);
  S2N_RFH_STEP "ret-heap"
   ((CONJ_TAC THENL
       [MATCH_MP_TAC S2N_RFH_ALL_FILTER_CONT2 THEN EXISTS_TAC
         `cont2:int64#num->num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC]));
  S2N_RFH_STEP "ret-facts"
   (S2N_RFH_CFB_FACTS_TAC);
  S2N_RFH_STEP "ret-wit"
   ((EXISTS_TAC `m + m':num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC
     `hF':num`));
  S2N_RFH_STEP "ret-sel"
   ((REWRITE_TAC[SUB_REFL; ADD_CLAUSES] THEN
      REWRITE_TAC[ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
        + (m + m') < 5)`;
                  ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
                    + (m + m') < 5 + val(len:int16))`]));
  S2N_RFH_STEP "ret-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "g0"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g1"
   ((MATCH_MP_TAC S2N_RFH_INP_COMPOSE THEN FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g2"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF':num`]));
  S2N_RFH_STEP "g3"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`; `bhwm:int32`]));
  S2N_RFH_STEP "g4"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`]));
  S2N_RFH_STEP "g5"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g6"
   (S2N_RFH_C2C_TAC);
  S2N_RFH_STEP "open1"
   ((DISJ2_TAC THEN EXISTS_TAC `pt:byte list` THEN EXISTS_TAC `am'':num`));
  S2N_RFH_STEP "open-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "og0"
   (S2N_RFH_OPENB_G0_TAC);
  S2N_RFH_STEP "og1"
   (S2N_RFH_KA_EQ_TAC);
  S2N_RFH_STEP "og2"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "og2b"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "og3"
   (S2N_RFH_OPENB_G3_TAC);
  S2N_RFH_STEP "og4"
   ((REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]));
  S2N_RFH_STEP "og5"
   ((FIRST_ASSUM ACCEPT_TAC));
  ];;

let S2N_RFH_LB_SEG6 = [
  S2N_RFH_STEP "og6"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~(val(bsize:int32)
               < 5 + val(len:int16))` && rand c = `off = 5`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `5 + val(len:int16) <= val(bsize:int32)`) THEN
               ARITH_TAC));
  S2N_RFH_STEP "og7"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `val(bsize:int32) <
               5 + val(len:int16)` && rand c = `off = 0`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `~(5 + val(len:int16) <= val(bsize:int32))`) THEN
               ARITH_TAC));
  ];;

let S2N_RFH_LB_STEPS = S2N_RFH_LB_SEG1 @ S2N_RFH_LB_SEG2 @ S2N_RFH_LB_SEG3 @
  S2N_RFH_LB_SEG4 @ S2N_RFH_LB_SEG5 @ S2N_RFH_LB_SEG6;;

let S2N_RFH_LT5A_FACTS_TAC =
  FIRST_ASSUM(fun th -> if is_imp(concl th) &&
        lhand(concl th) = `bdata:int64 = word 0` &&
        can (find_term ((=) `val(len:int16) <= 16384`)) (rand(concl th))
      then STRIP_ASSUME_TAC(MP th (ASSUME `bdata:int64 = word 0`))
      else failwith "SHAPEA") THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `bdata:int64 = word 0`; COND_CLAUSES]
    (ASSUME `hF <= val (if bdata:int64 = word 0 then word 16384:int32 else
      (bsize:int32))`)) THEN
  SUBGOAL_THEN `val(word 16384:int32) = 16384` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
     THEN
  SUBGOAL_THEN `5 <= wcF /\ wcF < 2 EXP 32 /\ hF < 2 EXP 32 /\ rcF < 2 EXP 32`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `hF <= val(word 16384:int32)`) THEN
    S2N_RFH_ARITH_VARS_TAC [`rcF:num`; `wcF:num`; `hF:num`];
    ALL_TAC] THEN
  MP_TAC(MP (SPEC `wcF:num` S2N_RFK_VAL_WORD32) (ASSUME `wcF < 2 EXP 32`)) THEN
  MP_TAC(MP (SPEC `hF:num` S2N_RFK_VAL_WORD32) (ASSUME `hF < 2 EXP 32`)) THEN
  MP_TAC(MP (SPEC `rcF:num` S2N_RFK_VAL_WORD32) (ASSUME `rcF < 2 EXP 32`)) THEN
  MP_TAC(MP (SPEC `5` S2N_RFK_VAL_WORD32) (ARITH_RULE `5 < 2 EXP 32`)) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `wcF - 5 = (val(hwc:int32) + val(bwc:int32) - val(brc:int32) +
    m) - 5`
   ASSUME_TAC THENL
   [S2N_RFH_ARITH_VARS_TAC [`rcF:num`; `wcF:num`; `m:num`; `hwc:int32`;
                            `bwc:int32`; `brc:int32`]; ALL_TAC];;

let S2N_RFH_LT5A_BL_TAC =
  W(fun (asl,w) ->
    let th33 = snd(find (fun (_,th) ->
       match concl th with
         Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),cm),s)),_) ->
           s = `s1:armstate` &&
           can (find_term ((=) `wcF - rcF`)) cm &&
           can (find_term (fun t -> is_const t &&
                  fst(dest_const t) = "bytelist")) cm
       | _ -> false) asl) in
    let e1 = snd(find (fun (_,th) -> concl th =
      `wcF - 5 = (val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m) - 5`)
        asl) in
    ASSUME_TAC(REWRITE_RULE[ASSUME `bdata:int64 = word 0`; COND_CLAUSES;
                            ASSUME `rcF = 5`; e1] th33));;

let S2N_RFH_LT5A_MODEL_TAC =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = `(heap_repr:H->armstate->bool) (h1:H) s1`)
      in
    let lv = find_th (fun c -> c = `live (h1:H) = CONS (pb:int64,16384) (live
      (h:H))`) in
    let live_th = MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model hr) in
    ASSUME_TAC (REWRITE_RULE[lv; ALL; PAIRWISE] live_th));;

let S2N_RFH_ALL_CONT_NEW = prove
 (`!(f:A->num) (g:A->num) (x:A) (v:num) l.
     ALL (\b. f b = g b) l /\ ~MEM x l
     ==> ALL (\b. f b = (if b = x then v else g b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(b:A = x)` (fun th -> REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let S2N_RFH_FILTER_ALL = prove
 (`!(P:A->bool) l. ALL P l ==> FILTER P l = l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; FILTER] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN ASM_MESON_TAC[]);;

let S2N_RFH_ALL_NOT_NULL = prove
 (`!(l:(int64#num)list) k.
     ALL (\(p,n). ~(p = word 0)) l ==> ALL (\b. ~(b = (word 0:int64,k))) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`p:int64`; `n:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:int64`; `n:num`]) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

let S2N_RFH_DISTINCT_HEAD = prove
 (`!(l:(int64#num)list) (a:int64) (b:num).
     PAIRWISE (\(p,m) (q,n). ~(p = q)) (CONS (a,b) l) ==> ~MEM (a,b) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN
  STRIP_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `(a:int64,b:num)`)
    THEN
  ASM_REWRITE_TAC[]);;

let S2N_RFH_LT5A_LIVE_TAC =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = `(heap_repr:H->armstate->bool) (h1:H) s1`)
      in
    let lv = find_th (fun c -> c = `live (h1:H) = CONS (pb:int64,16384) (live
      (h:H))`) in
    let live_th = MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model hr) in
    let alltl = CONJUNCT2(REWRITE_RULE[lv; ALL] (CONJUNCT2 live_th)) in
    let nn = MATCH_MP S2N_RFH_ALL_NOT_NULL alltl in
    let nn' = SPEC `val(ball:int32)` nn in
    let nn'' = ONCE_REWRITE_RULE[GSYM(ASSUME `bdata:int64 = word 0`)] nn' in
    let am = REWRITE_RULE[allocator_model] model in
    let th1 = MP (SPECL [`h1:H`; `s1:armstate`] (CONJUNCT1 am)) hr in
    let pw2 = CONJUNCT2(CONJUNCT2 th1) in
    let dist = MATCH_MP S2N_RFH_DISTINCT_HEAD (REWRITE_RULE[lv] pw2) in
    MAP_EVERY ASSUME_TAC [nn''; dist]);;

let S2N_RFH_CONTAINED_EMPTY = prove
 (`!(a:int64) n (b:int64). contained (a,n) (b,0) ==> n = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[contained; contained_modulo] THEN
  REWRITE_TAC[ARITH_RULE `!j. j < 0 <=> F`; NOT_EXISTS_THM; NOT_FORALL_THM]
    THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN ARITH_TAC);;

let hdr2yA = S2N_RFH_SUB4X_TAC [SUB_REFL; SUB_0; LE_0; LE_REFL; ADD_CLAUSES;
  MEM];;

let S2N_RFH_LA_SEG1 = [
  S2N_RFH_STEP "snap1"
   ((S2N_RFH_SNAPSHOT_TAC `s1:armstate`));
  S2N_RFH_STEP "ab1"
   ((ABBREV_TAC `st1 = read (memory :> bytes(io,iol)) s1`));
  S2N_RFH_STEP "bg1"
   ((ABBREV_TAC `bg1 = read (memory :> bytes8(word_add conn (word 1688)))
     s1`));
  S2N_RFH_STEP "lt5facts"
   (S2N_RFH_LT5A_FACTS_TAC);
  S2N_RFH_STEP "pcnorm"
   (S2N_RFH_PCNORM_TAC);
  S2N_RFH_STEP "aeadrestore"
   ((S2N_RFH_AEAD_RESTORE_TAC `s1:armstate`));
  S2N_RFH_STEP "blrestate"
   (S2N_RFH_LT5A_BL_TAC);
  S2N_RFH_STEP "model"
   (S2N_RFH_LT5A_MODEL_TAC);
  S2N_RFH_STEP "ctb"
   ((ABBREV_TAC `ctb = read (memory :> bytes(pb:int64,16384)) s1`));
  S2N_RFH_STEP "cont2"
   ((ABBREV_TAC `cont2 = \b:int64#num. if b = (pb:int64,16384) then ctb
                       else (cont:int64#num->num) b`));
  S2N_RFH_STEP "live"
   (S2N_RFH_LT5A_LIVE_TAC);
  S2N_RFH_STEP "allh"
   ((W(fun (asl,w) ->
       let nn = snd(find (fun (_,th) -> concl th =
         `ALL (\b. ~(b = (bdata:int64,val(ball:int32)))) (live (h:H))`) asl) in
       let fl = snd(find (fun (_,th) -> concl th =
         `ALL (\blk. read (memory :> bytes blk) s1 = (cont:int64#num->num) blk)
              (FILTER (\b. ~(b = (bdata:int64,val(ball:int32)))) (live
                (h:H)))`) asl) in
       let fid = MATCH_MP S2N_RFH_FILTER_ALL nn in
       ASSUME_TAC(REWRITE_RULE[fid] fl))));
  S2N_RFH_STEP "contall2"
   ((SUBGOAL_THEN `ALL (\blk. read (memory :> bytes blk) s1 =
     (cont2:int64#num->num) blk)
                        (live (h1:H))` ASSUME_TAC THENL
      [FIRST_ASSUM(fun th -> if concl th = `live (h1:H) = CONS (pb:int64,16384)
        (live (h:H))`
                             then REWRITE_TAC[th] else failwith "lv") THEN
       REWRITE_TAC[ALL] THEN CONJ_TAC THENL
        [EXPAND_TAC "cont2" THEN BETA_TAC THEN REWRITE_TAC[] THEN
         FIRST_ASSUM ACCEPT_TAC;
         EXPAND_TAC "cont2" THEN
         MP_TAC(ISPECL [`\blk:int64#num. read (memory :> bytes blk) s1`;
                        `cont:int64#num->num`; `(pb:int64,16384)`; `ctb:num`;
                        `(live (h:H)):(int64#num)list`] S2N_RFH_ALL_CONT_NEW)
                          THEN
         BETA_TAC THEN
         DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
       ALL_TAC]));
  S2N_RFH_STEP "filt2"
   ((SUBGOAL_THEN `ALL (\blk. read (memory :> bytes blk) s1 =
     (cont2:int64#num->num) blk)
                        (FILTER (\b. ~(b = (pb:int64,16384))) (live (h1:H)))`
                   ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_RFH_ALL_FILTER_GEN THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC]));
  S2N_RFH_STEP "ncont2A"
   ((SUBGOAL_THEN `!b:int64#num. ~(b = (pb:int64,16384)) ==>
                      (cont2:int64#num->num) b = (cont:int64#num->num) b`
                        ASSUME_TAC THENL
      [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "cont2" THEN BETA_TAC THEN
       ASM_REWRITE_TAC[]; ALL_TAC]));
  S2N_RFH_STEP "snap2"
   ((S2N_RFH_SNAPSHOT_TAC `s1:armstate`));
  S2N_RFH_STEP "pair"
   ((SUBGOAL_THEN `(alloc:H->num->int64#H) (h1:H) 16384 = (FST(alloc h1
     16384),SND(alloc h1 16384))`
                   ASSUME_TAC THENL [REWRITE_TAC[PAIR]; ALL_TAC]));
  S2N_RFH_STEP "mem"
   ((SUBGOAL_THEN `MEM (pb:int64,16384) (live (h1:H))` ASSUME_TAC THENL
      [FIRST_ASSUM(fun th -> if concl th = `live (h1:H) = CONS (pb:int64,16384)
        (live (h:H))`
                             then REWRITE_TAC[th; MEM] else failwith "lv");
                               ALL_TAC]));
  S2N_RFH_STEP "isize0"
   ((SUBGOAL_THEN `val(isize:int32) = 0` ASSUME_TAC THENL
      [ASM_CASES_TAC `val(isize:int32) = 0` THENL
        [ASM_REWRITE_TAC[];
         FIRST_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) =
           `~(val(isize:int32) = 0)` &&
             can (find_term (fun u -> is_const u && fst(dest_const u) =
               "contained")) (rand(concl th)) then
             MP_TAC(MP th (ASSUME `~(val(isize:int32) = 0)`)) else failwith
               "cont") THEN
         DISCH_THEN(MP_TAC o REWRITE_RULE[ASSUME `ball:int32 = word 0`;
           VAL_WORD_0]) THEN
         DISCH_THEN(MP_TAC o MATCH_MP S2N_RFH_CONTAINED_EMPTY) THEN
         ASM_REWRITE_TAC[]]; ALL_TAC]));
  S2N_RFH_STEP "hF16384"
   ((ASSUME_TAC(REWRITE_RULE[ASSUME `val(word 16384:int32) = 16384`]
        (ASSUME `hF <= val(word 16384:int32)`))));
  S2N_RFH_STEP "cont2facts"
   ((SUBGOAL_THEN `ctb = (cont2:int64#num->num) (pb:int64,16384)` ASSUME_TAC
     THENL
      [EXPAND_TAC "cont2" THEN BETA_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
      W(fun (asl,w) ->
        let c2 = snd(find (fun (_,th) -> concl th =
          `ALL (\blk. read (memory :> bytes blk) s1 = (cont2:int64#num->num)
            blk)
               (live (h1:H))`) asl) in
        let lv = snd(find (fun (_,th) -> concl th =
          `live (h1:H) = CONS (pb:int64,16384) (live (h:H))`) asl) in
        ASSUME_TAC(CONJUNCT2(REWRITE_RULE[lv; ALL] c2)))));
  S2N_RFH_STEP "hdr2call"
   ((S2N_RFH_AUTOK (fun k ->
        hdr2yA (S2N_RFH_DROP_MEM_TAC (fun _ -> true))
          (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, S2N_RFH_HDR2_B2)
          (s2n_rfh_args S2N_RFH_HDR2_B2 t2_hdr2_alist_lt5A) k)));
  ];;

let S2N_RFH_ALL_HEAP_A = prove
 (`!(f:A->num) (g:A->num) (h:A->num) (x:A) l.
     ~MEM x l /\ (!b. ~(b = x) ==> h b = g b) /\
     ALL (\b. f b = h b) (FILTER (\b. ~(b = x)) (CONS x l))
     ==> ALL (\b. f b = g b) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; MEM] THEN
  STRIP_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(b:A = x)` ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

let S2N_RFH_BLOCK_IN_REGIONS_TAC bdv sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h1:H)`,sv)) in
    let memtm = vsubst [bdv,`bd:int64`] `MEM (bd:int64,16384) (live (h1:H))` in
    let mem = find_th (fun c -> c = memtm) in
    let th1 = CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model hr)) in
    let th2 = REWRITE_RULE[GSYM ALL_MEM] th1 in
    let th3 = SPEC (mk_pair(bdv,`16384`)) th2 in
    ASSUME_TAC(MP th3 mem));;

let S2N_RFH_BLOCK_FACTS2_TAC bdv sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h1:H)`,sv)) in
    let memtm = vsubst [bdv,`bd:int64`] `MEM (bd:int64,16384) (live (h1:H))` in
    let mem = find_th (fun c -> c = memtm) in
    let regs = el 0 (snd(strip_comb(concl model))) in
    let facts = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                                      Comb(Comb(Const(",",_),_),_))),r) ->
          r = regs
      | _ -> false) asl in
    let lem = SPECL [el 0 (snd(strip_comb(concl model)));
                     el 1 (snd(strip_comb(concl model)));
                     el 2 (snd(strip_comb(concl model)));
                     el 3 (snd(strip_comb(concl model)));
                     el 4 (snd(strip_comb(concl model)));
                     el 5 (snd(strip_comb(concl model)));
                     `h1:H`; sv; bdv; `16384`]
                    S2N_RFH_BLOCK_NONOV2 in
    MAP_EVERY (fun (_,fth) ->
      let a,n = dest_pair(rand(rand(rator(concl fth)))) in
      let th = SPECL [a;n] lem in
      ASSUME_TAC(MP th (CONJ model (CONJ hr (CONJ mem fth)))))
     facts);;

let S2N_RFH_BL_CALL6_TAC k =
  ABBREV_TAC
   (mk_eq(`ebl:int32`,
          S2N_RFK_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  W(fun (asl,w) ->
    let blw = snd(find (fun (n,_) -> n = "blw") asl) in
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    S2N_RFH_SUB6_TAC (S2N_RFH_DROP_MEM_TAC (fun _ -> true))
      (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, blw)
      (map (vsubst [sv,`s:armstate`])
        [`word_add (stackpointer:int64) (word 4616)`;
         `read X30 s`; `read SP s`; `ebl:int32`;
         `read (memory :> bytes64(word_add (conn:int64) (word 1712))) s`;
         `read (memory :> bytes32(word_add (conn:int64) (word 1744))) s`;
         `read (memory :> bytes8(word_add (conn:int64) (word 1748))) s`;
         `read (memory :> bytes32(cfg:int64)) s`;
         `read (memory :> bytes32(word_add (cfg:int64)
                                  (word s2n_config__max_blinding))) s`;
         `read (memory :> bytes32(word_add (conn:int64)
                                  (word s2n_connection__blinding))) s`;
         `read (memory :> bytes(ka:int64,kl:num)) s`;
         `pb:int64`; `16384`]) k);;

let S2N_RFH_BL_CASEFACTS_TAC =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let nov = find_th (fun c ->
      c = `nonoverlapping (stackpointer:int64,4624) (word 0,1)`) in
    let guard = MP (SPECL [`stackpointer:int64`; `4624`; `4616`]
                          S2N_RFK_NONZERO)
                   (CONJ nov (EQT_ELIM(NUM_REDUCE_CONV `4616 < 4624`))) in
    let bnz = find_th (fun c ->
      c = `nonoverlapping (pb:int64,16384) (word 0,1)`) in
    let cont = find_th (fun c ->
      c = `contained (idata:int64,val(ihwm:int32)) (pb:int64,16384)`) in
    let innz = MP (SPECL [`idata:int64`; `ihwm:int32`; `pb:int64`;
                          `16384`] S2N_RFH_IN_NZ_GEN)
                  (CONJ cont bnz) in
    MAP_EVERY ASSUME_TAC [guard; innz]);;

let S2N_RFH_BLOCK_FILTER_TAC bdv sv =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let model = find_th (fun c -> match strip_comb c with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) in
    let hr = find_th (fun c -> c = mk_comb(`(heap_repr:H->armstate->bool)
      (h1:H)`,sv)) in
    let memtm = vsubst [bdv,`bd:int64`] `MEM (bd:int64,16384) (live (h1:H))` in
    let mem = find_th (fun c -> c = memtm) in
    let am = REWRITE_RULE[allocator_model] model in
    let ax = CONJUNCT1 am in
    let th1 = MP (SPECL [`h1:H`; sv] ax) hr in
    let pw = CONJUNCT1(CONJUNCT2 th1) in
    let live_tm = el 3 (snd(strip_comb(concl model)))
    and h_tm = rand(rator(concl hr)) in
    let th2 = MP (ISPECL [mk_comb(live_tm,h_tm); mk_pair(bdv,`16384`)]
                         S2N_RFH_PAIRWISE_FILTER)
                 (CONJ pw mem) in
    ASSUME_TAC th2);;

let S2N_RFH_AHEAP_TAC =
  MATCH_MP_TAC S2N_RFH_ALL_FILTER_GEN THEN
  MATCH_MP_TAC S2N_RFH_ALL_HEAP_A THEN
  EXISTS_TAC `cont2:int64#num->num` THEN EXISTS_TAC `(pb:int64,16384)` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun lv ->
      if concl lv = `live (h1:H) = CONS (pb:int64,16384) (live (h:H))`
      then REWRITE_TAC[GSYM lv] else failwith "lv") THEN
    FIRST_ASSUM ACCEPT_TAC];;

let s2n_rfh_cons_tm = `CONS (pb:int64,16384) (live (h:H))`;;

let s2n_rfh_lv_tm = `live (h1:H) = CONS (pb:int64,16384) (live (h:H))`;;

let S2N_RFH_NORM_CONS_TAC =
  W(fun (asl,w) ->
    let lv = snd(find (fun (_,th) -> concl th = s2n_rfh_lv_tm) asl) in
    let glv = GSYM lv in
    RULE_ASSUM_TAC(fun th ->
      if concl th <> s2n_rfh_lv_tm &&
         can (find_term (fun t -> t = s2n_rfh_cons_tm)) (concl th)
      then PURE_REWRITE_RULE[glv] th else th));;

let s2n_rfh_main_subs6 =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_stuffer_reread", S2N_RFK_REREAD_TAC;
   layout "s2n_connection_apply_error_blinding", S2N_RFH_BL_CALL6_TAC];;

let S2N_RFH_MAIN_RUN6_TAC =
  S2N_RFK_RUN_TAC
   (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC,s2n_rfh_main_subs6) [];;

let S2N_RFH_LA_SEG2 = [
  S2N_RFH_STEP "pcond"
   (S2N_RFK_PC_COND_TAC);
  S2N_RFH_STEP "normcons"
   (S2N_RFH_NORM_CONS_TAC);
  S2N_RFH_STEP "blw"
   (S2N_RFH_T2_BLW_TAC);
  S2N_RFH_STEP "cont"
   ((SUBGOAL_THEN `contained (idata:int64,val(ihwm:int32)) (pb:int64,16384)`
     ASSUME_TAC THENL
      [SUBGOAL_THEN `val(ihwm:int32) = 0` SUBST1_TAC THENL
        [UNDISCH_TAC `val(ihwm:int32) <= val(isize:int32)` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
       REWRITE_TAC[CONTAINED] THEN ARITH_TAC;
       ALL_TAC]));
  S2N_RFH_STEP "snap24"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "blockreg"
   ((S2N_RFH_BLOCK_IN_REGIONS_TAC `pb:int64` `s2:armstate`));
  S2N_RFH_STEP "blockfacts"
   ((S2N_RFH_BLOCK_FACTS2_TAC `pb:int64` `s2:armstate`));
  S2N_RFH_STEP "blockfilter"
   ((S2N_RFH_BLOCK_FILTER_TAC `pb:int64` `s2:armstate`));
  S2N_RFH_STEP "casefacts"
   ((S2N_RFH_BL_CASEFACTS_TAC THEN ASSUME_TAC S2N_RFH_BAD_NI));
  S2N_RFH_STEP "steps"
   ((ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (3--4)));
  S2N_RFH_STEP "blcall6"
   ((S2N_RFH_BL_CALL6_TAC 5));
  S2N_RFH_STEP "run"
   (S2N_RFH_MAIN_RUN6_TAC);
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "bad-heap"
   ((CONJ_TAC THENL [S2N_RFH_AHEAP_TAC; ALL_TAC]));
  S2N_RFH_STEP "wit"
   ((EXISTS_TAC `m:num` THEN EXISTS_TAC `0`));
  S2N_RFH_STEP "closepre"
   (S2N_RFH_BADB_PRE_TAC);
  S2N_RFH_STEP "g0"
   ((MP_TAC (ASSUME `~(val(hwc:int32) + val(bwc:int32) - val(brc:int32) + m <
     5)`) THEN REWRITE_TAC[NOT_LT]));
  S2N_RFH_STEP "g1"
   (S2N_RFH_C2B_TAC);
  S2N_RFH_STEP "split2"
   (S2N_RFH_PC_COND_TAC);
  S2N_RFH_STEP "normcons"
   (S2N_RFH_NORM_CONS_TAC);
  S2N_RFH_STEP "snap"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "frag-heap"
   ((CONJ_TAC THENL [S2N_RFH_AHEAP_TAC; ALL_TAC]));
  S2N_RFH_STEP "frag-wit"
   ((EXISTS_TAC `m + m':num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC
     `hF':num` THEN
      EXISTS_TAC `0`));
  S2N_RFH_STEP "frag-facts"
   (S2N_RFH_FRAGB_FACTS_TAC);
  S2N_RFH_STEP "frag-simp"
   ((REWRITE_TAC[SUB_REFL; ADD_CLAUSES] THEN
      REWRITE_TAC[ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
        + (m + m') < 5)`;
                  ASSUME `val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) +
                    (m + m') < 5 + val(len:int16)`]));
  S2N_RFH_STEP "frag-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "g0"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g1"
   ((MATCH_MP_TAC S2N_RFH_INP_COMPOSE THEN FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g2"
   (S2N_RFH_ARITH_VARS_TAC xs0);
  S2N_RFH_STEP "g3"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "g4"
   (S2N_RFH_FRAGB_LIST_TAC);
  S2N_RFH_STEP "g5"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "g6"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "g7"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "g8"
   ((EXISTS_TAC `hF':num` THEN REPEAT CONJ_TAC THENL
             [S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF':num`]); FIRST_ASSUM
               ACCEPT_TAC; REFL_TAC]));
  S2N_RFH_STEP "g9"
   ((REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]));
  S2N_RFH_STEP "g10"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~(16384 < 5 +
               val(len:int16))` && rand c = `off = 5`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `5 + val(len:int16) <= 16384`) THEN ARITH_TAC));
  S2N_RFH_STEP "g11"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `16384 < 5 +
               val(len:int16)` && rand c = `off = 0`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `~(5 + val(len:int16) <= 16384)`) THEN ARITH_TAC));
  ];;

let S2N_RFH_BL_CASEFACTS_GEN_TAC (idt:term) (hwt:term) =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let nov = find_th (fun c ->
      c = `nonoverlapping (stackpointer:int64,4624) (word 0,1)`) in
    let guard = MP (SPECL [`stackpointer:int64`; `4624`; `4616`]
                          S2N_RFK_NONZERO)
                   (CONJ nov (EQT_ELIM(NUM_REDUCE_CONV `4616 < 4624`))) in
    let bnz = find_th (fun c ->
      c = `nonoverlapping (pb:int64,16384) (word 0,1)`) in
    let cont = find_th (fun c ->
      c = mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,
                          mk_pair(idt,mk_comb(`val:int32->num`,hwt))),
                  `(pb:int64,16384)`)) in
    let innz = MP (SPECL [idt; hwt; `pb:int64`; `16384`]
                         S2N_RFH_IN_NZ_GEN)
                  (CONJ cont bnz) in
    MAP_EVERY ASSUME_TAC [guard; innz]);;

let S2N_RFH_BL_CALL7_TAC k =
  W(fun (asl,w) ->
    let blw = snd(find (fun (n,_) -> n = "blw") asl) in
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    S2N_RFH_SUB6_TAC (S2N_RFH_DROP_MEM_TAC (fun _ -> true))
      (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, blw)
      (map (vsubst [sv,`s:armstate`])
        [`word_add (stackpointer:int64) (word 4616)`;
         `read X30 s`; `read SP s`; `ebl:int32`;
         `read (memory :> bytes64(word_add (conn:int64) (word 1712))) s`;
         `read (memory :> bytes32(word_add (conn:int64) (word 1744))) s`;
         `ifl1:byte`;
         `read (memory :> bytes32(cfg:int64)) s`;
         `read (memory :> bytes32(word_add (cfg:int64)
                                  (word s2n_config__max_blinding))) s`;
         `read (memory :> bytes32(word_add (conn:int64)
                                  (word s2n_connection__blinding))) s`;
         `read (memory :> bytes(ka:int64,kl:num)) s`;
         `pb:int64`; `16384`]) k);;

let S2N_RFH_VIEW_NONOV_TAC (idt:term) (hwt:term) =
  W(fun (asl,w) ->
    let find_th p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let blk = `(pb:int64,16384)` in
    let view = mk_pair(idt,mk_comb(`val:int32->num`,hwt)) in
    let cont = find_th (fun c ->
      c = mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,view),blk)) in
    let ths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),y) when a = blk ->
          let th' = PURE_ONCE_REWRITE_RULE[S2N_RFH_NONOV_SYM] th in
          MP (ISPECL [view; y; blk] CONTAINED_NONOVERLAPPING) (CONJ cont th')
      | Comb(Comb(Const("nonoverlapping",_),y),b) when b = blk ->
          MP (ISPECL [view; y; blk] CONTAINED_NONOVERLAPPING) (CONJ cont th)
      | _ -> failwith "no") asl in
    MAP_EVERY (fun th -> ASSUME_TAC th THEN
                 ASSUME_TAC (REWRITE_RULE[NONOVERLAPPING_CLAUSES] th)) ths);;

let S2N_RFH_LA_SEG3 = [
  S2N_RFH_STEP "tailsplit"
   (S2N_RFH_TAIL_SPLIT_TAC);
  S2N_RFH_ROT 1;
  S2N_RFH_STEP "ni"
   (S2N_RFH_NI_TAC);
  S2N_RFH_STEP "abbrev"
   ((ABBREV_TAC `ebl = read (memory :> bytes32(word_add tlsb (word
     tls_s2n_errno))) s2` THEN
      ABBREV_TAC `ifl1 = read (memory :> bytes8(word_add conn (word
        s2n_connection__in__alloced))) s2`));
  S2N_RFH_STEP "offlen"
   ((SUBGOAL_THEN `off + val(len:int16) <= 16384` ASSUME_TAC THENL
      [S2N_RFH_ARITH_VARS_TAC [`hF':num`; `m':num`; `m:num`; `off:num`;
        `bwc:int32`; `brc:int32`; `hwc:int32`; `bsize:int32`; `ball:int32`;
        `len:int16`];
       ALL_TAC]));
  S2N_RFH_STEP "cont"
   ((SUBGOAL_THEN `contained (word_add (pb:int64) (word off),
                               val(word_zx(len:int16):int32))
                              (pb,16384)` ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_RFH_VIEW_CONT THEN REWRITE_TAC[S2N_RFH_ZX16_32] THEN
       FIRST_ASSUM ACCEPT_TAC; ALL_TAC]));
  S2N_RFH_STEP "normcons"
   (S2N_RFH_NORM_CONS_TAC);
  S2N_RFH_STEP "snap24"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "blw"
   (S2N_RFH_T2_BLW_TAC);
  S2N_RFH_STEP "blockreg"
   ((S2N_RFH_BLOCK_IN_REGIONS_TAC `pb:int64` `s2:armstate`));
  S2N_RFH_STEP "blockfacts"
   ((S2N_RFH_BLOCK_FACTS2_TAC `pb:int64` `s2:armstate`));
  S2N_RFH_STEP "blockfilter"
   ((S2N_RFH_BLOCK_FILTER_TAC `pb:int64` `s2:armstate`));
  S2N_RFH_STEP "casefacts"
   ((S2N_RFH_BL_CASEFACTS_GEN_TAC `word_add (pb:int64) (word off)`
     `word_zx(len:int16):int32`));
  S2N_RFH_STEP "steps"
   ((ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (3--4)));
  S2N_RFH_STEP "viewnonov"
   ((S2N_RFH_VIEW_NONOV_TAC `word_add (pb:int64) (word off)`
     `word_zx(len:int16):int32`));
  S2N_RFH_STEP "blcall7"
   ((S2N_RFH_BL_CALL7_TAC 5));
  S2N_RFH_STEP "run"
   (S2N_RFH_MAIN_RUN6_TAC);
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "cf-heap"
   ((CONJ_TAC THENL [S2N_RFH_AHEAP_TAC; ALL_TAC]));
  S2N_RFH_STEP "cf-wit"
   ((EXISTS_TAC `m + m':num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC
     `hF':num` THEN
      EXISTS_TAC `0`));
  S2N_RFH_STEP "cf-simp"
   ((REWRITE_TAC[SUB_REFL; ADD_CLAUSES]));
  S2N_RFH_STEP "cf-facts"
   (S2N_RFH_CFB_FACTS_TAC);
  S2N_RFH_STEP "cf-sel"
   ((REWRITE_TAC[ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) +
     (m + m') < 5)`;
                  ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
                    + (m + m') < 5 + val(len:int16))`]));
  S2N_RFH_STEP "cf-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "g0"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g1"
   ((MATCH_MP_TAC S2N_RFH_INP_COMPOSE THEN FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g2"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF':num`]));
  S2N_RFH_STEP "g3"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`; `bhwm:int32`]));
  S2N_RFH_STEP "g4"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`]));
  S2N_RFH_STEP "g5"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g6"
   (S2N_RFH_C2C_TAC);
  S2N_RFH_STEP "disj"
   ((DISJ1_TAC THEN REPEAT CONJ_TAC));
  S2N_RFH_STEP "nb"
   (S2N_RFK_BLIND_NB_TAC);
  S2N_RFH_STEP "wa"
   ((FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
         can (find_term ((=) `ifl1:byte`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN BITBLAST_TAC));
  S2N_RFH_STEP "am"
   ((EXISTS_TAC `m'':num` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `am':num` THEN
     ASM_REWRITE_TAC[]));
  S2N_RFH_STEP "g8"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~(16384 < 5 +
               val(len:int16))` && rand c = `off = 5`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `5 + val(len:int16) <= 16384`) THEN ARITH_TAC));
  S2N_RFH_STEP "g9"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `16384 < 5 +
               val(len:int16)` && rand c = `off = 0`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `16384 < 5 + val(len:int16)`) THEN ARITH_TAC));
  ];;

let S2N_RFH_LA_SEG4 = [
  S2N_RFH_ROT 1;
  S2N_RFH_STEP "retsplit"
   (S2N_RFH_RET_SPLIT_TAC);
  S2N_RFH_STEP "normcons"
   (S2N_RFH_NORM_CONS_TAC);
  S2N_RFH_STEP "snap"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "ret-heap"
   ((CONJ_TAC THENL [S2N_RFH_AHEAP_TAC; ALL_TAC]));
  S2N_RFH_STEP "ret-wit"
   ((EXISTS_TAC `m + m':num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC
     `hF':num` THEN
      EXISTS_TAC `0`));
  S2N_RFH_STEP "ret-simp"
   ((REWRITE_TAC[SUB_REFL; ADD_CLAUSES]));
  S2N_RFH_STEP "ret-facts"
   (S2N_RFH_CFB_FACTS_TAC);
  S2N_RFH_STEP "ret-sel"
   ((REWRITE_TAC[ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32)) +
     (m + m') < 5)`;
                  ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
                    + (m + m') < 5 + val(len:int16))`]));
  S2N_RFH_STEP "ret-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "g0"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g1"
   ((MATCH_MP_TAC S2N_RFH_INP_COMPOSE THEN FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g2"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF':num`]));
  S2N_RFH_STEP "g3"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`; `bhwm:int32`]));
  S2N_RFH_STEP "g4"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`]));
  S2N_RFH_STEP "g5"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g6"
   (S2N_RFH_C2C_TAC);
  S2N_RFH_STEP "early"
   ((DISJ1_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[S2N_RFK_NB_CODES];
        EXISTS_TAC `am':num` THEN REWRITE_TAC[] THEN EXISTS_TAC `am':num` THEN
          ASM_REWRITE_TAC[]]));
  S2N_RFH_STEP "g8"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~(16384 < 5 +
               val(len:int16))` && rand c = `off = 5`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `5 + val(len:int16) <= 16384`) THEN ARITH_TAC));
  S2N_RFH_STEP "g9"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `16384 < 5 +
               val(len:int16)` && rand c = `off = 0`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `~(5 + val(len:int16) <= 16384)`) THEN ARITH_TAC));
  S2N_RFH_STEP "normcons"
   (S2N_RFH_NORM_CONS_TAC);
  S2N_RFH_STEP "snap"
   ((S2N_RFH_SNAPSHOT_TAC `s2:armstate`));
  S2N_RFH_STEP "final"
   (S2N_RFH_FINAL_TAC);
  S2N_RFH_STEP "ret-facts"
   (S2N_RFH_CFB_FACTS_TAC);
  S2N_RFH_STEP "open-heap"
   ((CONJ_TAC THENL [S2N_RFH_AHEAP_TAC; ALL_TAC]));
  S2N_RFH_STEP "ret-wit"
   ((EXISTS_TAC `m + m':num` THEN EXISTS_TAC `off:num` THEN EXISTS_TAC
     `hF':num`));
  S2N_RFH_STEP "ret-sel"
   ((REWRITE_TAC[SUB_REFL; ADD_CLAUSES] THEN
      REWRITE_TAC[ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
        + (m + m') < 5)`;
                  ASSUME `~(val(hwc:int32) + (val(bwc:int32) - val(brc:int32))
                    + (m + m') < 5 + val(len:int16))`]));
  S2N_RFH_STEP "ret-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "g0"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g1"
   ((MATCH_MP_TAC S2N_RFH_INP_COMPOSE THEN FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g2"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF':num`]));
  S2N_RFH_STEP "g3"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`; `bhwm:int32`]));
  S2N_RFH_STEP "g4"
   (S2N_RFH_ARITH_VARS_TAC (xs0 @ [`hF:num`; `hF':num`]));
  S2N_RFH_STEP "g5"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "g6"
   (S2N_RFH_C2C_TAC);
  S2N_RFH_STEP "open1"
   ((DISJ2_TAC THEN EXISTS_TAC `pt:byte list` THEN EXISTS_TAC `am'':num`));
  S2N_RFH_STEP "open-conj"
   ((REPEAT CONJ_TAC));
  S2N_RFH_STEP "og0"
   (S2N_RFH_OPENB_G0_TAC);
  S2N_RFH_STEP "og1"
   (S2N_RFH_KA_EQ_TAC);
  S2N_RFH_STEP "og2"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "og2b"
   ((AP_TERM_TAC THEN S2N_RFH_ARITH_VARS_TAC xs0));
  S2N_RFH_STEP "og3"
   (S2N_RFH_OPENB_G3_TAC);
  S2N_RFH_STEP "og4"
   ((REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]));
  S2N_RFH_STEP "og5"
   ((FIRST_ASSUM ACCEPT_TAC));
  S2N_RFH_STEP "og6"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `~(16384 < 5 +
               val(len:int16))` && rand c = `off = 5`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `5 + val(len:int16) <= 16384`) THEN ARITH_TAC));
  S2N_RFH_STEP "og7"
   ((DISCH_TAC THEN
             S2N_RFH_FINDTH (fun c -> is_imp c && lhand c = `16384 < 5 +
               val(len:int16)` && rand c = `off = 0`)
               (fun th -> MATCH_MP_TAC th) THEN
             MP_TAC(ASSUME `~(5 + val(len:int16) <= 16384)`) THEN ARITH_TAC));
  ];;

let S2N_RFH_LA_STEPS = S2N_RFH_LA_SEG1 @ S2N_RFH_LA_SEG2 @ S2N_RFH_LA_SEG3 @
  S2N_RFH_LA_SEG4;;

(* ------------------------------------------------------------------------- *)
(* The proof of the statement of the proof: the cases of in_status and of    *)
(* the number of header bytes already read.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RFH_T2_LT5_STEPS = S2N_RFH_LB_STEPS @ S2N_RFH_LA_STEPS;;

let S2N_RFH_T2_INT_TAC =
  S2N_RFH_B2_INTRO_TAC THEN
  ASM_CASES_TAC `isv:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RFH_T2_ISV1_TAC;
    ASM_CASES_TAC `val(hwc:int32) = 5` THENL
     [S2N_RFH_SEQ_TAC S2N_RFH_HWC5_STEPS;
      S2N_RFH_SEQ_TAC S2N_RFH_T2_LT5_STEPS]];;

let S2N_RFH_T2_INT_STMT =
  s2n_rfh_internal
   S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () = if frees S2N_RFH_T2_INT_STMT <> [] then failwith "T2 INT frees";;

let S2N_RFH_T2_INT = prove(S2N_RFH_T2_INT_STMT, S2N_RFH_T2_INT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem of the statement of the file from the theorem of the proof    *)
(* (which has the window variable sw): the case sw = skh + cbw - 256         *)
(* ------------------------------------------------------------------------- *)

let S2N_RFH_T2_FINAL_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hth ->
    let c256 = find (fun th -> concl th = `256 <= cbw`) (CONJUNCTS hth) in
    let lem = MP (ARITH_RULE `256 <= cbw
                  ==> (skh + cbw - 256) + 4624 = skh + 4368 + cbw`) c256
    and lem2 = MP (ARITH_RULE `256 <= cbw
                   ==> skh + cbw = (skh + cbw - 256) + 256`) c256 in
    let vs,_ = strip_forall(concl S2N_RFH_T2_INT) in
    let inst = SPECL (map (fun v ->
      if v = `sw:num` then `skh + cbw - 256` else v) vs) S2N_RFH_T2_INT in
    ACCEPT_TAC(MP (REWRITE_RULE[lem] inst)
                  (end_itlist CONJ (CONJUNCTS hth @ [lem2]))));;

let S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RFH_T2_FINAL_TAC);;
