(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_update_u16_spec.ml: the stack region is  *)
(* put in the form (word_sub sp (word sk'),sk' + 32) of utils/alloc_call.ml  *)
(* (sk' = sk + 96, sp the stack pointer of the call), whose facts split into *)
(* those of the frame and of the window of s2n_hmac_update below it          *)
(* (ALLOC_STACK_TAC); the 16-bit argument is the low half of the ghost x1 of *)
(* X1; the representation of the HMAC state is frozen over the stores of the *)
(* frame (as in s2n_record_parse_stream_proof.ml: a fact about any state     *)
(* with the same 432 bytes of the state) and thawed at the call, which uses  *)
(* the theorem of s2n_hmac_update for the size 2 (UPDATE2), after a case     *)
(* split on the overflow of the number of bytes absorbed; the two bytes in   *)
(* the frame are tls_u16 n (BYTELIST2 and TLS_U16). The frame at the end is  *)
(* shown with ALLOC_CONTAINED_TAC (FRAME_TAC, as in                          *)
(* s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13_proof.ml).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_update_u16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HMAC_UPDATE_U16_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_hmac_update_u16"];;

(* ------------------------------------------------------------------------- *)
(* The two bytes of the frame, and tls_u16 as two bytes.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HMU16_BYTELIST2 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,2)) s =
     [word_subword (read (memory :> bytes16 a) s) (0,8);
      word_subword (read (memory :> bytes16 a) s) (8,8)]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT] THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; BYTES8_ELEMENT; READ_ELEMENT] THEN
  REWRITE_TAC[CONS_11] THEN CONV_TAC WORD_BLAST);;

let S2N_HMU16_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word_subword w (8,8); word_subword w (0,8)]`,
  GEN_TAC THEN
  REWRITE_TAC[tls_u16; tls_uint; ARITH_RULE `2 = SUC(SUC 0)`;
              bytelist_of_num; REVERSE; APPEND; CONS_11; word_subword] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* The representation of an HMAC state depends only on its 432 bytes (as in  *)
(* s2n_record_parse_stream_proof.ml).                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HMU16_SUBREAD = prove
 (`!(a:int64) n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add a (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add (a:int64) (word k),l)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HMU16_SUBREADS = prove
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
  MATCH_MP_TAC S2N_HMU16_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_HMU16_FRAME_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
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
                 S2N_HMU16_SUBREADS in
      let th1 = MP th eqth in
      let idx = assoc c ["bytes64",0; "bytes32",1; "bytes16",2; "bytes8",3] in
      let th2 = el idx (CONJUNCTS th1) in
      let th3 = MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2)))) in
      if k = 0 then REWRITE_RULE[WORD_ADD_0] th3 else th3 in
    REWRITE_TAC(map one reads));;

let S2N_HMU16_STATE_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key msg
    s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st,432)) s'
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s')`,
  S2N_HMU16_FRAME_TAC);;

let S2N_HMU16_CTXS_FRAME = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m st ictx ikctx octx okctx
    s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st,432)) s'
     ==> (s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s <=>
          s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s')`,
  S2N_HMU16_FRAME_TAC);;

let S2N_HMU16_FROZEN = prove
 (`(!pc mds (mdr:num->int64->num->byte list->bool)
     (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key msg
     s0.
      s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
        msg s0
      ==> !s. read (memory :> bytes(st,432)) s =
              read (memory :> bytes(st,432)) s0
              ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                    okctx alg key msg s) /\
   (!pc (mdr:num->int64->num->byte list->bool) m st ictx ikctx octx okctx
     s0.
      s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s0
      ==> !s. read (memory :> bytes(st,432)) s =
              read (memory :> bytes(st,432)) s0
              ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx
                    s)`,
  MESON_TAC[S2N_HMU16_STATE_FRAME; S2N_HMU16_CTXS_FRAME]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_hmac_update for the size 2.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMU16_REDUCE_CONV =
  let has_exp t = can (find_term (fun x -> match x with
      Const("EXP",_) -> true | _ -> false)) t in
  let conv t = if has_exp t then failwith "S2N_HMU16_REDUCE_CONV"
               else (WORD_RED_CONV ORELSEC NUM_RED_CONV) t in
  DEPTH_CONV conv THENC REWRITE_CONV[];;

let S2N_HMU16_UPDATE2 =
  let th = SPECL [`st:int64`; `data:int64`; `word 2:int32`]
             S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`st:int64`; `data:int64`] (CONV_RULE S2N_HMU16_REDUCE_CONV th);;

(* ------------------------------------------------------------------------- *)
(* The address of the two bytes in the frame is not NULL.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HMU16_NONZERO = prove
 (`!sp:int64. aligned 16 sp ==> ~(word_add sp (word 24) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `sp:int64 = word_neg(word 24)` SUBST_ALL_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC DIVIDES_CONV)));;

(* ------------------------------------------------------------------------- *)
(* Freezing the representation of the state (state or ctxs) about the        *)
(* current state as a fact about any state with the same 432 bytes, and      *)
(* thawing it at the current state (as in s2n_record_parse_stream_proof.ml). *)
(* ------------------------------------------------------------------------- *)

let s2n_hmu16_pred tm =
  match strip_comb tm with
    (Const("s2n_hmac_state_gcc13_O2",_),l) -> (last l, el 5 l, true)
  | (Const("s2n_hmac_ctxs_gcc13_O2",_),l) -> (last l, el 3 l, false)
  | _ -> failwith "s2n_hmu16_pred";;

let s2n_hmu16_frozen tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_hmu16_pred c); c;;

let s2n_hmu16_count = ref 0;;

let S2N_HMU16_FREEZE_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let th = snd(find (fun (_,th) ->
      try let s,_,_ = s2n_hmu16_pred(concl th) in s = sv
      with Failure _ -> false) asl) in
    let _,st,isstate = s2n_hmu16_pred(concl th) in
    let () = s2n_hmu16_count := !s2n_hmu16_count + 1 in
    let v = mk_var("hb"^string_of_int(!s2n_hmu16_count),`:num`) in
    let reg = vsubst[st,`st:int64`; sv,`s:armstate`]
                `read (memory :> bytes(st:int64,432)) (s:armstate)` in
    let fth = MATCH_MP ((if isstate then CONJUNCT1 else CONJUNCT2)
                          S2N_HMU16_FROZEN) th in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
      can s2n_hmu16_frozen (concl th')))) THEN
    UNDISCH_THEN (concl th) (K ALL_TAC) THEN
    ASSUME_TAC fth THEN ABBREV_TAC(mk_eq(v,reg)));;

let S2N_HMU16_THAW_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) -> can s2n_hmu16_frozen (concl th)) asl) in
    let _,st,_ = s2n_hmu16_pred(s2n_hmu16_frozen(concl fz)) in
    let reg = vsubst[st,`st:int64`; sv,`s:armstate`]
                `read (memory :> bytes(st:int64,432)) (s:armstate)` in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = reg) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* ------------------------------------------------------------------------- *)
(* The fact read W2 s = v from read X2 s = word v, and                       *)
(* S2N_SUBROUTINE_SIM_TAC with the arguments named by the callee's variables *)
(* (as in s2n_record_parse_stream_proof.ml).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HMU16_WFACT_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    ASSUME_TAC(CONV_RULE(RAND_CONV(TRY_CONV WORD_REDUCE_CONV)) wth));;

let S2N_HMU16_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_HMU16_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_HMU16_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname' = "s"^string_of_int n in
    let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_HMU16_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_HMU16_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_HMU16_SIM_TAC: a precondition left")));;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk'),sk' + 32) contains the frame of  *)
(* the function and the window of the callee (ALLOC_CONTAINED_TAC).          *)
(* ------------------------------------------------------------------------- *)

let S2N_HMU16_SUBSUMED_TAC =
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
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HMU16_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HMU16_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The facts nonoverlapping r (stack) also with the stack region first, for  *)
(* ALLOC_STACK_TAC.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HMU16_FLIP_TAC =
  let is_stack tm =
    can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm in
  W(fun (asl,w) ->
    let flips = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b)
          when is_stack b && not(is_stack a) ->
          GEN_REWRITE_RULE I [NONOVERLAPPING_SYM] th
      | _ -> fail()) asl in
    MAP_EVERY ASSUME_TAC flips);;

(* ------------------------------------------------------------------------- *)
(* The arguments of the call of s2n_hmac_update.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMU16_ENV =
  ["pc",`pc:num`; "returnaddress",`read X30 s`; "stackpointer",`read SP s`;
   "tga",`tga:int64`; "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`;
   "ev",`ev:num`; "mdf",`mdf:int64`; "duf",`duf:int64`; "sk",`sk:num`;
   "ka",`ka:int64`; "kl",`kl:num`;
   "mdr",`mdr:num->int64->num->byte list->bool`; "ko",`ko:num->K`;
   "mds",`mds:num->int64`; "H",`H:num->byte list->byte list`;
   "ictx",`ictx:int64`; "ikctx",`ikctx:int64`; "octx",`octx:int64`;
   "okctx",`okctx:int64`; "alg",`alg:num`; "key",`key:byte list`;
   "msg",`msg:byte list`; "m",`m:num`; "st",`st:int64`;
   "data",`word_add stackpointer (word 24):int64`;
   "d",`tls_u16 (word_zx(x1:int64))`];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_UPDATE_U16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_UPDATE_U16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_UPDATE_U16_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`st:int64`; `n:int16`; `ictx:int64`; `ikctx:int64`;
    `octx:int64`; `okctx:int64`; `alg:num`; `key:byte list`; `msg:byte list`;
    `mds:num->int64`; `H:num->byte list->byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mdf:int64`;
    `duf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 128 = (sk + 96) + 32`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  (* The frame and the window of the callee *)
  S2N_HMU16_FLIP_TAC THEN ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP S2N_HMU16_NONZERO
    (ASSUME `aligned 16 (stackpointer:int64)`)) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The 16-bit argument *)
  SUBGOAL_THEN `n:int16 = word_zx(x1:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read (W1 :> bottom_16) s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                    DIMINDEX_16] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  (* The stores of the frame and of the two bytes *)
  S2N_HMU16_FREEZE_TAC THEN
  ARM_STEPS_TAC ex (1--7) THEN
  S2N_HMU16_THAW_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add stackpointer (word 24),2)) s7 =
    tls_u16 (word_zx(x1:int64))`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HMU16_BYTELIST2; S2N_HMU16_TLS_U16] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONS_11] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  S2N_HMU16_WFACT_TAC 2 THEN
  (* The call, for each case of the overflow, and the return *)
  ASM_CASES_TAC
   `2 EXP 64 <= s2n_hmac_block_gcc13_O2 alg + LENGTH(msg:byte list) + 2` THEN
  S2N_HMU16_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_HMU16_UPDATE2)
   S2N_HMU16_ENV 8 THEN
  S2N_HMU16_FREEZE_TAC THEN
  ARM_STEPS_TAC ex (9--10) THEN
  S2N_HMU16_THAW_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; UNWIND_THM1;
                 UNWIND_THM2] THEN ASM_REWRITE_TAC[];
     S2N_HMU16_FRAME_TAC]));;
