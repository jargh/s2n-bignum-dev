(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_extensions_send_spec.ml: the three     *)
(* cases of the list (a HelloRetryRequest, the actual protocol version at    *)
(* most TLS 1.2, or TLS 1.3), each with the call of                          *)
(* s2n_is_hello_retry_message, the branch on its result and on the version,  *)
(* the call of s2n_extension_list_send for the list (its theorem specialized *)
(* to the id of the list), its errors, and the test of the 2 bytes of an     *)
(* empty block of extensions, which s2n_stuffer_wipe_n removes.              *)
(*                                                                           *)
(* The constant data of the list (the entry, the array, the types and the    *)
(* table of the ids) are quantified facts, which the simulation drops at the *)
(* first store: they are carried to the call of s2n_extension_list_send as   *)
(* the predicate s2n_sxs_data_gcc13_O2 of the state, which the frame of the  *)
(* path up to the call (the stack and registers) preserves                   *)
(* (S2N_SXS_DATA_PRESERVED), as in s2n_extension_list_send_proof.ml. The     *)
(* bitmap of the requests sent that s2n_extension_list_send leaves is        *)
(* carried over the removal of an empty block, which writes the cursors of   *)
(* the stuffer (inside the connection in the case of handshake.io).          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SXS_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_server_extensions_send"];;

(* ------------------------------------------------------------------------- *)
(* The constant data of the list as a predicate of the state (a1 and a2 are  *)
(* the addresses of the pointer to the array and of the count in the entry), *)
(* and its preservation by the frame of the path up to the call.            *)
(* ------------------------------------------------------------------------- *)

let s2n_sxs_data_gcc13_O2 = new_definition
 `s2n_sxs_data_gcc13_O2 (pc:num) (a1:int64) (a2:int64) (arr:int64) (n:num)
     (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
     (sendf:num->int64) (shouldf:num->int64) (s:armstate) <=>
    read (memory :> bytes64 a1) s = arr /\
    read (memory :> bytes8 a2) s = word n /\
    (!i. i < 60
         ==> read (memory :> bytes8
                    (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i))) /\
    (!j. j < n
         ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
             tys j /\
             read (memory :> bytes16(tys j)) s = iana j /\
             read (memory :> bytes8(word_add (tys j)
                    (word s2n_extension_type__is_response))) s = resp j /\
             read (memory :> bytes16(word_add (tys j)
                    (word s2n_extension_type__minimum_version))) s = minv j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__send))) s = sendf j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__should_send))) s = shouldf j)`;;

let s2n_sxs_frame_gcc13_O2 = new_definition
 `s2n_sxs_frame_gcc13_O2 (stackpointer:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 464),464)]`;;

(* A read over the writes of a frame, with the nonoverlapping facts of the   *)
(* assumptions                                                               *)

let S2N_SXS_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SXS_DATA_PRESERVED = prove
 (`!pc a1 a2 arr n tys iana resp minv sendf shouldf stackpointer.
     ALL (nonoverlapping (word_sub stackpointer (word 464),464))
         [a1,8; a2,1; word(pc + data_s2n_extension_ianas_to_ids),60;
          arr,8 * n] /\
     (!j. j < n
          ==> nonoverlapping (tys j,40)
                             (word_sub stackpointer (word 464),464))
     ==> !s s'.
           s2n_sxs_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
            shouldf s /\
           s2n_sxs_frame_gcc13_O2 stackpointer s s'
           ==> s2n_sxs_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
                shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_sxs_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sxs_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_SXS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_SXS_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_SXS_READ_FRAME_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (tys:num->int64) j` THEN
    S2N_SXS_READ_FRAME_TAC THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_extension_list_send for the list k (a numeral below    *)
(* 10), with val(word k) and the addresses of the entry reduced.             *)
(* ------------------------------------------------------------------------- *)

let S2N_SXS_PCADD_CONV tm =
  match tm with
    Comb(Comb(Const("+",_),Var("pc",_)),e) when not(is_numeral e) &&
       frees e = [] -> RAND_CONV NUM_REDUCE_CONV tm
  | _ -> failwith "S2N_SXS_PCADD_CONV";;

let S2N_SXS_NUMLE_CONV tm =
  match tm with
    Comb(Comb(Const("<=",_),a),b) when is_numeral a && is_numeral b ->
      NUM_LE_CONV tm
  | Comb(Comb(Const("<",_),a),b) when is_numeral a && is_numeral b ->
      NUM_LT_CONV tm
  | _ -> failwith "S2N_SXS_NUMLE_CONV";;

let S2N_SXS_LIST_SEND k =
  let kt = mk_small_numeral k in
  let th = SPEC (mk_comb(`word:num->int32`,kt))
             S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV (mk_comb(`val:int32->num`,
                                      mk_comb(`word:num->int32`,kt))) in
  CONV_RULE(REWRITE_CONV[vth] THENC
            DEPTH_CONV(S2N_SXS_PCADD_CONV ORELSEC S2N_SXS_NUMLE_CONV) THENC
            REWRITE_CONV[]) th;;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_stuffer_wipe_n for the 2 bytes of an empty block of    *)
(* extensions just written at the write cursor wc of a valid stuffer: the    *)
(* cursors return to rc and wc.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SXS_WIPE2 = prove
 (`!stuffer bdata size rc wc pc returnaddress stackpointer tga msf tlsb
    ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc + 2 <= val size /\
     val bdata + val size <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size;
       ea,el; bdata,val size] /\
     ALL (nonoverlapping (bdata,val size))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size;
       ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_wipe_n) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = word 2 /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word_add wc (word 2) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read X0 s = word 0 /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64);
                      memory :> bytes(word_add stuffer (word 24),8);
                      memory :> bytes(word_add bdata (word(val wc)),2);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stuffer:int64`; `word 2:int32`; `bdata:int64`;
    `size:int32`; `rc:int32`; `word_add wc (word 2):int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  SUBGOAL_THEN `val(word_add wc (word 2):int32) = val(wc:int32) + 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    MP_TAC(ISPEC `size:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `2 MOD 2 EXP 32 = 2 /\
                  (val(wc:int32) + 2) MOD 2 EXP 32 = val wc + 2`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word 2:int32) = 2` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `MIN 2 (w + 2) = 2 /\ (w + 2) - 2 = w`;
                  ARITH_RULE `~(2 = 0)`] THEN
  SUBGOAL_THEN `MIN (val(rc:int32)) (val(wc:int32)) = val rc` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[WORD_VAL]] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    SUBSUMED_MAYCHANGE_TAC;
    REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The difference of the data available in the stuffer before and after the  *)
(* list, as the code computes it, and the normalization of the zero          *)
(* extensions in the facts that have them.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SXS_DIFF = prove
 (`!(rc:int32) wc L.
     word_sub (word_add rc (word_add wc (word L))) (word_add wc rc) = word L`,
  CONV_TAC WORD_RULE);;

let S2N_SXS_ZX_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = "word_zx"))
           (concl th)
    then REWRITE_RULE[WORD_ZX_ZX_32_64; S2N_SXS_DIFF] th else th);;

(* The byte av zero-extended to 64 bits and truncated to 32, and the        *)
(* condition HI after CMP w0, #33 for the zero-extended byte                 *)

let S2N_SXS_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 64 = val x /\
                val(x:byte) MOD 2 EXP 32 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;


let S2N_SXS_HI33 = prove
 (`!av:byte.
     (&(val(word_zx av:int32)) - &33:int =
      &(val(word_sub (word_zx av:int32) (word 33))) /\
      ~(val(word_sub (word_zx av:int32) (word 33)) = 0)) <=>
     33 < val av`,
  GEN_TAC THEN
  MP_TAC(GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MP_TAC(ISPEC `av:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN SUBGOAL_THEN `val(av:byte) MOD 2 EXP 32 = val av`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

(* The test of the 2 bytes when the extensions es are written                *)

let S2N_SXS_NOT2 = prove
 (`!es. ~(es = []) /\ ~(2 EXP 16 <= LENGTH(tls_list tls_extension es))
        ==> ~(val(word_sub (word(LENGTH(tls_extensions es))) (word 2):int32) =
              0)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `4 <= LENGTH(tls_list tls_extension (es:tls_exts))`
  MP_TAC THENL
   [UNDISCH_TAC `~(es:tls_exts = [])` THEN
    SPEC_TAC(`es:tls_exts`,`es:tls_exts`) THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[NOT_CONS_NIL; TLS_LIST_CLAUSES; LENGTH_APPEND] THEN
    SPEC_TAC(`h:int16#byte list`,`h:int16#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; tls_extension; LENGTH_APPEND;
                LENGTH_TLS_U16; LENGTH_TLS_VECTOR] THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(2 EXP 16 <= LENGTH(tls_list tls_extension (es:tls_exts)))` THEN
  REWRITE_TAC[tls_extensions; LENGTH_TLS_VECTOR] THEN
  SPEC_TAC(`LENGTH(tls_list tls_extension (es:tls_exts))`,`l:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `(2 + l) MOD 2 EXP 32 = 2 + l /\ 2 MOD 2 EXP 32 = 2`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SXS_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_SXS_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN S2N_SXS_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SXS_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let ihrm = sim S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wipe = sim S2N_SXS_WIPE2 in
  let lsargs =
   [`conn:int64`; `out:int64`; `ins:bool`; `n:num`; `arr:int64`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `d:num->byte list`; `err:num->num`; `cc:num`;
    `av:byte`; `rcv:num`; `snt:num`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`] in
  let es = `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n` in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  (* The data of the list at the state k, from s0 and the frame so far     *)
  let data_tac a1 a2 k =
    let dt = list_mk_comb(`s2n_sxs_data_gcc13_O2`,
      [`pc:num`; a1; a2; `arr:int64`; `n:num`; `tys:num->int64`;
       `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
       `sendf:num->int64`; `shouldf:num->int64`]) in
    SUBGOAL_THEN (mk_comb(dt,state k)) ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_sxs_frame_gcc13_O2")) (concl th))) THEN
      EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_sxs_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_sxs_data_gcc13_O2] o
      check (fun th -> concl th = mk_comb(dt,state k))) in
  (* The facts for the call of s2n_extension_list_send at the step c       *)
  let call_facts k c =
    let s = state (c - 1) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`;
                          mk_comb(`word:num->int32`,mk_small_numeral k),
                          `w:int32`] `read W0 s = w`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] in
  (* The start of a case: the frame, the data at s0 and their preservation *)
  let start a1 a2 =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN (list_mk_comb(`s2n_sxs_data_gcc13_O2`,
      [`pc:num`; a1; a2; `arr:int64`; `n:num`; `tys:num->int64`;
       `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
       `sendf:num->int64`; `shouldf:num->int64`; `s0:armstate`]))
    ASSUME_TAC THENL
     [REWRITE_TAC[s2n_sxs_data_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; a1; a2; `arr:int64`; `n:num`; `tys:num->int64`;
      `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
      `sendf:num->int64`; `shouldf:num->int64`; `stackpointer:int64`]
      S2N_SXS_DATA_PRESERVED) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `tys:num->int64`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
      ASM_REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ARM_STEPS_TAC ex (1--8) THEN
    ihrm [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
          `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] 9 in
  (* After the call of s2n_extension_list_send at the step c: its errors,  *)
  (* or the test of the 2 bytes and the removal of an empty block          *)
  let errexit c =
    ARM_STEPS_TAC ex ((c + 1)--(c + 7)) THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let empty_tac c =
    RULE_ASSUM_TAC(REWRITE_RULE[tls_extensions; TLS_LIST_CLAUSES;
                                LENGTH_TLS_VECTOR; LENGTH; ADD_CLAUSES]) THEN
    ARM_STEPS_TAC ex ((c + 1)--(c + 5)) THEN S2N_SXS_ZX_TAC THEN
    ARM_STEPS_TAC ex ((c + 6)--(c + 9)) THEN
    SUBGOAL_THEN (vsubst [state(c + 9),`s:armstate`] `read W1 s = word 2`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    wipe [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
          `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `msf:int64`;
          `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] (c + 10) THEN
    ARM_STEPS_TAC ex ((c + 11)--(c + 15)) THEN
    REWRITE_TAC[s2n_server_extensions_gcc13_O2; tls_option; tls_extensions;
                TLS_LIST_CLAUSES; LENGTH_TLS_VECTOR; LENGTH; ADD_CLAUSES;
                WORD_ADD_0] THEN
    S2N_SXS_FINAL_TAC THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    CONV_TAC WORD_REDUCE_CONV
  and nonempty_tac c =
    ARM_STEPS_TAC ex ((c + 1)--(c + 5)) THEN S2N_SXS_ZX_TAC THEN
    MP_TAC(SPEC es S2N_SXS_NOT2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC ex [c + 6] THEN S2N_SXS_ZX_TAC THEN
    ARM_STEPS_TAC ex ((c + 7)--(c + 12)) THEN
    ASM_REWRITE_TAC[s2n_server_extensions_gcc13_O2; tls_option] THEN
    S2N_SXS_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let after k c =
    let ls = sim (S2N_SXS_LIST_SEND k) in
    let call = ls lsargs c in
    call_facts k c THEN
    SUBGOAL_THEN `416 <= val(word_sub stackpointer (word 48):int64)`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `464 <= val(stackpointer:int64)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!j. j < n
           ==> ALL (nonoverlapping ((tys:num->int64) j,40))
                [word_sub (word_sub stackpointer (word 48)) (word 416),416;
                 tlsb,libs2n_tls_size; conn,s2n_connection_size]) /\
      (!j. j < n
           ==> ALL (nonoverlapping ((tys:num->int64) j,40))
                [out,40; bdata:int64,val(bsize:int32)])`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `tys:num->int64`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
      ASM_REWRITE_TAC[ALL] THEN ABBREV_TAC `t = (tys:num->int64) j` THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THENL
     [call THEN errexit c; ALL_TAC] THEN
    ASM_CASES_TAC
     `s2n_els_error_gcc13_O2 iana resp minv b d err av rcv
       (val(bsize:int32)) (val(wc:int32) + 2) n = NONE` THENL
     [ALL_TAC; call THEN errexit c] THEN
    ASM_CASES_TAC
     `2 EXP 16 <= LENGTH(tls_list tls_extension
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                            n))`
    THENL [call THEN errexit c; ALL_TAC] THEN
    SUBGOAL_THEN `val(wc:int32) + 2 <= val(bsize:int32)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_imp(concl th) && lhand(concl th) = `bdata:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(val(bsize:int32) < val(wc:int32) + 2)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC (mk_eq(es,`[]:tls_exts`)) THENL
     [call THEN empty_tac c; call THEN nonempty_tac c] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `ins:bool`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `n:num`; `arr:int64`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `d:num->byte list`; `err:num->num`; `cc:num`; `av:byte`;
    `rcv:num`; `snt:num`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR (snd(CONJ_PAIR(snd(CONJ_PAIR rest)))) in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC th) THEN
  (* The bitmap of the requests sent is separate from the stuffer           *)
  SUBGOAL_THEN `nonoverlapping (out:int64,40) (word_add conn (word 80),3)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
      lhand(rator(concl th)) = `ins:bool`)) THEN
    COND_CASES_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC; ALL_TAC] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
     (val(mn:int32)) = HELLO_RETRY_MSG` THENL
   [(* A HelloRetryRequest: the list 1 *)
    ASM_REWRITE_TAC[s2n_server_extensions_list_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV S2N_SXS_PCADD_CONV) THEN
    start `word(pc + 1048904):int64` `word(pc + 1048912):int64` THEN
    ARM_STEPS_TAC ex (10--14) THEN
    data_tac `word(pc + 1048904):int64` `word(pc + 1048912):int64` 14 THEN
    after 1 15;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(av:byte) <= 33` THEN
  ASM_REWRITE_TAC[s2n_server_extensions_list_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV S2N_SXS_PCADD_CONV) THENL
   [(* TLS 1.2 or below: the list 2 *)
    start `word(pc + 1048920):int64` `word(pc + 1048928):int64` THEN
    ARM_STEPS_TAC ex (10--15) THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SXS_ZX8; S2N_SXS_HI33; GSYM NOT_LE] THEN
    ARM_STEPS_TAC ex (16--17) THEN
    data_tac `word(pc + 1048920):int64` `word(pc + 1048928):int64` 17 THEN
    after 2 18;
    (* TLS 1.3: the list 3 *)
    start `word(pc + 1048936):int64` `word(pc + 1048944):int64` THEN
    ARM_STEPS_TAC ex (10--15) THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SXS_ZX8; S2N_SXS_HI33; GSYM NOT_LE] THEN
    ARM_STEPS_TAC ex (16--17) THEN
    data_tac `word(pc + 1048936):int64` `word(pc + 1048944):int64` 17 THEN
    after 3 18]);;
