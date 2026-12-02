(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_extensions_send_spec.ml: the three     *)
(* cases of the list (a HelloRetryRequest, the actual protocol version at    *)
(* most TLS 1.2, or TLS 1.3), each with the call of                          *)
(* s2n_is_hello_retry_message, the branch on its result and on the version,  *)
(* the call of s2n_extension_list_send for the list (its theorem of          *)
(* s2n_extension_list_send_gen_spec.ml specialized to the id of the list),   *)
(* its failure, and the test of the 2 bytes of an empty block of extensions, *)
(* which s2n_stuffer_wipe_n removes.                                         *)
(*                                                                           *)
(* The constant data of the list (the entry, the array, the types and the    *)
(* table of the ids) are quantified facts, which the simulation drops at the *)
(* first store: they are carried to the call of s2n_extension_list_send as   *)
(* the predicate s2n_sxs_data_gcc13_O2 of the state, which the frame of the  *)
(* path up to the call (the stack and registers) preserves                   *)
(* (S2N_SXS_DATA_PRESERVED). The frame of the list has the owned regions of  *)
(* the allocator: its call uses the tactics of utils/alloc_call.ml (copied   *)
(* from s2n_extension_send_gen_proof.ml with the prefix S2N_SXSA_).          *)
(*                                                                           *)
(* The proof is that of the statement with the keeping contracts of the send *)
(* callbacks (the contents of AWS-LC's region carried to the call of the     *)
(* list, whose theorem keeps the value of the decoder); the statement with   *)
(* the generalized contracts follows from it for the decoder \m. T.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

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
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65744),65744)]`;;

(* A read over the writes of a frame, with the nonoverlapping facts of the   *)
(* assumptions                                                               *)

let S2N_SXS_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SXS_DATA_PRESERVED = prove
 (`!pc a1 a2 arr n tys iana resp minv sendf shouldf stackpointer.
     ALL (nonoverlapping (word_sub stackpointer (word 65744),65744))
         [a1,8; a2,1; word(pc + data_s2n_extension_ianas_to_ids),60;
          arr,8 * n] /\
     (!j. j < n
          ==> nonoverlapping (tys j,40)
                             (word_sub stackpointer (word 65744),65744))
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
(* The theorem of s2n_extension_list_send (gen) for the list k (a numeral   *)
(* below 10), with val(word k) and the addresses of the entry reduced.      *)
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
             S2N_EXTENSION_LIST_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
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

(* The room of the lengths l as a bound of the bytes of the extensions sent  *)
(* (as in s2n_extension_list_send_gen_proof.ml)                              *)

let S2N_SXS_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) l1 l2.
     tls_list e (APPEND l1 l2) = APPEND (tls_list e l1) (tls_list e l2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_SXS_LENGTH_EXTENSION = prove
 (`!t d. LENGTH(tls_extension(t,d)) = 4 + LENGTH d`,
  REWRITE_TAC[tls_extension; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_SXS_BYTES_SUC = prove
 (`!iana resp minv b d av rcv i.
     tls_list tls_extension
      (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv (SUC i)) =
     APPEND (tls_list tls_extension
              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i))
            (if s2n_els_sent_gcc13_O2 (iana i) (resp i) (minv i) (b i) av rcv
             then tls_extension(iana i,d i) else [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; S2N_SXS_TLS_LIST_APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; APPEND_NIL]);;

let S2N_SXS_ROOM_BOUND = prove
 (`!iana resp minv b d av rcv l i.
     (!j. j < i /\ s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j) (b j)
                    av rcv ==> LENGTH(d j) = l j)
     ==> LENGTH(tls_list tls_extension
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv i)) <=
         s2n_elsg_room_gcc13_O2 l i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[s2n_els_exts_gcc13_O2; s2n_elsg_room_gcc13_O2;
              TLS_LIST_CLAUSES; LENGTH; LE_REFL] THEN
  DISCH_TAC THEN
  REWRITE_TAC[GSYM s2n_els_exts_gcc13_O2; S2N_SXS_BYTES_SUC;
              LENGTH_APPEND] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[S2N_SXS_LENGTH_EXTENSION; LENGTH] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[LT] THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The tactics of utils/alloc_call.ml for the call of the list.             *)
(* ------------------------------------------------------------------------- *)
let S2N_SXSA_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SXSA_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_SXSA_CONTAINED_SUB THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c)))) THEN
             ARITH_TAC
         | _ ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC)
    | _ -> failwith "S2N_SXSA_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)

let S2N_SXSA_CONTAINED_DATA = prove
 (`!(a:int64) w k n b.
     w + k + n <= b
     ==> contained (word_add a (word(w + k)),n) (word_add a (word w),b - w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add a (word(w + k))) (word_add a (word w)):int64 =
    word k`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_SXSA_CONTAINED_DATA_TAC =
  MATCH_MP_TAC S2N_SXSA_CONTAINED_DATA THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      is_binary "<=" c && rand c = `val(bsize:int32)` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

(* A region at an offset from a base inside one at a smaller offset from the *)
(* same base, by the arithmetic of the numeric facts (as for the regions of  *)
(* the stuffer's data after the write cursors)                               *)

let S2N_SXSA_CONTAINED_ADD = prove
 (`!(a:int64) x y n m.
     y <= x /\ (x - y) + n <= m
     ==> contained (word_add a (word x),n) (word_add a (word y),m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add a (word x)) (word_add a (word y)):int64 =
                word(x - y)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`x - y:num`; `x - y:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE)) THEN
  REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC);;

let S2N_SXSA_CONTAINED_ADD_TAC =
  MATCH_MP_TAC S2N_SXSA_CONTAINED_ADD THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      let c' = if is_neg c then dest_neg c else c in
      (is_binary "<=" c' || is_binary "<" c') &&
      type_of(lhand c') = `:num` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_SXSA_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_SXSA_CONTAINED_TAC ORELSE
     S2N_SXSA_CONTAINED_DATA_TAC ORELSE S2N_SXSA_CONTAINED_ADD_TAC) in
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

let S2N_SXSA_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_SXSA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_SXSA_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_SXSA_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

let S2N_SXSA_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_SXSA_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_SXSA_SUB_NONOV = prove
 (`(!a n b m c k.
      contained (b,m) (a:int64,n) /\ nonoverlapping (a,n) (c:int64,k)
      ==> nonoverlapping (b,m) (c,k)) /\
   (!a n b m l:(int64#num)list.
      contained (b,m) (a:int64,n) /\ ALL (nonoverlapping (a,n)) l
      ==> ALL (nonoverlapping (b,m)) l)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SXSA_FRAME_SPLIT_CONV =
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

let S2N_SXSA_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_SXSA_FRAME_SPLIT_CONV tm in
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

let S2N_SXSA_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_SXSA_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_SXSA_FINAL_TAC sv =
  S2N_SXSA_IDEMPOT_TAC THEN S2N_SXSA_ALLOC_FINAL_STATE_TAC sv;;

let S2N_SXSA_STACK_BOUND = prove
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

let S2N_SXSA_STACK_NORM_CONV =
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

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_SXSA_SNAPSHOT_TAC sv =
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
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_SXSA_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ABBREV_TAC `t = (tys:num->int64) j` THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC]) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_SXSA_SUB_TAC (execth,subth) =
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
    S2N_SXSA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_SXSA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_SXSA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_SXSA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_SXSA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_SXSA_PLAIN_SUBSUMED_TAC =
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
      | _ -> S2N_SXSA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_SXSA_PLAIN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_SXSA_PLAIN_SUBSUMED_TAC;;


(* The blocks whose contents are carried are in the owned regions, and the  *)
(* snapshot of the allocator at s0 with them                                 *)

let S2N_SXS_BLOCKS_CONTAINED = prove
 (`!regions align heap_repr live alloc free (h:H) s blocks.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (!b. MEM b blocks ==> MEM b (live h))
     ==> ALL (\b. EX (contained b) regions) blocks`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_SXS_SNAP0_TAC =
  S2N_SXSA_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s0:armstate`; `blocks:(int64#num)list`]
                S2N_SXS_BLOCKS_CONTAINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;


(* The kex_params of the connection from its bytes                          *)

let S2N_SXS_KEX_READ = prove
 (`!(conn:int64) ins cc0 kx wc hwm fl s.
     kx < 2 EXP (8 * 440) /\
     read (memory :> bytes(conn,4280)) s =
     s2n_extension_send_io_gcc13_O2 ins
      (s2n_extension_send_put_gcc13_O2 cc0 592 440 kx) wc hwm fl
     ==> read (memory :> bytes(word_add conn (word 592),440)) s = kx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ins:bool`; `s2n_extension_send_put_gcc13_O2 cc0 592 440 kx`;
                 `wc:int32`; `hwm:int32`; `fl:byte`; `592`; `440`]
                S2N_EXTENSION_SEND_IO_BYTES) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_BYTES] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SXS_KEX0_TAC =
  MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                `hwm:int32`; `fl:byte`; `s0:armstate`] S2N_SXS_KEX_READ) THEN
  ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC;;

(* The ghosts of the end                                                     *)

let S2N_SXS_HEAP_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(snd(dest_exists w))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl) in
    let hv = rand(rator(concl hth)) in
    EXISTS_TAC hv THEN CONJ_TAC THENL
     [ACCEPT_TAC hth;
      FIRST [REWRITE_TAC[] THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

let S2N_SXS_KEX_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(lhand(snd(dest_exists w)))) in
    let kr = mk_comb(`read (memory :> bytes(word_add (conn:int64)
                        (word 592),440))`,s) in
    let kth = snd(find (fun (_,th) -> is_eq(concl th) &&
                         lhand(concl th) = kr) asl) in
    let kv = rand(concl kth) in
    EXISTS_TAC kv THEN CONJ_TAC THENL
     [ACCEPT_TAC kth; FIRST_ASSUM ACCEPT_TAC]);;

(* The ghost of AWS-LC's region at the end: its contents at the state (from *)
(* a fact if there is one), whose value of ko is that of the start           *)

let S2N_SXS_KA_POST_TAC =
  W(fun (asl,w) ->
    let v,bod = dest_exists w in
    let rd = lhand(lhand bod) in
    if not (is_comb rd && rator rd =
              `read (memory :> bytes(ka:int64,kl:num)):armstate->num`)
    then failwith "S2N_SXS_KA_POST_TAC" else
    let wit = try rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                  lhand(concl th) = rd) asl)))
              with Failure _ -> rd in
    EXISTS_TAC wit THEN ASM_REWRITE_TAC[] THEN NO_TAC);;

let S2N_SXS_GFINAL_TAC =
  W(fun (asl,w) -> S2N_SXSA_FINAL_TAC (rand w)) THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_SXS_HEAP_POST_TAC; S2N_SXS_KEX_POST_TAC; S2N_SXS_KA_POST_TAC;
         DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC;
         ALL_TAC];;

let S2N_SXS_DIFF2 = prove
 (`!(rc:int32) wc. word_sub (word_add rc (word_add wc (word 2)))
                            (word_add wc rc) = word 2`,
  CONV_TAC WORD_RULE);;

let S2N_SERVER_EXTENSIONS_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_EXTENSIONS_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SXS_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let ihrm = sim S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wipe = sim S2N_SXS_WIPE2 in
  let lsargs =
   [`conn:int64`; `out:int64`; `ins:bool`; `n:num`; `arr:int64`;
    `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `PS:num->num->bool`; `l:num->num`;
    `D:num->byte list->bool`; `cc:num`; `kx:num`; `av:byte`; `rcv:num`;
    `snt:num`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
    `ka:int64`; `kl:num`; `ko:num->K`; `m:num`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] in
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
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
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
    S2N_SXS_KEX0_TAC THEN S2N_SXS_SNAP0_TAC THEN
    ARM_STEPS_TAC ex (1--8) THEN
    ihrm [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
          `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] 9 in
  (* After the call of s2n_extension_list_send at the step c: its failure, *)
  (* or the test of the 2 bytes and the removal of an empty block          *)
  let errexit c =
    ARM_STEPS_TAC ex ((c + 1)--(c + 7)) THEN S2N_SXS_GFINAL_TAC in
  let empty_tac c =
    FIRST_X_ASSUM(fun th -> if concl th = mk_eq(es,`[]:tls_exts`)
                            then SUBST_ALL_TAC th THEN ASSUME_TAC th
                            else NO_TAC) THEN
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
    W(fun (asl,w) -> S2N_SXSA_FINAL_TAC (rand w)) THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_SXS_HEAP_POST_TAC; S2N_SXS_KEX_POST_TAC; S2N_SXS_KA_POST_TAC;
           DISJ1_TAC THEN EXISTS_TAC `d:num->byte list` THEN
           ASM_REWRITE_TAC[s2n_server_extensions_gcc13_O2; tls_option;
                           tls_extensions; TLS_LIST_CLAUSES;
                           LENGTH_TLS_VECTOR; LENGTH; ADD_CLAUSES;
                           WORD_ADD_0; READ_COMPONENT_COMPOSE;
                           bytelist_clauses] THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC;
           ALL_TAC]
  and nonempty_tac c =
    SUBGOAL_THEN
     (mk_neg(mk_binop `(<=):num->num->bool` `2 EXP 16`
       (mk_comb(`LENGTH:byte list->num`,
         mk_comb(`tls_list tls_extension`,es)))))
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                    `b:num->bool`; `d:num->byte list`; `av:byte`; `rcv:num`;
                    `l:num->num`; `n:num`] S2N_SXS_ROOM_BOUND) THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `D:num->byte list->bool`)) (concl th) &&
          not(can (find_term (fun t -> is_const t && fst(dest_const t) =
            "s2n_extension_send_send_kcontract_gcc13_O2")) (concl th)))) THEN
        ASM_SIMP_TAC[];
        UNDISCH_TAC `s2n_elsg_room_gcc13_O2 l n < 2 EXP 16` THEN ARITH_TAC];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex ((c + 1)--(c + 5)) THEN S2N_SXS_ZX_TAC THEN
    MP_TAC(SPEC es S2N_SXS_NOT2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC ex [c + 6] THEN S2N_SXS_ZX_TAC THEN
    ARM_STEPS_TAC ex ((c + 7)--(c + 12)) THEN
    W(fun (asl,w) -> S2N_SXSA_FINAL_TAC (rand w)) THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_SXS_HEAP_POST_TAC; S2N_SXS_KEX_POST_TAC; S2N_SXS_KA_POST_TAC;
           DISJ1_TAC THEN EXISTS_TAC `d:num->byte list` THEN
           ASM_REWRITE_TAC[s2n_server_extensions_gcc13_O2; tls_option] THEN
           NO_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC;
           ALL_TAC] in
  let after k c =
    let call = S2N_SXSA_SUB_TAC (ex, S2N_SXS_LIST_SEND k) lsargs c in
    call_facts k c THEN
    SUBGOAL_THEN `65696 <= val(word_sub stackpointer (word 48):int64)`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `65744 <= val(stackpointer:int64)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> ALL (nonoverlapping ((tys:num->int64) j,40)) regions /\
              nonoverlapping (tys j,40)
               (word_sub (word_sub stackpointer (word 48)) (word 65696),
                65696) /\
              nonoverlapping (tys j,40) (tlsb,36) /\
              nonoverlapping (tys j,40) (ka,kl) /\
              nonoverlapping (tys j,40) (conn,4280) /\
              nonoverlapping (tys j,40) (out,40) /\
              nonoverlapping (tys j,40) (bdata,val(bsize:int32))`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `tys:num->int64`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ABBREV_TAC `t = (tys:num->int64) j` THEN STRIP_TAC THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_sub (x:int64) (word 48))
                                       (word 65696) =
                             word_sub x (word 65744)`] THEN
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];
      ALL_TAC] THEN
    call THENL
     [ASM_CASES_TAC (mk_eq(es,`[]:tls_exts`)) THENL
       [empty_tac c; nonempty_tac c];
      errexit c] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `val(wc:int32) + 2 <= val(bsize:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `val(wc:int32) + 2 + s2n_elsg_room_gcc13_O2 l n <= val(bsize:int32)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (* The bitmap of the requests sent and the kex_params are separate from   *)
  (* the stuffer                                                            *)
  SUBGOAL_THEN
   `nonoverlapping (out:int64,40) (word_add conn (word 80),3) /\
    nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
      lhand(rator(concl th)) = `ins:bool`)) THEN
    COND_CASES_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC; ALL_TAC] THEN
    CONJ_TAC THEN NONOVERLAPPING_TAC;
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

(* ------------------------------------------------------------------------- *)
(* The statement with the generalized contracts, from the keeping form for   *)
(* the decoder \m. T and the contents of AWS-LC's region at the start.       *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `m:num` `read (memory :> bytes(ka:int64,kl:num))` THEN
  MP_TAC(ISPECL
   [`conn:int64`; `out:int64`; `ins:bool`; `sm:int32`; `htype:int32`;
    `mn:int32`; `hs12:num`; `n:num`; `arr:int64`; `tys:num->int64`;
    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
    `sendf:num->int64`; `shouldf:num->int64`; `b:num->bool`;
    `PS:num->num->bool`; `l:num->num`; `D:num->byte list->bool`; `cc:num`;
    `kx:num`; `av:byte`; `rcv:num`; `snt:num`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `\m:num. T`;
    `m:num`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`]
   S2N_SERVER_EXTENSIONS_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_SIMP_TAC[S2N_EXTENSION_SEND_SEND_KCONTRACT_TRIVIAL] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  FIRST_ASSUM(fun th ->
    let args = snd(strip_comb(concl th)) in
    MAP_EVERY EXISTS_TAC [el 1 args; el 2 args]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN BETA_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;
