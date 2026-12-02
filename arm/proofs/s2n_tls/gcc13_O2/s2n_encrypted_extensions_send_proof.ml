(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_encrypted_extensions_send_spec.ml: for the   *)
(* function, the error report for a NULL connection, the comparison of the   *)
(* actual protocol version with 33 (CMP and B.LS) and the error report for   *)
(* TLS 1.2 or below, or the call of s2n_extension_list_send through its      *)
(* theorem of s2n_extension_list_send_gen_spec.ml (both of its outcomes)     *)
(* and the sign of its result. The constant data of the list (quantified     *)
(* facts, which the simulation drops at the first store) are carried to the  *)
(* call as the predicate s2n_ees_data_gcc13_O2 of the state, which the frame *)
(* up to the call preserves, as in s2n_server_extensions_send_proof.ml; the  *)
(* call has the owned regions of the allocator in its frame and uses the     *)
(* tactics of utils/alloc_call.ml (copies of those of that file, with the    *)
(* prefix S2N_EESA_). For the lemmas of the callbacks, the cases of the      *)
(* index of the list, each a contract that the theorem of the callback       *)
(* gives.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_encrypted_extensions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_1.ml";;

let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_encrypted_extensions_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the version zero-extended through the registers, the  *)
(* condition HI after CMP w0, #33 for it, and an aligned stack pointer.      *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 64 = val x /\
                val(x:byte) MOD 2 EXP 32 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_EES_HI33 = prove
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

let S2N_EES_FIELD_NONZERO = prove
 (`!(a:int64) k n. ~(val a = 0) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN
   `k MOD 2 EXP 64 = k /\ (val(a:int64) + k) MOD 2 EXP 64 = val a + k`
  (fun th -> REWRITE_TAC[th]) THEN
  TRY(CONJ_TAC THEN MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC);;

let S2N_EES_ALIGNED = prove
 (`!sp:int64. aligned 16 sp ==> aligned 16 (word_sub sp (word 16))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALIGNED_WORD_SUB THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The constant data of the list as a predicate of the state (a1 and a2 are  *)
(* the addresses of the pointer to the array and of the count in the entry), *)
(* and its preservation by the frame of the path up to the call.            *)
(* ------------------------------------------------------------------------- *)

let s2n_ees_data_gcc13_O2 = new_definition
 `s2n_ees_data_gcc13_O2 (pc:num) (a1:int64) (a2:int64) (arr:int64) (n:num)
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

let s2n_ees_frame_gcc13_O2 = new_definition
 `s2n_ees_frame_gcc13_O2 (stackpointer:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65712),65712)]`;;

(* A read over the writes of a frame, with the nonoverlapping facts of the   *)
(* assumptions                                                               *)

let S2N_EES_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_EES_DATA_PRESERVED = prove
 (`!pc a1 a2 arr n tys iana resp minv sendf shouldf stackpointer.
     ALL (nonoverlapping (word_sub stackpointer (word 65712),65712))
         [a1,8; a2,1; word(pc + data_s2n_extension_ianas_to_ids),60;
          arr,8 * n] /\
     (!j. j < n
          ==> nonoverlapping (tys j,40)
                             (word_sub stackpointer (word 65712),65712))
     ==> !s s'.
           s2n_ees_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
            shouldf s /\
           s2n_ees_frame_gcc13_O2 stackpointer s s'
           ==> s2n_ees_data_gcc13_O2 pc a1 a2 arr n tys iana resp minv sendf
                shouldf s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_ees_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_ees_data_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_EES_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_EES_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_EES_READ_FRAME_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (tys:num->int64) j` THEN
    S2N_EES_READ_FRAME_TAC THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_extension_list_send (gen) for the list k (a numeral   *)
(* below 10), with val(word k) and the addresses of the entry reduced.      *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_PCADD_CONV tm =
  match tm with
    Comb(Comb(Const("+",_),Var("pc",_)),e) when not(is_numeral e) &&
       frees e = [] -> RAND_CONV NUM_REDUCE_CONV tm
  | _ -> failwith "S2N_EES_PCADD_CONV";;

let S2N_EES_NUMLE_CONV tm =
  match tm with
    Comb(Comb(Const("<=",_),a),b) when is_numeral a && is_numeral b ->
      NUM_LE_CONV tm
  | Comb(Comb(Const("<",_),a),b) when is_numeral a && is_numeral b ->
      NUM_LT_CONV tm
  | _ -> failwith "S2N_EES_NUMLE_CONV";;

let S2N_EES_LIST_SEND k =
  let kt = mk_small_numeral k in
  let th = SPEC (mk_comb(`word:num->int32`,kt))
             S2N_EXTENSION_LIST_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV (mk_comb(`val:int32->num`,
                                      mk_comb(`word:num->int32`,kt))) in
  CONV_RULE(REWRITE_CONV[vth] THENC
            DEPTH_CONV(S2N_EES_PCADD_CONV ORELSEC S2N_EES_NUMLE_CONV) THENC
            REWRITE_CONV[]) th;;

(* ------------------------------------------------------------------------- *)
(* The tactics of utils/alloc_call.ml for the call of the list (copies of    *)
(* those of s2n_server_extensions_send_proof.ml).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EESA_CONTAINED_SUB = prove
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

let S2N_EESA_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_EESA_CONTAINED_SUB THEN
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
    | _ -> failwith "S2N_EESA_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)

let S2N_EESA_CONTAINED_DATA = prove
 (`!(a:int64) w k n b.
     w + k + n <= b
     ==> contained (word_add a (word(w + k)),n) (word_add a (word w),b - w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add a (word(w + k))) (word_add a (word w)):int64 =
    word k`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_EESA_CONTAINED_DATA_TAC =
  MATCH_MP_TAC S2N_EESA_CONTAINED_DATA THEN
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

let S2N_EESA_CONTAINED_ADD = prove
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

let S2N_EESA_CONTAINED_ADD_TAC =
  MATCH_MP_TAC S2N_EESA_CONTAINED_ADD THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      let c' = if is_neg c then dest_neg c else c in
      (is_binary "<=" c' || is_binary "<" c') &&
      type_of(lhand c') = `:num` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_EESA_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_EESA_CONTAINED_TAC ORELSE
     S2N_EESA_CONTAINED_DATA_TAC ORELSE S2N_EESA_CONTAINED_ADD_TAC) in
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

let S2N_EESA_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_EESA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EESA_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_EESA_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_EESA_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_EESA_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_EESA_SUB_NONOV = prove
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

let S2N_EESA_FRAME_SPLIT_CONV =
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

let S2N_EESA_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_EESA_FRAME_SPLIT_CONV tm in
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

let S2N_EESA_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_EESA_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_EESA_FINAL_TAC sv =
  S2N_EESA_IDEMPOT_TAC THEN S2N_EESA_ALLOC_FINAL_STATE_TAC sv;;

let S2N_EESA_STACK_BOUND = prove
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

let S2N_EESA_STACK_NORM_CONV =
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

let S2N_EESA_SNAPSHOT_TAC sv =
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

let S2N_EESA_HSIDE_TAC =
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

let S2N_EESA_SUB_TAC (execth,subth) =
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
    S2N_EESA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_EESA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_EESA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_EESA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_EESA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_EESA_PLAIN_SUBSUMED_TAC =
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
      | _ -> S2N_EESA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EESA_PLAIN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EESA_PLAIN_SUBSUMED_TAC;;


(* The blocks whose contents are carried are in the owned regions, and the  *)
(* snapshot of the allocator at s0 with them                                 *)

let S2N_EES_BLOCKS_CONTAINED = prove
 (`!regions align heap_repr live alloc free (h:H) s blocks.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (!b. MEM b blocks ==> MEM b (live h))
     ==> ALL (\b. EX (contained b) regions) blocks`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_EES_SNAP0_TAC =
  S2N_EESA_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s0:armstate`; `blocks:(int64#num)list`]
                S2N_EES_BLOCKS_CONTAINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* The ghosts of the end                                                     *)

let S2N_EES_HEAP_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(snd(dest_exists w))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl) in
    let hv = rand(rator(concl hth)) in
    EXISTS_TAC hv THEN CONJ_TAC THENL
     [ACCEPT_TAC hth;
      FIRST [REWRITE_TAC[] THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

let S2N_EES_KEX_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(lhand(snd(dest_exists w)))) in
    let kr = mk_comb(`read (memory :> bytes(word_add (conn:int64)
                        (word 592),440))`,s) in
    let kth = snd(find (fun (_,th) -> is_eq(concl th) &&
                         lhand(concl th) = kr) asl) in
    let kv = rand(concl kth) in
    EXISTS_TAC kv THEN CONJ_TAC THENL
     [ACCEPT_TAC kth; FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The simulation of the paths: the error reports, the comparison of the     *)
(* version, and the call of the list (with the id of the list in W0).        *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_KEX2_TAC =
  W(fun (asl,w) ->
    let v = lhand(lhand(snd(dest_exists w))) in
    EXISTS_TAC v THEN ASM_REWRITE_TAC[]);;

let S2N_EES_CONJS_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [S2N_EES_HEAP_POST_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
         CONV_TAC WORD_RULE THEN NO_TAC; ALL_TAC];;

let S2N_EES_GFINAL_TAC =
  W(fun (asl,w) -> S2N_EESA_FINAL_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN S2N_EES_CONJS_TAC;;

let S2N_EES_ERROR_PATH_TAC =
  let ex = S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_EES_SNAP0_TAC THEN
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) THEN
  TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_EES_ZX8; S2N_EES_HI33;
                 GSYM NOT_LE] THEN
      S2N_RUN_TAC (ex,
       [layout "s2n_calculate_stacktrace",
        (fun k -> cs [`pc:num`; `read X30 s`] k)])) THEN
  S2N_EES_GFINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_EXEC in
  let es = `s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n` in
  let a1 = `word(pc + 1048952):int64` and a2 = `word(pc + 1048960):int64` in
  let lsargs =
   [`conn:int64`; `word_add conn (word 1872):int64`; `T`; `n:num`;
    `arr:int64`; `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
    `minv:num->int16`; `sendf:num->int64`; `shouldf:num->int64`;
    `b:num->bool`; `PS:num->num->bool`; `l:num->num`;
    `D:num->byte list->bool`; `cc:num`; `kx:num`; `av:byte`; `rcv:num`;
    `snt:num`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
    `ka:int64`; `kl:num`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_EES_ALIGNED) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  (* A NULL connection *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_EES_ERROR_PATH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* TLS 1.2 or below *)
  ASM_CASES_TAC `val(av:byte) <= 33` THEN ASM_REWRITE_TAC[] THENL
   [S2N_EES_ERROR_PATH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `33 < val(av:byte)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM NOT_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `33 < val(av:byte)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The call of the list: the data of the list carried to the call *)
  CONV_TAC(DEPTH_CONV S2N_EES_PCADD_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN (list_mk_comb(`s2n_ees_data_gcc13_O2`,
    [`pc:num`; a1; a2; `arr:int64`; `n:num`; `tys:num->int64`;
     `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
     `sendf:num->int64`; `shouldf:num->int64`; `s0:armstate`]))
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_ees_data_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; a1; a2; `arr:int64`; `n:num`; `tys:num->int64`;
    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
    `sendf:num->int64`; `shouldf:num->int64`; `stackpointer:int64`]
    S2N_EES_DATA_PRESERVED) THEN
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
  S2N_EES_SNAP0_TAC THEN
  ARM_STEPS_TAC ex (1--7) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_EES_ZX8; S2N_EES_HI33; GSYM NOT_LE] THEN
  ARM_STEPS_TAC ex (8--10) THEN
  (* The data at the call, the facts for the call *)
  SUBGOAL_THEN (list_mk_comb(`s2n_ees_data_gcc13_O2`,
    [`pc:num`; a1; a2; `arr:int64`; `n:num`; `tys:num->int64`;
     `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
     `sendf:num->int64`; `shouldf:num->int64`; `s10:armstate`]))
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "s2n_ees_frame_gcc13_O2")) (concl th))) THEN
    EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_ees_frame_gcc13_O2;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      S2N_MONOTONE_MAYCHANGE_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_ees_data_gcc13_O2] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_ees_data_gcc13_O2")) (concl th) &&
      not(is_forall(concl th)))) THEN
  SUBGOAL_THEN `read W0 s10 = word 4` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `65696 <= val(word_sub stackpointer (word 16):int64)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `65712 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_EES_FIELD_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ALL (nonoverlapping ((tys:num->int64) j,40)) regions /\
            nonoverlapping (tys j,40)
             (word_sub (word_sub stackpointer (word 16)) (word 65696),
              65696) /\
            nonoverlapping (tys j,40) (tlsb,36) /\
            nonoverlapping (tys j,40) (ka,kl) /\
            nonoverlapping (tys j,40) (conn,4280) /\
            nonoverlapping (tys j,40) (word_add conn (word 1872),40) /\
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
    REWRITE_TAC[WORD_RULE `word_sub (word_sub (x:int64) (word 16))
                                     (word 65696) =
                           word_sub x (word 65712)`] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  S2N_EESA_SUB_TAC (ex, S2N_EES_LIST_SEND 4) lsargs 11 THENL
   [ARM_STEPS_TAC ex (12--14) THEN
    W(fun (asl,w) -> S2N_EESA_FINAL_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] THEN S2N_EES_CONJS_TAC THEN
    DISJ1_TAC THEN EXISTS_TAC `d:num->byte list` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [S2N_EES_KEX_POST_TAC; S2N_EES_KEX2_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
           CONV_TAC WORD_RULE THEN NO_TAC];
    ARM_STEPS_TAC ex (12--14) THEN S2N_EES_GFINAL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lemma of the callbacks of the five types: the cases of the index,     *)
(* each one a contract that the theorem of its callback gives (those of ALPN *)
(* and QUIC under the assumptions of the lemma).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_CALLBACKS_GCC13_O2 = prove
 (S2N_EES_CALLBACKS_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [a1;a2;a3;a4;q1;q2;q3] ->
        let alpn = MP (SPECL [`pc:num`; `tga:int64`; `mmf:int64`;
                              `msf:int64`; `tlsb:int64`; `ea:int64`;
                              `el:num`; `ev:num`; `conn:int64`; `cc:num`;
                              `slf:int64`]
                       S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
                      (end_itlist CONJ [a1;a2;a3;a4])
        and qss = MP (SPECL [`pc:num`; `tga:int64`; `mmf:int64`;
                             `msf:int64`; `tlsb:int64`; `ea:int64`;
                             `el:num`; `ev:num`; `conn:int64`; `cc:num`;
                             `fflags:byte`]
            S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
                     q1
        and qs = MP (SPECL [`pc:num`; `tga:int64`; `mmf:int64`;
                            `msf:int64`; `tlsb:int64`; `ea:int64`;
                            `el:num`; `ev:num`; `conn:int64`; `cc:num`;
                            `qv:byte list`]
            S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
                    (end_itlist CONJ [a3;q2;q3]) in
        let ths =
          List.concat (map (CONJUNCTS o SPEC_ALL)
           [S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_SERVER_NAME_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            alpn; qss; qs;
            S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT])
        in
        CONV_TAC EXPAND_CASES_CONV THEN
        REWRITE_TAC[s2n_ees_should_send_gcc13_O2; s2n_ees_send_gcc13_O2;
                    s2n_ees_b_gcc13_O2; s2n_ees_d_gcc13_O2] THEN
        CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
        REPEAT CONJ_TAC THEN FIRST(map MATCH_ACCEPT_TAC ths)
    | _ -> failwith "S2N_EES_CALLBACKS_GCC13_O2"));;

(* ------------------------------------------------------------------------- *)
(* The lemma of the generalized contracts: the fields that the callbacks     *)
(* read are the same in the bytes of the connection with the bitmap of the   *)
(* requests sent, the kex_params and the fields of handshake.io put in, and  *)
(* the extended contracts of the callbacks give the generalized ones         *)
(* (S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT, S2N_EXTENSION_SEND_SEND_GLIFT).    *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_WORD_BYTES = prove
 (`(!y p. word(y DIV 2 EXP (8 * p)):byte =
          word(s2n_extension_send_bytes_gcc13_O2 y p 1)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int16 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 2)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int32 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 4)) /\
   (!y p. word(y DIV 2 EXP (8 * p)):int64 =
          word(s2n_extension_send_bytes_gcc13_O2 y p 8))`,
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `8 * 1 = 8 /\ 8 * 2 = 16 /\ 8 * 4 = 32 /\
                          8 * 8 = 64`; MOD_MOD_REFL]);;

let S2N_EES_CONN_BYTES = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte) p m.
     (p + m <= 80 \/ 83 <= p) /\ (p + m <= 592 \/ 1032 <= p) /\
     (p + m <= 1900 \/ 1909 <= p)
     ==> s2n_extension_send_bytes_gcc13_O2
          (s2n_esg_conn_gcc13_O2 T (s2n_extension_send_put_gcc13_O2 cc 80 3 v)
            kx w h f) p m =
         s2n_extension_send_bytes_gcc13_O2 cc p m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_SEND_PUT_BYTES;
               ARITH_RULE `1900 + 9 = 1909 /\ 592 + 440 = 1032 /\
                           80 + 3 = 83 /\ 1506 + 32 = 1538`]);;

let S2N_EES_CONN_WORD = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte) p.
     ((p + 1 <= 80 \/ 83 <= p) /\ (p + 1 <= 592 \/ 1032 <= p) /\
      (p + 1 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2 cc 80 3 v) kx w h f)
               DIV 2 EXP (8 * p)):byte =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 2 <= 80 \/ 83 <= p) /\ (p + 2 <= 592 \/ 1032 <= p) /\
      (p + 2 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2 cc 80 3 v) kx w h f)
               DIV 2 EXP (8 * p)):int16 =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 4 <= 80 \/ 83 <= p) /\ (p + 4 <= 592 \/ 1032 <= p) /\
      (p + 4 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2 cc 80 3 v) kx w h f)
               DIV 2 EXP (8 * p)):int32 =
          word(cc DIV 2 EXP (8 * p))) /\
     ((p + 8 <= 80 \/ 83 <= p) /\ (p + 8 <= 592 \/ 1032 <= p) /\
      (p + 8 <= 1900 \/ 1909 <= p)
      ==> word((s2n_esg_conn_gcc13_O2 T
                 (s2n_extension_send_put_gcc13_O2 cc 80 3 v) kx w h f)
               DIV 2 EXP (8 * p)):int64 =
          word(cc DIV 2 EXP (8 * p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_EES_WORD_BYTES] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_EES_CONN_BYTES THEN ASM_REWRITE_TAC[]);;

let S2N_EES_PUT_DIV = prove
 (`!x k l v p.
     k + l <= p
     ==> s2n_extension_send_put_gcc13_O2 x k l v DIV 2 EXP (8 * p) =
         x DIV 2 EXP (8 * p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `8 * p = 8 * (k + l) + 8 * (p - (k + l))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; S2N_EXTENSION_SEND_PUT_PARTS]);;

let S2N_EES_CONN_DIV = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte) p.
     1909 <= p
     ==> (s2n_esg_conn_gcc13_O2 T (s2n_extension_send_put_gcc13_O2 cc 80 3 v)
           kx w h f) DIV 2 EXP (8 * p) =
         cc DIV 2 EXP (8 * p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2; s2n_extension_send_io_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_EES_PUT_DIV;
               ARITH_RULE `1909 <= p ==> 1900 + 9 <= p`;
               ARITH_RULE `1909 <= p ==> 592 + 440 <= p`;
               ARITH_RULE `1909 <= p ==> 80 + 3 <= p`]);;

(* A conditional rewrite whose side condition is arithmetic                  *)

let S2N_EES_COND_CONV th =
  let ths = map GEN_ALL (CONJUNCTS(SPEC_ALL th)) in
  fun tm ->
    tryfind (fun th ->
      let th' = PART_MATCH (lhand o rand) th tm in
      MP th' (ARITH_RULE(lhand(concl th')))) ths;;

let S2N_EES_ALPN_SAME = prove
 (`!cc v kx (w:int32) (h:int32) (f:byte).
     s2n_alpns_protocol_gcc13_O2
      (s2n_esg_conn_gcc13_O2 T (s2n_extension_send_put_gcc13_O2 cc 80 3 v)
        kx w h f) =
     s2n_alpns_protocol_gcc13_O2 cc`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_alpns_protocol_gcc13_O2; s2n_alpns_length_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(S2N_EES_COND_CONV S2N_EES_CONN_DIV)) THEN
  REWRITE_TAC[]);;

(* The facts of the callbacks for the bytes of the connection at the call,   *)
(* as facts for the bytes cc                                                 *)

let S2N_EES_FIELDS_TAC =
  REWRITE_TAC[s2n_qtps_size_gcc13_O2; s2n_qtps_data_gcc13_O2;
              S2N_EES_ALPN_SAME] THEN
  CONV_TAC(DEPTH_CONV(S2N_EES_COND_CONV S2N_EES_CONN_WORD ORELSEC
                      S2N_EES_COND_CONV S2N_EES_CONN_DIV)) THEN
  REWRITE_TAC[];;

let S2N_EES_GCALLBACKS_GCC13_O2 = prove
 (S2N_EES_GCALLBACKS_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [am;a1;a2;a3;a4;q1;q2;q3] ->
        let cc' = `s2n_esg_conn_gcc13_O2 T
                    (s2n_extension_send_put_gcc13_O2 cc 80 3 v)
                    kx wc hwm fl` in
        let base = [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
                    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
        let xbase = base @ [`xa:int64`; `xl:num`; `xv:num`; `T`;
                            `conn:int64`; cc'] in
        let should th extra hyps =
          MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_GLIFT THEN
          MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`;
                               `fl:byte`] THEN
          DISCH_THEN(K ALL_TAC) THEN
          MATCH_MP_TAC S2N_EXTENSION_SEND_SHOULD_SEND_XCONTRACT THEN
          MP_TAC(SPECL (base @ [`conn:int64`; cc'] @ extra) th) THEN
          S2N_EES_FIELDS_TAC THEN
          (if hyps = [] then ALL_TAC else SIMP_TAC hyps)
        and send th extra hyps =
          MATCH_MP_TAC S2N_EXTENSION_SEND_SEND_GLIFT THEN
          MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`;
                                `free:H->int64->H`] THEN
          CONJ_TAC THENL [ACCEPT_TAC am; ALL_TAC] THEN
          MAP_EVERY X_GEN_TAC [`kx:num`; `wc:int32`; `hwm:int32`;
                               `fl:byte`] THEN
          DISCH_THEN(K ALL_TAC) THEN
          MP_TAC(SPECL (xbase @ extra) th) THEN
          S2N_EES_FIELDS_TAC THEN
          (if hyps = [] then SIMP_TAC[]
           else ANTS_TAC THENL
                 [REWRITE_TAC(map (REWRITE_RULE[s2n_qtps_size_gcc13_O2;
                                    s2n_qtps_data_gcc13_O2]) hyps);
                  SIMP_TAC[]]) in
        CONV_TAC EXPAND_CASES_CONV THEN
        REWRITE_TAC[s2n_ees_should_send_gcc13_O2; s2n_ees_send_gcc13_O2;
                    s2n_ees_b_gcc13_O2; s2n_ees_d_gcc13_O2] THEN
        CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
        REPEAT CONJ_TAC THENL
         [should S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [] [];
          send S2N_CD1_SERVER_NAME_SEND [`S2N_ERR_STUFFER_IS_FULL:num`] [];
          should
           S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [] [];
          send
           S2N_MAX_FRAGMENT_LENGTH_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [] [];
          should S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [] [];
          send S2N_ALPN_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [`slf:int64`] [a1;a2;a3;a4];
          should
           S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [`fflags:byte`] [q1];
          send
           S2N_QUIC_TRANSPORT_PARAMS_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [`qv:byte list`] [a3;q2;q3];
          should
           S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [] [];
          send S2N_CD1_SERVER_EARLY_DATA_INDICATION_SEND
           [`S2N_ERR_STUFFER_IS_FULL:num`] []]
    | _ -> failwith "S2N_EES_GCALLBACKS_GCC13_O2"));;
