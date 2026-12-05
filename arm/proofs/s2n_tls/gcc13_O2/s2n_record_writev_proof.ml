(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_writev_spec.ml. Every path of the      *)
(* function goes through the label 7c224 (after the pointers of the writing  *)
(* side of the connection are chosen, change_cipher_spec has swapped the     *)
(* pointers and the record of the null cipher with the content type          *)
(* application_data has been refused), so the proof has six tail lemmas, for *)
(* the AEAD ciphers (server or client side) and for the null cipher (server  *)
(* or client side, with the content type change_cipher_spec or not), proved  *)
(* inside the main proof from the state at the label, and eight paths from   *)
(* the entry that call them (and the error of the null cipher with the       *)
(* content type application_data). The statements of the tail lemmas are     *)
(* built from the goal and from lists of facts (one for each of the six      *)
(* states). The tails are simulated with a driver (S2N_RWV_DRIVE_TAC) that   *)
(* steps through the code until a stop offset or the return, calling the     *)
(* theorems of the callees in the image, deciding the branches by their      *)
(* conditions (rewriting with the facts, or arithmetic), and the paths that  *)
(* fail are closed by case splits on the conditions of the errors, in the    *)
(* order of the code. The encryption of the AEAD ciphers is the contract of  *)
(* the encrypt function (called with a BLR through the pointer in the        *)
(* cipher), and for the null cipher it is the theorem of                     *)
(* s2n_stream_cipher_null_endecrypt.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_writev_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes_gcm_encrypt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_encrypt_spec.ml";;

let S2N_RECORD_WRITEV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_writev"; "plt_tls_get_addr"];;

let S2N_RWV_EX = S2N_RECORD_WRITEV_GCC13_O2_EXEC;;

let S2N_RWV_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_RWV_ZX_CONV =
  SIMP_CONV[S2N_RWV_ZX_ZX; WORD_ZX_TRIVIAL; VAL_WORD_ZX;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_RWV_OWC_ZX = prove
 (`word_zx (owc:int32):int64 = word(val owc)`,
  REWRITE_TAC[word_zx]);;

let S2N_RWV_OWC_CONV t =
  if t = `word_zx (owc:int32):int64` then S2N_RWV_OWC_ZX
  else failwith "S2N_RWV_OWC_CONV";;

let S2N_RWV_TWO64 = prove
 (`18446744073709551616 = 2 EXP 64`, CONV_TAC NUM_REDUCE_CONV);;

let S2N_RWV_COND_NORM_CONV =
  S2N_RWV_ZX_CONV THENC REWRITE_CONV[S2N_RWV_OWC_ZX; S2N_RWV_TWO64];;

let S2N_RWV_OSUB = prove
 (`!(osize:int32) (owc:int32).
     val owc <= val osize ==> val(word_sub osize owc) = val osize - val owc`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]);;

let S2N_RWV_SIDE_NORM_TAC =
  TRY(CONV_TAC S2N_RWV_COND_NORM_CONV) THEN
  TRY(FIRST_ASSUM(fun th ->
    if concl th = `val(owc:int32) <= val(osize:int32)`
    then REWRITE_TAC[MATCH_MP S2N_RWV_OSUB th] else NO_TAC));;

(* A callee theorem with some of its variables instantiated (by name) and    *)
(* simplified by the rewrites ths, generalized again over the others in      *)
(* their order.                                                              *)

let S2N_RWV_REDUCE_CONV =
  let has_exp t = can (find_term (fun x -> match x with
      Const("EXP",_) -> true | _ -> false)) t in
  let conv t = if has_exp t then failwith "S2N_RWV_REDUCE_CONV"
               else (WORD_RED_CONV ORELSEC NUM_RED_CONV) t in
  DEPTH_CONV conv THENC REWRITE_CONV[];;

let s2n_rwv_inst th ilist ths =
  let vs,bod = strip_forall(concl th) in
  let inst = map (fun v ->
    try (assoc (fst(dest_var v)) ilist, v) with Failure _ -> (v,v)) vs in
  let th1 = SPECL (map fst inst) th in
  let th2 = CONV_RULE (REWRITE_CONV ths THENC S2N_RWV_REDUCE_CONV THENC
                       REWRITE_CONV ths) th1 in
  let rest = filter (fun v -> not(can (assoc (fst(dest_var v))) ilist)) vs in
  GENL rest th2;;

(* ------------------------------------------------------------------------- *)
(* Deciding the conditions of a callee's postcondition and frame before its  *)
(* ARM_BIGSTEP_TAC: each condition c is proved, or refuted, by rewriting     *)
(* with the assumptions or by arithmetic with the facts about its variables, *)
(* or else split on; then the condition is rewritten in the goal (only the   *)
(* condition, so that the precondition keeps its form).                      *)
(* ------------------------------------------------------------------------- *)

let s2n_rwv_has_state t =
  can (find_term (fun x -> type_of x = `:armstate`)) t;;

(* Arithmetic with the numeric facts about the variables of the goal, after  *)
(* val (word n) is replaced by n where n is below the word size by them      *)

let S2N_RWV_ARITH_TAC =
  let is_rel t =
    let t' = if is_neg t then dest_neg t else t in
    exists (fun op -> is_binary op t' &&
              (let x,_ = dest_binary op t' in type_of x = `:num`))
           ["=";"<";"<=";">";">="] in
  let rel_facts asl vs0 =
    let cands = filter (fun (_,th) ->
      let c = concl th in not(s2n_rwv_has_state c) && is_rel c) asl in
    let step vs = union vs (itlist (fun (_,th) acc ->
      let c = concl th in
      if exists (fun v -> vfree_in v c) vs then union (frees c) acc
      else acc) cands []) in
    let vs = step(step(step vs0)) in
    filter (fun (_,th) -> exists (fun v -> vfree_in v (concl th)) vs)
           cands in
  let valword t =
    match t with
      Comb(Const("val",_),Comb(Const("word",_),n)) -> true
    | _ -> false in
  let vtac vs t =
    let n = rand(rand t) in
    W(fun (asl,_) ->
      let facts = rel_facts asl vs in
      SUBGOAL_THEN (mk_eq(t,n)) ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
        MATCH_MP_TAC MOD_LT THEN MAP_EVERY (MP_TAC o snd) facts THEN
        ARITH_TAC;
        ALL_TAC]) in
  CONV_TAC(REWRITE_CONV[GSYM WORD_ADD; WORD_SUB_0] THENC
           S2N_RWV_REDUCE_CONV) THEN
  W(fun (asl,w) ->
    let vs = frees w in
    let vws = setify(find_terms valword w) in
    MAP_EVERY (fun t -> TRY(vtac vs t)) vws THEN
    W(fun (asl',_) ->
      let vths = filter (fun (_,th) -> is_eq(concl th) &&
                                       mem (lhand(concl th)) vws) asl' in
      REWRITE_TAC(map snd vths @ [VAL_WORD_0; ADD_CLAUSES]) THEN
      MAP_EVERY (MP_TAC o snd) (rel_facts asl vs) THEN ARITH_TAC));;

let S2N_RWV_DATA_NZ = prove
 (`!(odata:int64) (osize:int32) (owc:int32) kk.
     ~(odata = word 0) /\ val odata + val osize <= 2 EXP 64 /\
     val owc + kk + 5 <= val osize /\ kk <= 16384
     ==> ~(~(word_zx (word kk:int64):int32 = word 0) /\
           word_add odata (word (val owc + 5)) = word 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(kk = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(word_zx (word 0:int64):int32 = word 0)` THEN
    REWRITE_TAC[WORD_ZX_0];
    ALL_TAC] THEN
  UNDISCH_TAC
   `word_add (odata:int64) (word (val(owc:int32) + 5)) = word 0` THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `owc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(val(owc:int32) + 5) MOD 2 EXP 64 = val owc + 5`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(odata:int64) + val(owc:int32) + 5) MOD 2 EXP 64 =
                val odata + val owc + 5` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ARITH_TAC);;


let S2N_RWV_VAL_5KK = prove
 (`!kk. kk <= 16384 ==> val(word_add (word 5) (word kk):int32) = 5 + kk`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `5 MOD 2 EXP 32 = 5 /\ kk MOD 2 EXP 32 = kk /\
                (5 + kk) MOD 2 EXP 32 = 5 + kk`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `kk <= 16384` THEN ARITH_TAC);;

let S2N_RWV_DATAPTR2 = prove
 (`!(odata:int64) (owc:int32) kk.
     kk <= 16384
     ==> word_add (word_add odata (word (val owc)))
          (word_sub (word (val (word_add (word 5) (word kk):int32)))
                    (word kk)) =
         word_add odata (word (val owc + 5))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_RWV_VAL_5KK] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* a condition about the data of the record in out after its header          *)

let S2N_RWV_DATA_COND_TAC =
  fun g ->
    (REWRITE_TAC[MATCH_MP (SPECL [`odata:int64`; `owc:int32`; `kk:num`]
                                 S2N_RWV_DATAPTR2) (ASSUME `kk <= 16384`)] THEN
     MATCH_MP_TAC (SPECL [`odata:int64`; `osize:int32`; `owc:int32`; `kk:num`]
                         S2N_RWV_DATA_NZ) THEN REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; S2N_RWV_ARITH_TAC]) g;;

let S2N_RWV_DECIDE_TAC c =
  let prove_tac =
    FIRST [ASM_REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN NO_TAC;
           ASM_REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES; FST; SND;
                           COND_CLAUSES] THEN
           NO_TAC;
           S2N_RWV_ARITH_TAC;
           S2N_RWV_SIDE_NORM_TAC THEN S2N_RWV_ARITH_TAC;
           S2N_RWV_DATA_COND_TAC;
           CONV_TAC S2N_RWV_COND_NORM_CONV THEN
           ASM_REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN NO_TAC] in
  FIRST
   [SUBGOAL_THEN c ASSUME_TAC THENL [prove_tac; ALL_TAC];
    SUBGOAL_THEN (mk_neg c) ASSUME_TAC THENL [prove_tac; ALL_TAC];
    W(fun _ ->
      print_string "S2N_RWV_DECIDE_TAC: undecided condition:\n";
      print_term c; print_newline();
      FAIL_TAC "S2N_RWV_DECIDE_TAC: undecided condition")];;

let S2N_RWV_CONDS_TAC =
  let rec conds_of t =
    match t with
      Comb(Comb(Comb(Const("COND",_),c),a),b) -> c :: (conds_of a @ conds_of b)
    | Comb(f,x) -> conds_of f @ conds_of x
    | Abs(_,b) -> conds_of b
    | _ -> [] in
  let rec tac n (asl,w as g) =
    if n = 0 then failwith "S2N_RWV_CONDS_TAC: too many conditions" else
    let ens = lhand w in
    let q = rand(rator ens) and f = rand ens in
    let cs = filter (fun c -> not(s2n_rwv_has_state c))
               (conds_of q @ conds_of f) in
    match cs with
      [] -> ALL_TAC g
    | c::_ ->
       (S2N_RWV_DECIDE_TAC c THEN
        W(fun (asl,_) ->
          let th = snd(find (fun (_,th) -> concl th = c || concl th = mk_neg c)
                            asl) in
          let rw = if concl th = c then EQT_INTRO th else EQF_INTRO th in
          GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [rw] THEN
          REWRITE_TAC[COND_CLAUSES; FST; SND]) THEN
        tac (n - 1)) g in
  tac 20;;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers (as in s2n_record_parse_aead_proof.ml).                *)
(* ------------------------------------------------------------------------- *)

let s2n_rwv_state_num w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_rwv_state_num";;

let s2n_rwv_value (asl,w) c =
  let l = mk_comb(c,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let s2n_rwv_pc (asl,w) = s2n_rwv_value (asl,w) `read PC`;;

let s2n_rwv_sp n =
  mk_binop `word_add:int64->int64->int64` `stackpointer:int64`
   (mk_comb(`word:num->int64`, mk_small_numeral n));;

let S2N_RWV_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           S2N_RWV_SIDE_NORM_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           MATCH_MP_TAC(TAUT `~p ==> (p ==> q)`) THEN
           S2N_RWV_SIDE_NORM_TAC THEN S2N_RWV_ARITH_TAC;
           DISCH_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
           S2N_RWV_ARITH_TAC;
           CONV_TAC S2N_RWV_COND_NORM_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_RWV_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_RWV_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_RWV_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_RWV_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    CONV_TAC(LAND_CONV S2N_RWV_REDUCE_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; VAL_WORD_0; ADD_CLAUSES] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    S2N_RWV_CONDS_TAC THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (ASM_REWRITE_TAC[WORD_SUB_0; WORD_ADD_0] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_RWV_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_RWV_SIM_TAC: a precondition left")));;

let s2n_rwv_sim th =
  S2N_RWV_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_RWV_EX, th);;

let s2n_rwv_env =
  ["pc",`pc:num`; "returnaddress",`read X30 s`; "stackpointer",`read SP s`;
   "tga",`tga:int64`; "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`;
   "ev",`ev:num`; "mmf",`mmf:int64`];;

(* S2N_RUN_TAC of common.ml, also stopping at the offsets in stops           *)

let S2N_RWV_RUN_UNTIL_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RWV_RUN_UNTIL_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_RWV_RUN_UNTIL_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RWV_RUN_UNTIL_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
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
                           failwith "S2N_RWV_RUN_UNTIL_TAC: TLS variable")
              | None -> failwith "S2N_RWV_RUN_UNTIL_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_RWV_CT = prove
 (`!x1:int64 ct:byte.
     word_subword (word_subword (word_zx x1:int32) (0,16):int16) (0,8):byte =
     ct
     ==> word_and (word_zx x1:int32) (word 255) = word_zx ct`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST);;

let S2N_RWV_WFACT_TAC n =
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
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64] THENC
                                   TRY_CONV WORD_REDUCE_CONV)) wth));;

let S2N_RWV_CS = S2N_CALCULATE_STACKTRACE_TAC S2N_RWV_EX;;

let S2N_RWV_NORM_OWC_REGS_TAC regs =
  W(fun (asl,w) ->
    let s = rand w in
    let ls = map (fun r -> list_mk_icomb "read" [mk_const(r,[]); s]) regs in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && mem (lhand(concl th)) ls
      then CONV_RULE(RAND_CONV(TRY_CONV S2N_RWV_COND_NORM_CONV)) th else th));;

let S2N_RWV_BLOB_INIT_CALL k =
  S2N_RWV_WFACT_TAC 2 THEN S2N_RWV_NORM_OWC_REGS_TAC ["X1"] THEN
  W(fun g -> s2n_rwv_sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["b",`read X0 s`; "data",`read X1 s`; "size",s2n_rwv_value g `read W2`] @
    s2n_rwv_env) k);;

let s2n_rwv_subs extra =
  [layout "s2n_calculate_stacktrace",
   (fun k -> S2N_RWV_CS [`pc:num`; `read X30 s`] k);
   layout "s2n_blob_init", S2N_RWV_BLOB_INIT_CALL] @ extra;;

let S2N_RWV_RUN_TAC extra stops =
  S2N_RWV_RUN_UNTIL_TAC (S2N_RWV_EX, s2n_rwv_subs extra) stops;;

let S2N_RWV_ZX8_EQ = prove
 (`!(x:byte) n. n < 256 ==> (word_zx x:int32 = word n <=> x = word n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32; DIMINDEX_8] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 32 = val x /\ n MOD 2 EXP 32 = n /\
                n MOD 2 EXP 8 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RWV_CT_EQ =
  let f n = MP (SPECL [`ct:byte`; mk_small_numeral n] S2N_RWV_ZX8_EQ)
               (EQT_ELIM(NUM_LT_CONV(mk_binop `(<):num->num->bool`
                  (mk_small_numeral n) `256`))) in
  GEN `ct:byte` (end_itlist CONJ (map f [20; 21; 22; 23]));;

let s2n_rwv_lemmas () =
  [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_0; WORD_SUB_EQ_0; COND_ID;
   S2N_RWV_CT_EQ];;

let S2N_RWV_BIT2 = prove
 (`!x:int32. (bit 2 x ==> ~(word_and x (word 4) = word 0) /\
                          ~(val(word_and x (word 4)) = 0)) /\
             (~bit 2 x ==> word_and x (word 4) = word 0 /\
                           val(word_and x (word 4)) = 0)`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN
  MP_TAC(ISPECL [`x:int32`; `2`] (CONJUNCT1 WORD_AND_POW2)) THEN
  REWRITE_TAC[DIMINDEX_32; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  BOOL_CASES_TAC `bit 2 (x:int32)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV));;

let S2N_RWV_OR4 = prove
 (`!x y:int32. ~(word_and y (word 4) = word 0)
               ==> ~(word_or x (word_and y (word 4)) = word 0) /\
                   ~(val(word_or x (word_and y (word 4))) = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_OR_EQ_0] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The check of the length of the record against the largest one (a signed   *)
(* comparison after 16-bit arithmetic).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_AND16 = prove
 (`!n. n < 65536 ==> word_and (word_zx (word n:int64):int32) (word 65535) =
                     word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `65535 = 2 EXP 16 - 1`; WORD_AND_MASK_WORD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
                               DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 16 = n`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `n < 65536` THEN ARITH_TAC);;

let S2N_RWV_ADD16 = prove
 (`!c n. c + n < 65536
         ==> word_and (word_add (word c) (word n)) (word 65535):int32 =
             word(c + n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `65535 = 2 EXP 16 - 1`; WORD_AND_MASK_WORD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `(c + n) MOD 2 EXP 32 = c + n /\ (c + n) MOD 2 EXP 16 = c + n`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `c + n < 65536` THEN ARITH_TAC);;

(* The length of the protected part (data, type and tag) as the code         *)
(* computes it in 16 bits, and the space left in the record stuffer          *)

let S2N_RWV_AND16W = prove
 (`!n. n < 65536 ==> word_and (word n:int32) (word 65535) = word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `65535 = 2 EXP 16 - 1`; WORD_AND_MASK_WORD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n /\ n MOD 2 EXP 16 = n`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `n < 65536` THEN ARITH_TAC);;

let S2N_RWV_IVAL_WORD = prove
 (`!n. n < 2 EXP 31 ==> ival(word n:int32) = &n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ival; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n < 2 EXP 31` THEN ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `n < 2 EXP 31` THEN CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[GSYM NOT_LE]]);;

let S2N_RWV_INT3 = prove
 (`!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`,
  INT_ARITH_TAC);;

let S2N_RWV_LT = prove
 (`!m n:int32.
     ~(ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n)))
     <=> ival m < ival n`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`m:int32`; `n:int32`] ICONG_WORD_SUB) THEN
  MP_TAC(ISPEC `m:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `n:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `word_sub m n:int32` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  SPEC_TAC(`ival(word_sub m n:int32)`,`d:int`) THEN
  SPEC_TAC(`ival(m:int32)`,`x:int`) THEN SPEC_TAC(`ival(n:int32)`,`y:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `-- &2 < k /\ k:int < &2` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_RWV_INT3) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

(* The record length check: with c + kk + 4 < lim < 2^31 the branch to the   *)
(* error is not taken                                                        *)

let S2N_RWV_LENCHK = prove
 (`!c kk lim.
     c + kk + 4 < lim /\ lim < 2 EXP 31 /\ kk < 65536 /\ c + kk < 65536
     ==> ~((ival(word_sub (word_add (word_and (word_add (word c)
                (word_and (word_zx (word kk:int64)) (word 65535)))
                (word 65535)) (word 4)) (word lim):int32) < &0 <=>
            ~(ival (word_add (word_and (word_add (word c)
                (word_and (word_zx (word kk:int64)) (word 65535)))
                (word 65535)) (word 4):int32) - &lim =
              ival(word_sub (word_add (word_and (word_add (word c)
                (word_and (word_zx (word kk:int64)) (word 65535)))
                (word 65535)) (word 4)) (word lim):int32))))`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_SIMP_TAC[S2N_RWV_AND16; S2N_RWV_ADD16] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  MP_TAC(SPECL [`word(c + kk + 4):int32`; `word lim:int32`] S2N_RWV_LT) THEN
  ASM_SIMP_TAC[S2N_RWV_IVAL_WORD; ARITH_RULE `(c + kk) + 4 = c + kk + 4`;
               ARITH_RULE `c + kk + 4 < lim /\ lim < 2 EXP 31
                           ==> c + kk + 4 < 2 EXP 31`] THEN
  REWRITE_TAC[INT_OF_NUM_LT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The same check for the plaintext record (no addend), after S2N_RWV_LEN0:  *)
(* kk + 4 < lim                                                              *)

let S2N_RWV_LENCHK0 = prove
 (`!kk lim.
     kk + 4 < lim /\ lim < 2 EXP 31
     ==> ~((ival(word_sub (word_add (word kk) (word 4)) (word lim):int32) <
            &0 <=>
            ~(ival (word_add (word kk) (word 4):int32) - &lim =
              ival(word_sub (word_add (word kk) (word 4))
                            (word lim):int32))))`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  MP_TAC(SPECL [`word(kk + 4):int32`; `word lim:int32`] S2N_RWV_LT) THEN
  ASM_SIMP_TAC[S2N_RWV_IVAL_WORD;
               ARITH_RULE `kk + 4 < lim /\ lim < 2 EXP 31
                           ==> kk + 4 < 2 EXP 31`] THEN
  REWRITE_TAC[INT_OF_NUM_LT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_RWV_LEN17 = prove
 (`!kk. kk <= 16384
        ==> word_and
             (word_add
              (word_and
               (word_add
                (word_and (word_and (word_zx (word kk:int64):int32)
                  (word 65535)) (word 65535))
                (word 16))
               (word 65535))
              (word 1))
             (word 65535) = word(kk + 17)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `kk < 65536 /\ kk + 16 < 65536 /\ kk + 17 < 65536`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `kk <= 16384` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_RWV_AND16] THEN ASM_SIMP_TAC[S2N_RWV_AND16W] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN ASM_SIMP_TAC[S2N_RWV_AND16W] THEN
  REWRITE_TAC[GSYM WORD_ADD; ARITH_RULE `(kk + 16) + 1 = kk + 17`] THEN
  ASM_SIMP_TAC[S2N_RWV_AND16W]);;

(* The 16-bit mask of the length of the data of a plaintext record           *)

let S2N_RWV_LEN0 = prove
 (`!kk. kk <= 16384
        ==> word_and (word_and (word_zx (word kk:int64)) (word 65535))
                     (word 65535) = (word kk:int32)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `kk < 65536` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_RWV_AND16; S2N_RWV_AND16W]);;

let S2N_RWV_FS5 = prove
 (`!fs:int32. 5 <= val fs ==> val(word_sub fs (word 5)) = val fs - 5`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_RWV_PC_TAC =
  W(fun (asl,w) ->
    let has t = exists (fun (_,th) -> concl th = t) asl in
    let fl =
      if has `bit 2 (flg:int32)`
      then let th1 = MP (CONJUNCT1(SPEC `flg:int32` S2N_RWV_BIT2))
                        (ASSUME `bit 2 (flg:int32)`) in
           [th1; GEN `x:int32` (MP (SPECL [`x:int32`; `flg:int32`] S2N_RWV_OR4)
                                  (CONJUNCT1 th1))]
      else if has `~bit 2 (flg:int32)`
      then [MP (CONJUNCT2(SPEC `flg:int32` S2N_RWV_BIT2))
               (ASSUME `~bit 2 (flg:int32)`)]
      else [] in
    let kl = if has `kk <= 16384`
             then [MATCH_MP (SPEC `kk:num` S2N_RWV_LEN17)
                     (ASSUME `kk <= 16384`)] @
                  (if has `c:int64 = word(pc + data_s2n_null_cipher)`
                   then [MATCH_MP (SPEC `kk:num` S2N_RWV_LEN0)
                           (ASSUME `kk <= 16384`)] else [])
             else [] in
    let fl5 = if has `5 <= val(fs:int32)`
              then [MATCH_MP (SPEC `fs:int32` S2N_RWV_FS5)
                      (ASSUME `5 <= val(fs:int32)`)] else [] in
    S2N_PC_TAC (s2n_rwv_lemmas() @ [CARRY_WORD_SUB] @ fl @ kl @ fl5));;

(* Resolve the PC by deciding its condition with the given provers           *)

let S2N_RWV_PC_DECIDE_TAC provers =
  W(fun (asl,w) ->
    let pcv = s2n_rwv_pc (asl,w) in
    let c = lhand(rator pcv) in
    let tac = FIRST (map (fun t -> t THEN NO_TAC) provers) in
    FIRST [SUBGOAL_THEN c ASSUME_TAC THENL [tac; ALL_TAC];
           SUBGOAL_THEN (mk_neg c) ASSUME_TAC THENL [tac; ALL_TAC]] THEN
    W(fun (asl,_) ->
      let th = snd(find (fun (_,th) -> concl th = c || concl th = mk_neg c)
                        asl) in
      let rw = if concl th = c then EQT_INTRO th else EQF_INTRO th in
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = pct)) THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [rw] THEN
      REWRITE_TAC[COND_CLAUSES] THEN DISCH_TAC));;

let S2N_RWV_SUB5 = prove
 (`!(osize:int32) (owc:int32).
     val owc + 5 <= val osize
     ==> val(word_sub (word_sub osize owc) (word 5)) =
         val osize - val owc - 5`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(owc:int32) <= val(osize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub osize owc:int32) = val osize - val owc`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word 5:int32) = 5` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `5 <= val(osize:int32) - val(owc:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`word_sub osize owc:int32`; `word 5:int32`]
               VAL_WORD_SUB_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let s2n_rwv_pc_provers () =
  [MATCH_MP_TAC S2N_RWV_LENCHK THEN REPEAT CONJ_TAC THEN S2N_RWV_ARITH_TAC;
   MATCH_MP_TAC S2N_RWV_LENCHK0 THEN REPEAT CONJ_TAC THEN S2N_RWV_ARITH_TAC;
   S2N_RWV_ARITH_TAC;
   SUBGOAL_THEN `val(owc:int32) + 5 <= val(osize:int32)`
    (fun th -> REWRITE_TAC[MATCH_MP S2N_RWV_SUB5 th]) THENL
    [S2N_RWV_ARITH_TAC; ALL_TAC] THEN S2N_RWV_ARITH_TAC];;

let S2N_RWV_DRIVE_TAC lemmas extra stops =
  let run = S2N_RWV_RUN_TAC extra stops in
  let pc_off t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let resolve (asl,w as g) =
    let pcv = s2n_rwv_pc g in
    let changed tac g' = s2n_rwv_pc g' <> pcv in
    (S2N_RWV_PC_TAC THEN
     W(fun g' -> if s2n_rwv_pc g' <> pcv then ALL_TAC else
       (S2N_RWV_PC_DECIDE_TAC (s2n_rwv_pc_provers()) ORELSE
        (W(fun (_,_) -> print_string "S2N_RWV_DRIVE_TAC: unresolved branch\n";
                        print_term pcv; print_newline();
                        FAIL_TAC
                         "S2N_RWV_DRIVE_TAC: unresolved branch"))))) g in
  let rec drive n (asl,w as g) =
    if n = 0 then failwith "S2N_RWV_DRIVE_TAC: too many branches" else
    let pcv = s2n_rwv_pc g in
    if pcv = `returnaddress:int64` || is_var pcv ||
       (match pc_off pcv with Some m -> mem m stops | None -> false)
    then ALL_TAC g
    else if is_cond pcv then (resolve THEN run THEN drive (n - 1)) g
    else failwith "S2N_RWV_DRIVE_TAC: unexpected PC" in
  run THEN drive 40;;

(* Apply tac to the goals that have not reached the return yet               *)
let S2N_RWV_ON_TAC tac =
  W(fun g -> if s2n_rwv_pc g = `returnaddress:int64` then ALL_TAC else tac);;

let S2N_RWV_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_RWV_NONZERO_TAC a n offs =
  W(fun (asl,w) ->
    let tm = list_mk_icomb "nonoverlapping"
               [mk_pair(a,mk_small_numeral n); `(word 0:int64,1)`] in
    let th = snd(find (fun (_,th) -> concl th = tm) asl) in
    MAP_EVERY (fun i ->
      ASSUME_TAC(MATCH_MP S2N_RWV_NONZERO
        (CONJ th (EQT_ELIM(NUM_LT_CONV
          (mk_binop `(<):num->num->bool` (mk_small_numeral i)
                    (mk_small_numeral n)))))))
     offs);;

let S2N_RWV_FACTS_TAC =
  S2N_RWV_NONZERO_TAC `stackpointer:int64` 4096
   [3856; 3800; 3880; 3976; 3832; 3816; 4056; 3796; 3798; 3904; 3928;
    4016] THEN
  S2N_RWV_NONZERO_TAC `conn:int64` 4280 [1752] THEN
  S2N_RWV_NONZERO_TAC `p:int64` 952 [8; 24; 936; 944];;

(* ------------------------------------------------------------------------- *)
(* Blobs and stuffers in the frame (as in s2n_record_parse_aead_proof.ml).   *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_BYTES24_FIELDS = prove
 (`!(a:int64) s V.
     read (memory :> bytes(a,24)) s = V
     ==> read (memory :> bytes64 a) s = word(V MOD 2 EXP 64) /\
         read (memory :> bytes32(word_add a (word 8))) s =
         word((V DIV 2 EXP 64) MOD 2 EXP 32)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  CONJ_TAC THEN AP_TERM_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
    REWRITE_TAC[READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
                ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
    REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RWV_BLOB_NUM_TAC a v =
  W(fun (asl,w) ->
    let s = rand w in
    let tm = vsubst [a,`a:int64`; s,`s:armstate`]
               `read (memory :> bytes(a:int64,24)) (s:armstate)` in
    let vv = mk_var(v,`:num`) in
    ABBREV_TAC (mk_eq(vv,tm)) THEN
    W(fun (asl,w) ->
      let ab = snd(find (fun (_,th) -> concl th = mk_eq(tm,vv)) asl) in
      let f1,f2 = CONJ_PAIR(CONV_RULE(ONCE_DEPTH_CONV
                    NORMALIZE_RELATIVE_ADDRESS_CONV)
                    (MATCH_MP S2N_RWV_BYTES24_FIELDS ab)) in
      let find_eq l = snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = l) asl) in
      let e1 = find_eq (lhand(concl f1)) and e2 = find_eq (lhand(concl f2)) in
      ASSUME_TAC(TRANS (SYM f1) e1) THEN ASSUME_TAC(TRANS (SYM f2) e2)));;

let S2N_RWV_BLOB_FIELDS_TAC a v =
  W(fun (asl,w) ->
    let s = rand w in
    let tm = vsubst [a,`a:int64`; s,`s:armstate`]
               `read (memory :> bytes(a:int64,24)) (s:armstate)` in
    let vv = mk_var(v,`:num`) in
    let ab = snd(find (fun (_,th) -> concl th = mk_eq(tm,vv)) asl) in
    let pure = filter (fun th -> vfree_in vv (concl th) &&
                         not(can (find_term (fun t -> type_of t = `:armstate`))
                                 (concl th)))
                      (map snd asl) in
    STRIP_ASSUME_TAC(REWRITE_RULE pure
      (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (MATCH_MP S2N_RWV_BYTES24_FIELDS ab))));;

(* ------------------------------------------------------------------------- *)
(* The overhead of the two kinds of record (no MAC, TLS 1.3).                *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_OVERHEAD = prove
 (`(!iv tag. s2n_tls_record_overhead_gcc13_O2
               (word(EL 0 s2n_hmac_digest_sizes_gcc13_O2)) (word 0) (word 34)
               iv tag = word 0) /\
   s2n_tls_record_overhead_gcc13_O2
     (word(EL 0 s2n_hmac_digest_sizes_gcc13_O2)) (word 2) (word 34)
     (word 0) (word 16) = word 16`,
  REWRITE_TAC[s2n_tls_record_overhead_gcc13_O2; s2n_hmac_digest_sizes_gcc13_O2;
              EL; HD] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_RWV_OVERHEAD_TH =
  s2n_rwv_inst S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ["hmac",`word 0:int32`; "version",`word 34:byte`]
   [VAL_WORD_0; S2N_RWV_OVERHEAD];;

let S2N_RWV_OVERHEAD_CALL k =
  s2n_rwv_sim S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["conn",`conn:int64`; "out",`read X1 s`;
     "mode",`read (memory :> bytes32(word_add conn (word 92))) s`;
     "cparams",`read (memory :> bytes64(word_add conn (word 576))) s`;
     "sparams",`read (memory :> bytes64(word_add conn (word 584))) s`;
     "version",`word 34:byte`;
     "cs",`read (memory :> bytes64 p) s`; "ra",`ra:int64`;
     "c",`read (memory :> bytes64 ra) s`; "hmac",`word 0:int32`;
     "ctype",`read (memory :> bytes32(read (memory :> bytes64 ra) s)) s`;
     "iv",`read (memory :> bytes8(word_add (read (memory :> bytes64 ra) s)
                                    (word 9))) s`;
     "tag",`read (memory :> bytes8(word_add (read (memory :> bytes64 ra) s)
                                     (word 10))) s`] @ s2n_rwv_env) k THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RWV_OVERHEAD; VAL_WORD_0]);;

let S2N_RWV_STUFFER_INIT_CALL k =
  W(fun g ->
    let st = s2n_rwv_value g `read X0` in
    let b = s2n_rwv_value g `read X1` in
    let v = if b = s2n_rwv_sp 3880 then "rblob" else "ivblob" in
    S2N_RWV_BLOB_NUM_TAC b v THEN
    s2n_rwv_sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     (["stuffer",`read X0 s`; "b",`read X1 s`; "blob",mk_var(v,`:num`)] @
      s2n_rwv_env) k THEN
    S2N_RWV_BLOB_FIELDS_TAC st v);;

(* ------------------------------------------------------------------------- *)
(* Zero extensions, the largest payload and the free space of out.           *)
(* ------------------------------------------------------------------------- *)

(* Normalize the facts read Xn s = v of the current state for the regs       *)

let S2N_RWV_NORM_REGS_TAC regs =
  W(fun (asl,w) ->
    let s = rand w in
    let ls = map (fun r -> list_mk_icomb "read" [mk_const(r,[]); s]) regs in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && mem (lhand(concl th)) ls
      then CONV_RULE(RAND_CONV S2N_RWV_ZX_CONV) th else th));;

let S2N_RWV_PAYLOAD_BOUND = prove
 (`!mfl ovr e. s2n_record_max_write_payload_gcc13_O2 mfl ovr e <= 16384`,
  REWRITE_TAC[s2n_record_max_write_payload_gcc13_O2] THEN ARITH_TAC);;

let S2N_RWV_PAYLOAD_POS = prove
 (`!mfl:int16 ovr:int32 e.
     ~(mfl = word 0) /\ ~(~(ovr = word 0) /\ val ovr <= e)
     ==> 0 < s2n_record_max_write_payload_gcc13_O2 mfl ovr e`,
  REWRITE_TAC[s2n_record_max_write_payload_gcc13_O2; GSYM VAL_EQ_0] THEN
  ARITH_TAC);;

let S2N_RWV_MIN_LEMMA = prove
 (`!mx len. mx < 2 EXP 16 /\ len < 2 EXP 64
            ==> (if val(word mx:int16) <= val(word len:int64)
                 then word_zx(word mx:int16):int64 else word len) =
                word(MIN len mx)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word mx:int16) = mx /\ val(word len:int64) = len`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16; DIMINDEX_64] THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[word_zx] THEN
  ASM_CASES_TAC `mx <= len` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* No wrap of the data of out at the write cursor: odata + owc is not NULL   *)
(* unless the stuffer is full and its data end at the top of memory.         *)

let S2N_RWV_NOWRAP = prove
 (`!(odata:int64) (osize:int32) (owc:int32).
     ~(odata = word 0) /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64
     ==> (val owc < val osize
          ==> ~(word_add odata (word(val owc)) = word 0)) /\
         val(word_sub osize owc) = val osize - val owc /\
         ~(~(word_sub osize owc = word 0) /\
           word_add odata (word(val owc)) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub osize owc:int32) = val osize - val owc`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `val(owc:int32) < val(osize:int32)
                ==> ~(word_add (odata:int64) (word(val owc)) = word 0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                               DIMINDEX_64] THEN
    MP_TAC(ISPEC `owc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `val(owc:int32) MOD 2 EXP 64 = val owc` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(owc:int32) < 2 EXP 32` THEN
      ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(val(odata:int64) + val(owc:int32)) MOD 2 EXP 64 =
                  val odata + val owc` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(odata:int64 = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[VAL_EQ_0] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_RWV_NOWRAP2 = prove
 (`!(odata:int64) (osize:int32) (owc:int32).
     val owc <= val osize /\ val odata + val osize <= 2 EXP 64
     ==> val(word_add odata (word(val owc))) + val(word_sub osize owc) <=
         2 EXP 64 /\
         (val owc < val osize
          ==> val(word_add odata (word(val owc))) = val odata + val owc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub osize owc:int32) = val osize - val owc`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  MP_TAC(ISPEC `owc:int32` VAL_BOUND) THEN
  MP_TAC(ISPEC `odata:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(owc:int32) MOD 2 EXP 64 = val owc` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `val(odata:int64) + val(owc:int32) < 2 EXP 64` THENL
     [ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `val(owc:int32) = val(osize:int32)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[SUB_REFL; ADD_CLAUSES] THEN
      MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ] THEN
      CONV_TAC NUM_REDUCE_CONV];
    DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let S2N_RWV_PAYLOAD_CALL k =
  ABBREV_TAC `mx = s2n_record_max_write_payload_gcc13_O2 mfl ovr
                    (s2n_record_max_write_extra_gcc13_O2 htype (word 34))` THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `mx:num`
    then ASSUME_TAC(REWRITE_RULE[th]
           (SPECL [`mfl:int16`; `ovr:int32`;
                   `s2n_record_max_write_extra_gcc13_O2 htype (word 34)`]
             S2N_RWV_PAYLOAD_BOUND))
    else NO_TAC) THEN
  s2n_rwv_sim
   S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["conn",`conn:int64`; "out",`read X1 s`; "config",`cfg:int64`;
     "mfl",`mfl:int16`; "override",`ovr:int32`; "htype",`htype:int32`;
     "version",`word 34:byte`] @ s2n_rwv_env) k THEN
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `~(mfl:int16 = word 0)`) asl &&
       exists (fun (_,th) -> concl th = `~(~(ovr:int32 = word 0) /\
         val ovr <= s2n_record_max_write_extra_gcc13_O2 htype (word 34))`) asl
    then
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `mx:num`
        then MP_TAC(REWRITE_RULE[th]
           (SPECL [`mfl:int16`; `ovr:int32`;
                   `s2n_record_max_write_extra_gcc13_O2 htype (word 34)`]
             S2N_RWV_PAYLOAD_POS))
        else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC
    else ALL_TAC);;

let s2n_rwv_rs n =
  let a = s2n_rwv_sp (3976 + n) in
  if n = 0 then vsubst [a,`a:int64`] `read (memory :> bytes64 a) s`
  else if n = 36 then vsubst [a,`a:int64`] `read (memory :> bytes8 a) s`
  else vsubst [a,`a:int64`] `read (memory :> bytes32 a) s`;;

let s2n_rwv_rstuffer =
  ["bdata",s2n_rwv_rs 0; "bsize",s2n_rwv_rs 8; "size",s2n_rwv_rs 8;
   "wc",s2n_rwv_rs 28; "hwm",s2n_rwv_rs 32; "fl",s2n_rwv_rs 36];;

let S2N_RWV_SUBWORD16 = prove
 (`!n. word_subword (word n:int32) (0,16):int16 = word n`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD;
                           DIMINDEX_32; DIMINDEX_16] THEN
  REWRITE_TAC[EXP; DIV_1; MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RWV_SUBWORD8 = prove
 (`!ct:byte. word_subword (word_subword (word_zx ct:int32) (0,16):int16)
                          (0,8):byte = ct`,
  CONV_TAC WORD_BLAST);;

(* The facts read Xn s = v of the current state for the regs, normalized     *)
(* with the 16-bit arithmetic of kk (kk <= 16384)                            *)

let S2N_RWV_NORM16_TAC regs =
  S2N_RWV_NORM_REGS_TAC regs THEN
  SUBGOAL_THEN `kk < 65536 /\ 17 + kk < 65536 /\ 0 + kk < 65536` MP_TAC THENL
   [UNDISCH_TAC `kk <= 16384` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let t1,t2 = CONJ_PAIR th in let t2,t3 = CONJ_PAIR t2 in
    let ths = [MATCH_MP S2N_RWV_AND16 t1;
               MATCH_MP (SPECL [`17`; `kk:num`] S2N_RWV_ADD16) t2;
               MATCH_MP (SPECL [`0`; `kk:num`] S2N_RWV_ADD16) t3] in
    W(fun (asl,w) ->
      let s = rand w in
      let ls = map (fun r -> list_mk_icomb "read" [mk_const(r,[]); s]) regs in
      RULE_ASSUM_TAC(fun th ->
        if is_eq(concl th) && mem (lhand(concl th)) ls
        then CONV_RULE(RAND_CONV(REWRITE_CONV ths THENC S2N_RWV_ZX_CONV)) th
        else th)));;

(* The argument in the low byte or the low 16 bits of W1                     *)

let S2N_RWV_W1_ARG_TAC bits =
  W(fun (asl,w) ->
    let s = rand w in
    let tm = if bits = 8 then
               vsubst[s,`s:armstate`] `read (W1 :> bottom_16 :> bottom_8) s`
             else vsubst[s,`s:armstate`] `read (W1 :> bottom_16) s` in
    let x1 = s2n_rwv_value (asl,w) `read X1` in
    let x1th = ASSUME(mk_eq(mk_comb(`read X1`,s),x1)) in
    let th = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                           READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                           READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THENC
              REWRITE_CONV[x1th] THENC S2N_RWV_ZX_CONV THENC
              REWRITE_CONV[S2N_RWV_SUBWORD16; S2N_RWV_SUBWORD8] THENC
              TRY_CONV WORD_REDUCE_CONV) tm in
    ASSUME_TAC(PROVE_HYP (snd(find (fun (_,t) -> concl t = concl x1th) asl))
                 th));;

let S2N_RWV_TEMP_TAC tms =
  MAP_EVERY (fun (t,tac) -> SUBGOAL_THEN t ASSUME_TAC THENL [tac; ALL_TAC])
            tms;;

let S2N_RWV_DROP_TAC tms =
  MAP_EVERY (fun t ->
    TRY(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = t))))
    tms;;

(* Normalize the write cursor of the record stuffer (word_add (word a)       *)
(* (word b) to word(a + b)) and add val(word n) = n for it while a callee    *)
(* is simulated                                                              *)

let S2N_RWV_RWC_NORM_TAC =
  W(fun (asl,w) ->
    let l = vsubst[rand w,`s:armstate`] (s2n_rwv_rs 28) in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM WORD_ADD] THENC
                               S2N_RWV_REDUCE_CONV)) th
      else th));;

let s2n_rwv_rwc_valfact (asl,w) =
  let l = vsubst[rand w,`s:armstate`] (s2n_rwv_rs 28) in
  try
    let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = l) asl))) in
    match v with
      Comb(Const("word",_),n) when not(is_numeral n) ->
        Some(mk_eq(mk_comb(`val:int32->num`,v),n))
    | _ -> None
  with Failure _ -> None;;

let S2N_RWV_WITH_RWC_TAC tac =
  S2N_RWV_RWC_NORM_TAC THEN
  W(fun g ->
    match s2n_rwv_rwc_valfact g with
      None -> tac
    | Some t ->
        SUBGOAL_THEN t ASSUME_TAC THENL
         [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
          S2N_RWV_ARITH_TAC;
          ALL_TAC] THEN
        tac THEN S2N_RWV_DROP_TAC [t]);;

(* The fields of a stuffer at a in the frame from the number v of the 24     *)
(* bytes of its blob, if they are not facts yet                              *)

let S2N_RWV_ENSURE_FIELDS_TAC a v =
  W(fun (asl,w) ->
    let s = rand w in
    let tm = vsubst [a,`a:int64`; s,`s:armstate`]
               `read (memory :> bytes64 (a:int64)) (s:armstate)` in
    if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = tm) asl
    then ALL_TAC else S2N_RWV_BLOB_FIELDS_TAC a v);;

let S2N_RWV_WRITE_UINT8_CALL k =
  S2N_RWV_ENSURE_FIELDS_TAC (s2n_rwv_sp 3976) "rblob" THEN
  S2N_RWV_NORM_REGS_TAC ["X1"] THEN
  S2N_RWV_W1_ARG_TAC 8 THEN
  S2N_RWV_WITH_RWC_TAC
   (W(fun g ->
     let u = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
               lhand(concl th) = mk_comb(`read (W1 :> bottom_16 :> bottom_8)`,
                                         rand(snd g))) (fst g)))) in
     s2n_rwv_sim S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
      (["stuffer",`read X0 s`; "u",u] @ s2n_rwv_rstuffer @ s2n_rwv_env) k));;

let S2N_RWV_WRITE_UINT16_CALL k =
  S2N_RWV_ENSURE_FIELDS_TAC (s2n_rwv_sp 3976) "rblob" THEN
  S2N_RWV_NORM16_TAC ["X1"] THEN
  S2N_RWV_W1_ARG_TAC 16 THEN
  W(fun g ->
    let u = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
              lhand(concl th) = mk_comb(`read (W1 :> bottom_16)`,
                                        rand(snd g))) (fst g)))) in
    s2n_rwv_sim S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     (["stuffer",`read X0 s`; "u",u] @ s2n_rwv_rstuffer @ s2n_rwv_env) k);;

(* ------------------------------------------------------------------------- *)
(* The nonce (as in s2n_record_parse_aead_proof.ml): the 8 bytes q_i of the  *)
(* sequence number and the 12 bytes iv_i of the implicit IV, the writes of   *)
(* 4 zero bytes and of the sequence number into the 16-byte buffer of the    *)
(* nonce, and the XOR loop unrolled.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_BYTES32 = prove
 (`!(a:int64) s. read (memory :> bytes(a,4)) s =
                 val(read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT]);;

let S2N_RWV_BYTES_BYTELIST = prove
 (`!(a:int64) n l s.
     read (memory :> bytes(a,n)) s = num_of_bytelist l /\ LENGTH l = n
     ==> read (memory :> bytelist(a,n)) s = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  MESON_TAC[]);;

let S2N_RWV_BYTE8_TAC th =
  let n = snd(dest_pair(rand(rand(lhand(lhand(concl th)))))) in
  let nn = dest_small_numeral n in
  let l = mk_list(replicate `word 0:byte` nn,`:byte`) in
  let th' =
    if rand(concl th) = `0` then
      TRANS th (CONV_RULE(LAND_CONV(REWRITE_CONV[num_of_bytelist;
        VAL_WORD_0] THENC NUM_REDUCE_CONV))
        (REFL(mk_comb(`num_of_bytelist`,l))))
    else th in
  let l' = rand(rand(concl th')) in
  let lth = LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,l')) in
  let bth = MATCH_MP S2N_RWV_BYTES_BYTELIST (CONJ th' lth) in
  let eth = CONV_RULE(LAND_CONV BYTELIST_EXPAND_CONV) bth in
  STRIP_ASSUME_TAC(REWRITE_RULE[CONS_11] eth);;

let s2n_rwv_ivlist =
  mk_list(map (fun i -> mk_var("iv_"^string_of_int i,`:byte`)) (0--11),
          `:byte`);;

let s2n_rwv_qlist =
  mk_list(map (fun i -> mk_var("q_"^string_of_int i,`:byte`)) (0--7),
          `:byte`);;

let S2N_RWV_DIGITS_TAC seqp ivp =
  W(fun (asl,w) ->
    let s = rand w in
    let st = vsubst[seqp,`a:int64`; s,`s:armstate`]
               `read (memory :> bytelist(a:int64,8)) (s:armstate)` in
    let it = vsubst[ivp,`a:int64`; s,`s:armstate`]
               `read (memory :> bytelist(a:int64,12)) (s:armstate)` in
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] o
      check (fun th -> concl th = mk_eq(st,`seq:byte list`))) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    BYTELIST_DIGITIZE_TAC "q_" st THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `seq:byte list`)) THEN
    BYTELIST_DIGITIZE_TAC "iv_" it THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ivb:byte list`)));;

let S2N_RWV_WRITE_BYTES n wc =
  let w32 i = mk_comb(`word:num->int32`,mk_small_numeral i) in
  s2n_rwv_inst S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ["size",w32 n; "bsize",`word 16:int32`; "wc",w32 wc; "hwm",w32 wc]
   [MAX; MIN];;

let S2N_RWV_WRITE_BYTES_4 = S2N_RWV_WRITE_BYTES 4 0;;

let S2N_RWV_WRITE_BYTES_8 = S2N_RWV_WRITE_BYTES 8 4;;

let S2N_RWV_WRITE_BYTES_CALL k =
  S2N_RWV_ENSURE_FIELDS_TAC (s2n_rwv_sp 4056) "ivblob" THEN
  W(fun g ->
    let x2 = s2n_rwv_value g `read X2` in
    let s = rand(snd g) in
    S2N_RWV_WFACT_TAC 2 THEN
    if x2 = `word 4:int64` then
      SUBGOAL_THEN (vsubst[s,`s:armstate`]
         `read (memory :> bytes(word_add (stackpointer:int64) (word 4016),4))
            (s:armstate) = 0`)
       ASSUME_TAC THENL
       [ASM_REWRITE_TAC[S2N_RWV_BYTES32; VAL_WORD_0]; ALL_TAC] THEN
      s2n_rwv_sim S2N_RWV_WRITE_BYTES_4
       (["stuffer",`read X0 s`; "data",`read X1 s`;
         "bdata",s2n_rwv_sp 3816;
         "fl",`read (memory :> bytes8 (word_add stackpointer (word 4092))) s`;
         "x",`0`] @ s2n_rwv_env) k THEN
      W(fun g' -> let s' = rand(snd g') in
        FIRST_ASSUM(S2N_RWV_BYTE8_TAC o check (fun th ->
          concl th = vsubst[s',`s:armstate`]
           `read (memory :> bytes(word_add (stackpointer:int64) (word 3816),4))
              (s:armstate) = 0`)))
    else
      s2n_rwv_sim S2N_RWV_WRITE_BYTES_8
       (["stuffer",`read X0 s`; "data",`read X1 s`;
         "bdata",s2n_rwv_sp 3816;
         "fl",`read (memory :> bytes8 (word_add stackpointer (word 4092))) s`;
         "x",mk_comb(`num_of_bytelist`,s2n_rwv_qlist)] @
        s2n_rwv_env) k THEN
      W(fun g' -> let s' = rand(snd g') in
        FIRST_ASSUM(S2N_RWV_BYTE8_TAC o check (fun th ->
          concl th = vsubst[s',`s:armstate`]
           (mk_eq(`read (memory :> bytes(word_add (stackpointer:int64)
                                           (word 3820),8)) (s:armstate)`,
                  mk_comb(`num_of_bytelist`,s2n_rwv_qlist)))))));;

let S2N_RWV_NOWRAP0 = prove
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

let S2N_RWV_VAL_OFFSET = prove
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

let S2N_RWV_STACK_BOUND_TAC i k =
  let tm = mk_binop `(<=):num->num->bool`
    (mk_binop `(+):num->num->num`
      (mk_comb(`val:int64->num`,s2n_rwv_sp i)) (mk_small_numeral k))
    `2 EXP 64` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MP_TAC(SPECL [`stackpointer:int64`; `4096`; mk_small_numeral i;
                  mk_small_numeral k] S2N_RWV_VAL_OFFSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; SIMP_TAC[]];
    ALL_TAC];;

let S2N_RWV_STACK_FACTS_TAC =
  SUBGOAL_THEN `val(stackpointer:int64) + 4096 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RWV_NOWRAP0 THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_RWV_STACK_BOUND_TAC 3816 16;;

let s2n_rwv_byte8_facts (asl,w) =
  let s = rand w in
  filter (fun th -> is_eq(concl th) &&
           (match lhand(concl th) with
              Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                Comb(Const("bytes8",_),_))),s') -> s' = s
            | _ -> false)) (map snd asl);;

let S2N_RWV_NONCE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let lhs = vsubst[s,`s:armstate`]
      `read (memory :> bytelist(word_add (stackpointer:int64) (word 3816),12))
            (s:armstate)` in
    let rhs = list_mk_comb(`tls_record_nonce`,
                [s2n_rwv_ivlist; mk_comb(`tls_num`,s2n_rwv_qlist)]) in
    let lth = CONJ
      (LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,s2n_rwv_ivlist)))
      (LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,s2n_rwv_qlist))) in
    let nth = MATCH_MP S2N_RECORD_PARSE_AEAD_NONCE lth in
    let facts = s2n_rwv_byte8_facts (asl,w) in
    SUBGOAL_THEN (mk_eq(lhs,rhs)) ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [nth] THEN
      CONV_TAC(RAND_CONV(REWRITE_CONV
        [ARITH_RULE `4 = SUC(SUC(SUC(SUC 0)))`; REPLICATE; APPEND; MAP2])) THEN
      CONV_TAC(LAND_CONV BYTELIST_EXPAND_CONV) THEN
      REWRITE_TAC facts THEN REWRITE_TAC[CONS_11] THEN
      REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST;
      ALL_TAC]);;

(* Remove the byte facts of the nonce buffer, the sequence number and the    *)
(* IV, after the bytelist facts that replace them                            *)

let S2N_RWV_CLEAN_TAC seqp ivp =
  W(fun (asl,w) ->
    let s = rand w in
    let lhs = vsubst[seqp,`a:int64`; s,`s:armstate`]
      `read (memory :> bytelist(a:int64,8)) (s:armstate)` in
    let facts = s2n_rwv_byte8_facts (asl,w) in
    SUBGOAL_THEN (mk_eq(lhs,s2n_rwv_qlist)) ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BYTELIST_EXPAND_CONV) THEN REWRITE_TAC facts;
      ALL_TAC] THEN
    let in_range lo hi a =
      match a with
        Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),n))
          when b = `p:int64` && is_numeral n ->
          let k = dest_small_numeral n in lo <= k && k < hi
      | _ -> false in
    let is_buf a =
      match a with
        Comb(Comb(Const("word_add",_),Var("stackpointer",_)),
             Comb(Const("word",_),n)) ->
          let k = dest_small_numeral n in 3816 <= k && k < 3828
      | _ -> false in
    let drop th =
      match concl th with
        Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
            Comb(Const("bytes8",_),a))),_)),_) ->
          in_range 904 940 a || in_range 936 952 a || is_buf a
      | _ -> false in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check drop)));;

let S2N_RWV_ZX_WORD16 = prove
 (`!n. word_zx (word n:int32):int16 = word n`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_16; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* Normalize the fact read c s = v of the current state for the component c  *)

let S2N_RWV_NORM_FACT_TAC c =
  SUBGOAL_THEN `kk < 65536` ASSUME_TAC THENL
   [UNDISCH_TAC `kk <= 16384` THEN ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = rand w in
    let l = mk_comb(c,s) in
    let ths = [MATCH_MP S2N_RWV_AND16 (ASSUME `kk < 65536`);
               GSYM WORD_ADD; ARITH_RULE `(kk + 1) + 16 = kk + 17`;
               S2N_RWV_ZX_WORD16] in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then CONV_RULE(RAND_CONV(S2N_RWV_ZX_CONV THENC REWRITE_CONV ths THENC
                               S2N_RWV_ZX_CONV THENC REWRITE_CONV ths)) th
      else th));;

let S2N_RWV_AAD_INIT_CALL k =
  S2N_RWV_NORM_FACT_TAC
    `read (memory :> bytes16(word_add stackpointer (word 4020)))` THEN
  SUBGOAL_THEN `val(word(kk + 17):int16) = kk + 17` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `kk <= 16384` THEN ARITH_TAC; ALL_TAC] THEN
  s2n_rwv_sim S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["header",`read X0 s`; "ad",`read X1 s`; "t",`word 23:byte`;
     "v",`word 771:int16`; "len",`word(kk + 17):int16`;
     "adata",s2n_rwv_sp 3800; "asize",`word 5:int32`;
     "e0",`read (memory :> bytes32(word_add tlsb (word 32))) s`] @
    s2n_rwv_env) k THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `val(word(kk + 17):int16) = kk + 17`));;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_writev_bytes for one iovec: the bytes from offs.              *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_NUM_OF_BYTELIST_APPEND = prove
 (`!l1 l2. num_of_bytelist(APPEND l1 l2) =
           num_of_bytelist l1 + 2 EXP (8 * LENGTH l1) * num_of_bytelist l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; num_of_bytelist; LENGTH; MULT_CLAUSES; EXP;
                  ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC n = 8 + 8 * n`; EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_RWV_NUM_BOUND = prove
 (`!l:byte list. num_of_bytelist l < 2 EXP (8 * LENGTH l)`,
  GEN_TAC THEN REWRITE_TAC[GSYM EXP_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NUM_OF_BYTELIST_BOUND]);;

let S2N_RWV_NUM_SUB_LIST = prove
 (`!(x:byte list) offs n.
     offs + n <= LENGTH x
     ==> (num_of_bytelist x DIV 2 EXP (8 * offs)) MOD 2 EXP (8 * n) =
         num_of_bytelist(SUB_LIST(offs,n) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:byte list) = APPEND (SUB_LIST(0,offs) x)
                   (APPEND (SUB_LIST(offs,n) x)
                     (SUB_LIST(offs + n,LENGTH x - (offs + n)) x))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV)
                [th]) THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM(ISPECL [`x:byte list`; `offs:num`]
                                 SUB_LIST_TOPSPLIT)] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `LENGTH(x:byte list) - offs = n + (LENGTH x - (offs + n))`
    SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[SUB_LIST_SPLIT]];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_RWV_NUM_OF_BYTELIST_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
  SUBGOAL_THEN `MIN offs (LENGTH(x:byte list)) = offs /\
                MIN n (LENGTH x - offs) = n` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `SUB_LIST(0,offs) (x:byte list)` S2N_RWV_NUM_BOUND) THEN
  MP_TAC(ISPEC `SUB_LIST(offs,n) (x:byte list)` S2N_RWV_NUM_BOUND) THEN
  REWRITE_TAC[LENGTH_SUB_LIST; SUB_0] THEN
  SUBGOAL_THEN `MIN offs (LENGTH(x:byte list)) = offs /\
                MIN n (LENGTH x - offs) = n` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`num_of_bytelist(SUB_LIST(0,offs) (x:byte list))`,`a:num`) THEN
  SPEC_TAC(`num_of_bytelist(SUB_LIST(offs,n) (x:byte list))`,`b:num`) THEN
  SPEC_TAC(`num_of_bytelist(SUB_LIST(offs + n,LENGTH x - (offs + n))
                             (x:byte list))`,`c:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((a + 2 EXP (8 * offs) * (b + 2 EXP (8 * n) * c)) DIV
                 (2 EXP (8 * offs))) = b + 2 EXP (8 * n) * c` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `a:num` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `c:num` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let S2N_RWV_WRITEV_RESULT = prove
 (`!(idata:int64) (x:byte list) offs n.
     offs + n <= LENGTH x /\ LENGTH x < 2 EXP 32
     ==> s2n_stuffer_writev_result_gcc13_O2 (\j. idata) (\j. word(LENGTH x))
           (\j. num_of_bytelist x) 1 0 offs n =
         (if offs < LENGTH x /\ idata = word 0 then (S2N_ERR_NULL,0,0)
          else (0,n,num_of_bytelist(SUB_LIST(offs,n) x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(x:byte list)):int64) = LENGTH x`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `LENGTH(x:byte list) < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[num_CONV `1`; s2n_stuffer_writev_result_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `LENGTH(x:byte list) <= offs` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `n = 0 /\ ~(offs < LENGTH(x:byte list))` STRIP_ASSUME_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist];
    ALL_TAC] THEN
  SUBGOAL_THEN `offs < LENGTH(x:byte list) /\
                ~(2 EXP 32 <= LENGTH x - offs) /\ n <= LENGTH x - offs`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  MATCH_MP_TAC S2N_RWV_NUM_SUB_LIST THEN ASM_REWRITE_TAC[]);;

let S2N_RWV_ZX_WORD32 = prove
 (`!n. word_zx (word n:int64):int32 = word n`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_RWV_BYTES32_OF_64 = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s =
                 word_zx (read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; bytes64; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`;
              ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT] THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

(* s2n_stuffer_writev_bytes of the one iovec, with the 64-bit length and the *)
(* bytes of the iovec fixed, the counts reduced                              *)

let S2N_RWV_LT1 = prove
 (`!P. (!j. j < 1 ==> P j) <=> P 0`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `j < 1 <=> j = 0`] THEN MESON_TAC[]);;

let S2N_RWV_WRITEV_TH =
  let th = s2n_rwv_inst
   S2N_STUFFER_WRITEV_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ["count",`word 1:int64`; "base",`\j:num. (idata:int64)`;
    "len",`\j:num. word(LENGTH(x:byte list)):int64`;
    "cont",`\j:num. num_of_bytelist(x:byte list)`]
   [VAL_WORD_1] in
  CONV_RULE(REWRITE_CONV[S2N_RWV_LT1] THENC DEPTH_CONV BETA_CONV THENC
            REWRITE_CONV[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0]) th;;

let S2N_RWV_WREG_TAC n =
  S2N_RWV_WFACT_TAC n THEN
  W(fun (asl,w) ->
    let l = list_mk_icomb "read" [mk_const("W"^string_of_int n,[]); rand w] in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then CONV_RULE(RAND_CONV(S2N_RWV_ZX_CONV THENC
                               REWRITE_CONV[S2N_RWV_ZX_WORD32])) th
      else th));;

let S2N_RWV_WRITEV_CALL k =
  let tv1 = `val(word offs:int32) = offs`
  and tv2 = `val(word kk:int32) = kk`
  and tres = `s2n_stuffer_writev_result_gcc13_O2 (\j. idata:int64)
                (\j. word(LENGTH(x:byte list))) (\j. num_of_bytelist x) 1 0
                offs kk =
              (if offs < LENGTH x /\ idata = word 0 then (S2N_ERR_NULL,0,0)
               else (0,kk,num_of_bytelist(SUB_LIST(offs,kk) x)))` in
  let bt = `LENGTH(x:byte list) < 2 EXP 32 /\ offs + len <= LENGTH x /\
            kk <= len` in
  S2N_RWV_ENSURE_FIELDS_TAC (s2n_rwv_sp 3976) "rblob" THEN
  S2N_RWV_WREG_TAC 3 THEN S2N_RWV_WREG_TAC 4 THEN
  S2N_RWV_TEMP_TAC
   [tv1, REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
         MAP_EVERY UNDISCH_TAC [`LENGTH(x:byte list) < 2 EXP 32`;
                                `offs + len <= LENGTH(x:byte list)`] THEN
         ARITH_TAC;
    tv2, REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
         UNDISCH_TAC `kk <= 16384` THEN ARITH_TAC;
    `val(word(LENGTH(x:byte list)):int64) = LENGTH x`,
         REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
         UNDISCH_TAC `LENGTH(x:byte list) < 2 EXP 32` THEN ARITH_TAC;
    tres, MATCH_MP_TAC S2N_RWV_WRITEV_RESULT THEN
          MAP_EVERY UNDISCH_TAC [`LENGTH(x:byte list) < 2 EXP 32`;
                                 `offs + len <= LENGTH(x:byte list)`;
                                 `kk <= len`] THEN ARITH_TAC] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhand(concl th)) &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
            Comb(Const("bytelist",_),p))),_) ->
            p = `idata:int64,LENGTH(x:byte list)`
        | _ -> false)
    then ASSUME_TAC(CONJUNCT2(GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] th))
    else NO_TAC) THEN
  s2n_rwv_sim S2N_RWV_WRITEV_TH
   (["stuffer",`read X0 s`; "iov",`iov:int64`; "offs",`word offs:int32`;
     "size",`word kk:int32`; "idata",`idata:int64`; "x",`x:byte list`] @
    s2n_rwv_rstuffer @ s2n_rwv_env) k THEN
  S2N_RWV_DROP_TAC [tv1; tv2; tres;
                    `val(word(LENGTH(x:byte list)):int64) = LENGTH x`];;

let S2N_RWV_BLOB_SLICE_CALL k =
  S2N_RWV_WREG_TAC 2 THEN S2N_RWV_WREG_TAC 3 THEN
  s2n_rwv_sim S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["b",`read X0 s`; "slice",`read X1 s`; "offset",`word 0:int32`;
     "size",`word 5:int32`;
     "data",`read (memory :> bytes64(read X0 s)) s`;
     "len",`read (memory :> bytes32(word_add (read X0 s) (word 8))) s`] @
    s2n_rwv_env) k;;

let S2N_RWV_DATAPTR = prove
 (`!(odata:int64) (owc:int32) kk.
     kk <= 16384
     ==> word_add (word_add odata (word (val owc)))
          (word_sub (word_zx (word_add (word 5) (word kk):int32)) (word kk)) =
         word_add odata (word (val owc + 5))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD; WORD_ZX_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `(5 + kk) MOD 2 EXP 32 = 5 + kk` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `kk <= 16384` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (word(5 + kk)) (word kk):int64 = word 5` SUBST1_TAC
  THENL [REWRITE_TAC[GSYM WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_RWV_DATAPTR_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let ls = map (fun r -> list_mk_icomb "read" [mk_const(r,[]); s])
                 ["X1"; "X28"] in
    let th = MATCH_MP (SPECL [`odata:int64`; `owc:int32`; `kk:num`]
               S2N_RWV_DATAPTR) (ASSUME `kk <= 16384`) in
    RULE_ASSUM_TAC(fun th' ->
      if is_eq(concl th') && mem (lhand(concl th')) ls
      then REWRITE_RULE[th] th' else th'));;

let S2N_RWV_OUT_NZ = prove
 (`!(odata:int64) (osize:int32) (owc:int32) i.
     ~(odata = word 0) /\ val odata + val osize <= 2 EXP 64 /\
     val owc + i < val osize
     ==> ~(word_add odata (word (val owc + i)) = word 0)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `word_add (odata:int64) (word (val(owc:int32) + i)) = word 0` THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(val(owc:int32) + i) MOD 2 EXP 64 = val owc + i`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(odata:int64) + val(owc:int32) + i) MOD 2 EXP 64 =
                val odata + val owc + i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(odata:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  ARITH_TAC);;

let S2N_RWV_INCREMENT =
  s2n_rwv_inst S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ["n",`word 8:int32`] [ARITH_RULE `256 EXP 8 = 2 EXP 64`];;

let S2N_RWV_INC_CALL k =
  W(fun (asl,w) ->
    let s = rand w in
    let d = s2n_rwv_value (asl,w) `read X0` in
    s2n_rwv_sim S2N_RWV_INCREMENT
     (["blob",`read X0 s`;
       "data",`read (memory :> bytes64(read X0 s)) s`;
       "l",mk_comb(`read (memory :> bytelist(read (memory :> bytes64
                      (read X0 s)) s,8))`,`s:armstate`)] @
      s2n_rwv_env) k);;

let S2N_RWV_REWRITE_CALL k =
  s2n_rwv_sim S2N_STUFFER_REWRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["stuffer",`read X0 s`] @ s2n_rwv_env) k;;

let s2n_rwv_addoff st off =
  match st with
    Comb(Comb(Const("word_add",_) as f,b),Comb(Const("word",_) as wd,n))
      when is_numeral n ->
      mk_comb(mk_comb(f,b),
              mk_comb(wd,mk_small_numeral(dest_small_numeral n + off)))
  | _ -> mk_binop `word_add:int64->int64->int64` st
           (mk_comb(`word:num->int64`,mk_small_numeral off));;

let S2N_RWV_SKIP_WRITE_CALL k =
  S2N_RWV_WREG_TAC 1 THEN
  S2N_RWV_WITH_RWC_TAC
   (W(fun g ->
     let st = s2n_rwv_value g `read X0` in
     let n = s2n_rwv_value g `read W1` in
     let f off = vsubst [s2n_rwv_addoff st off,`a:int64`]
                  (if off = 36 then `read (memory :> bytes8 (a:int64)) s`
                   else `read (memory :> bytes32 (a:int64)) s`) in
     s2n_rwv_sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
      (["stuffer",`read X0 s`; "n",n; "size",f 8; "wc",f 28; "hwm",f 32;
        "fl",f 36] @ s2n_rwv_env) k));;

(* ------------------------------------------------------------------------- *)
(* 16-bit arithmetic on kk (kk <= 16384) as the code does it: sums of words  *)
(* and masks with 65535, simplified to word(n); the rewrites that resolve    *)
(* the conditions on the flags of the record algorithm.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_W16_CONV =
  let kth = ASSUME `kk <= 16384` in
  let rec conv t =
    match t with
      Comb(Comb(Const("word_and",_),Comb(Const("word",_),n)),
           Comb(Const("word",_),m)) when m = `65535` &&
           type_of t = `:int32` ->
        let bth = ARITH_RULE(mk_imp(`kk <= 16384`,
                    mk_binop `(<):num->num->bool` n `65536`)) in
        MP (SPEC n S2N_RWV_AND16W) (MP bth kth)
    | _ -> failwith "S2N_RWV_W16_CONV" in
  let step = REWRITE_CONV[S2N_RWV_ZX_WORD32; GSYM WORD_ADD;
                          ARITH_RULE `(kk + a) + b = kk + a + b`] THENC
             NUM_REDUCE_CONV in
  REPEATC(CHANGED_CONV(step THENC ONCE_DEPTH_CONV conv)) THENC step;;

let s2n_rwv_flag_lemmas asl =
  let has t = exists (fun (_,th) -> concl th = t) asl in
  let fl =
    if has `bit 2 (flg:int32)`
    then let th1 = MP (CONJUNCT1(SPEC `flg:int32` S2N_RWV_BIT2))
                      (ASSUME `bit 2 (flg:int32)`) in
         [th1; GEN `x:int32` (MP (SPECL [`x:int32`; `flg:int32`] S2N_RWV_OR4)
                                (CONJUNCT1 th1))]
    else if has `~bit 2 (flg:int32)`
    then [MP (CONJUNCT2(SPEC `flg:int32` S2N_RWV_BIT2))
             (ASSUME `~bit 2 (flg:int32)`)]
    else [] in
  let kl = if has `kk <= 16384`
           then [MATCH_MP (SPEC `kk:num` S2N_RWV_LEN17)
                   (ASSUME `kk <= 16384`)] else [] in
  let fl5 = if has `5 <= val(fs:int32)`
            then [MATCH_MP (SPEC `fs:int32` S2N_RWV_FS5)
                    (ASSUME `5 <= val(fs:int32)`)] else [] in
  fl @ kl @ fl5;;

(* Normalize the registers regs (facts read Xn s = v of the current state)   *)
(* with the flag lemmas and the 16-bit arithmetic                            *)

let S2N_RWV_NORM16B_TAC regs =
  W(fun (asl,w) ->
    let s = rand w in
    let ls = map (fun r -> list_mk_icomb "read" [mk_const(r,[]); s]) regs in
    let ths = s2n_rwv_lemmas() @ s2n_rwv_flag_lemmas asl in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && mem (lhand(concl th)) ls
      then CONV_RULE(RAND_CONV(REWRITE_CONV ths THENC
                               TRY_CONV S2N_RWV_W16_CONV)) th
      else th));;

let S2N_RWV_RAW_WRITE_CALL k =
  S2N_RWV_NORM16B_TAC ["X1"] THEN S2N_RWV_WREG_TAC 1 THEN
  S2N_RWV_WITH_RWC_TAC
   (W(fun g ->
     let n = s2n_rwv_value g `read W1` in
     s2n_rwv_sim S2N_STUFFER_RAW_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
      (["stuffer",`read X0 s`; "n",n] @ s2n_rwv_rstuffer @ s2n_rwv_env) k));;

let s2n_rwv_calls () =
  [layout "s2n_record_max_write_payload_size", S2N_RWV_PAYLOAD_CALL;
   layout "s2n_tls_record_overhead", S2N_RWV_OVERHEAD_CALL;
   layout "s2n_stuffer_init", S2N_RWV_STUFFER_INIT_CALL;
   layout "s2n_stuffer_write_uint8", S2N_RWV_WRITE_UINT8_CALL;
   layout "s2n_stuffer_write_uint16", S2N_RWV_WRITE_UINT16_CALL;
   layout "s2n_stuffer_write_bytes", S2N_RWV_WRITE_BYTES_CALL;
   layout "s2n_tls13_aead_aad_init", S2N_RWV_AAD_INIT_CALL;
   layout "s2n_stuffer_writev_bytes", S2N_RWV_WRITEV_CALL;
   layout "s2n_blob_slice", S2N_RWV_BLOB_SLICE_CALL;
   layout "s2n_increment_sequence_number", S2N_RWV_INC_CALL;
   layout "s2n_stuffer_rewrite", S2N_RWV_REWRITE_CALL;
   layout "s2n_stuffer_skip_write", S2N_RWV_SKIP_WRITE_CALL;
   layout "s2n_stuffer_raw_write", S2N_RWV_RAW_WRITE_CALL];;

let S2N_RWV_SPACE_TAC =
  SUBGOAL_THEN `5 <= val(fs:int32)` ASSUME_TAC THENL
   [S2N_RWV_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let l17 = MATCH_MP (SPEC `kk:num` S2N_RWV_LEN17) (ASSUME `kk <= 16384`) in
    let f5 = MATCH_MP (SPEC `fs:int32` S2N_RWV_FS5)
                      (ASSUME `5 <= val(fs:int32)`) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC[CARRY_WORD_SUB; l17; f5] THEN
    SUBGOAL_THEN `~(val(fs:int32) - 5 < val(word(kk + 17):int32))`
     (fun th -> REWRITE_TAC[th]) THENL [S2N_RWV_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC);;

let S2N_RWV_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `ct:byte`; `iov:int64`; `idata:int64`; `x:byte list`;
    `offs:num`; `len:num`; `cfl:int32`; `cfg:int64`; `ovr:int32`;
    `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; `ip:int64`;
    `cp:int64`; `spp:int64`; `p:int64`; `odata:int64`; `osize:int32`;
    `orc:int32`; `owc:int32`; `ohwm:int32`; `ofl:byte`; `cs:int64`;
    `ra:int64`; `c:int64`; `flg:int32`; `seqp:int64`; `seq:byte list`;
    `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`;
    `encf:int64`; `a:num`; `k:byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 4096 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mmf:int64`; `slf:int64`;
    `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let aead,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN LABEL_TAC "aead" aead THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4096):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC];;

let S2N_RWV_NULLC = `c:int64 = word(pc + data_s2n_null_cipher)`;;

let S2N_RWV_CASES_TAC =
  ASM_CASES_TAC S2N_RWV_NULLC THENL
   [(* null cipher *)
    REMOVE_THEN "aead" (K ALL_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = S2N_RWV_NULLC
      then ASSUME_TAC(MP th (ASSUME S2N_RWV_NULLC)) else NO_TAC) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `ct:byte = word 20`));
    (* AEAD *)
    REMOVE_THEN "aead" (fun th ->
      let th' = MP th (ASSUME(mk_neg S2N_RWV_NULLC)) in
      let enc,rest = CONJ_PAIR th' in
      LABEL_TAC "enc"
        (REWRITE_RULE[s2n_record_writev_encrypt_contract_gcc13_O2] enc) THEN
      STRIP_ASSUME_TAC rest) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = S2N_RWV_NULLC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `ct:byte = word 20`
      then ASSUME_TAC(MP (MATCH_MP (TAUT `(a ==> b) ==> ~b ==> ~a`) th)
                         (ASSUME(mk_neg S2N_RWV_NULLC)))
      else NO_TAC)];;

let S2N_RWV_SUBST_TAC =
  (* the parameters p and the fields of the writing side *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    (match fst(strip_comb(lhand(concl th))) with
       Const("s2n_record_writev_params_gcc13_O2",_) -> true
     | _ -> false))) THEN
  ASM_REWRITE_TAC[s2n_record_writev_params_gcc13_O2] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    (match fst(strip_comb(lhand(concl th))) with
       Const("s2n_record_writev_own_gcc13_O2",_) -> true | _ -> false))) THEN
    ASM_REWRITE_TAC[s2n_record_writev_own_gcc13_O2] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM));;

let S2N_RWV_INIT_TAC =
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
  GHOST_INTRO_TAC `x3:int64` `read X3` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read W3 s0 = word 1`
    then ASSUME_TAC(REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                                 READ_ZEROTOP_32; ASSUME `read X3 s0 = x3`] th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (W1 :> bottom_16 :> bottom_8) s0`
    then ASSUME_TAC(MATCH_MP S2N_RWV_CT
           (REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                         READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                         READ_SUBWORD; DIMINDEX_16; DIMINDEX_8;
                         ASSUME `read X1 s0 = x1`] th))
    else NO_TAC);;


(* ------------------------------------------------------------------------- *)
(* The plaintext of the protected record (the data and the content type).    *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_BYTES1 = prove
 (`!(a:int64) s. read (memory :> bytes(a,1)) s =
                 val(read (memory :> bytes8 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  SIMP_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_BOUND; MOD_LT]);;

let S2N_RWV_BYTES_SUC = prove
 (`!(a:int64) n s.
     read (memory :> bytes(a,n + 1)) s =
     read (memory :> bytes(a,n)) s +
     2 EXP (8 * n) * val(read (memory :> bytes8(word_add a (word n))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM S2N_RWV_BYTES1] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;

let S2N_RWV_PT = prove
 (`!(a:int64) n l b s.
     read (memory :> bytes(a,n)) s = num_of_bytelist l /\ LENGTH l = n /\
     read (memory :> bytes8(word_add a (word n))) s = b
     ==> read (memory :> bytelist(a,n + 1)) s = APPEND l [b]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_APPEND; LENGTH;
              S2N_RWV_BYTES_SUC; S2N_RWV_NUM_OF_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[num_of_bytelist; MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC);;
let S2N_RWV_DRAIN = prove
 (`!conn:int64 cfl:int32 orc:int32 owc:int32 pc.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     (bit 14 cfl \/ owc = orc)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 508512) /\
               read X19 s = conn /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes32 (word_add conn (word 1776))) s = orc /\
               read (memory :> bytes32 (word_add conn (word 1780))) s = owc)
          (\s. read PC s = word(pc + 508536) /\ read X19 s = conn)
          (MAYCHANGE [PC] ,, MAYCHANGE [X0; X1] ,,
           MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
              (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_RWV_EX (1--2) THEN
  ASM_CASES_TAC `bit 14 (cfl:int32)` THENL
   [S2N_PC_TAC [WORD_ZX_ZX_32_64] THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC [WORD_ZX_ZX_32_64] THEN
  ARM_STEPS_TAC S2N_RWV_EX (3--6) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  S2N_PC_TAC [WORD_SUB_REFL; VAL_WORD_0] THEN
  S2N_FINAL_TAC);;

let S2N_RWV_FLG_TAC =
  (FIRST_ASSUM(fun th -> if concl th = `bit 2 (flg:int32)` then
     STRIP_ASSUME_TAC(MP (CONJUNCT1(SPEC `flg:int32` S2N_RWV_BIT2)) th)
     else NO_TAC)) ORELSE
  (FIRST_ASSUM(fun th -> if concl th = `~bit 2 (flg:int32)` then
     STRIP_ASSUME_TAC(MP (CONJUNCT2(SPEC `flg:int32` S2N_RWV_BIT2)) th)
     else NO_TAC));;

let S2N_RWV_NOWRAP_TAC =
  MP_TAC(SPECL [`odata:int64`; `osize:int32`; `owc:int32`] S2N_RWV_NOWRAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)) THEN
    SUBGOAL_THEN `val(owc:int32) < val(osize:int32)` (fun lt ->
      ASSUME_TAC(MP (CONJUNCT1 th) lt) THEN ASSUME_TAC lt) THENL
     [S2N_RWV_ARITH_TAC; ALL_TAC]) THEN
  MP_TAC(SPECL [`odata:int64`; `osize:int32`; `owc:int32`]
               S2N_RWV_NOWRAP2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th));;

(* The room fact with the case on the cipher *)
let S2N_RWV_ROOM_TAC =
  let nc = `~(c:int64 = word(pc + data_s2n_null_cipher))`
  and nl = `c:int64 = word(pc + data_s2n_null_cipher)` in
  FIRST [
    FIRST_ASSUM(fun th -> if concl th = nc then
      RULE_ASSUM_TAC(fun th' ->
        if can (find_term is_cond) (concl th') && is_binary "<=" (concl th')
        then REWRITE_RULE[th; COND_CLAUSES] th' else th')
      else NO_TAC);
    FIRST_ASSUM(fun th -> if concl th = nl then
      RULE_ASSUM_TAC(fun th' ->
        if can (find_term is_cond) (concl th') && is_binary "<=" (concl th')
        then REWRITE_RULE[EQT_INTRO th; COND_CLAUSES] th' else th')
      else NO_TAC)];;

(* After the CSEL of the number of bytes to write: kk = MIN len mx           *)

let S2N_RWV_KK_TAC =
  S2N_RWV_NORM_REGS_TAC ["X22"] THEN
  SUBGOAL_THEN `mx < 2 EXP 16 /\ len < 2 EXP 64` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`mx <= 16384`; `offs + len <= LENGTH(x:byte list)`;
                           `LENGTH(x:byte list) < 2 EXP 32`] THEN
    ARITH_TAC;
    DISCH_THEN(fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_RWV_MIN_LEMMA th]))] THEN
  ABBREV_TAC `kk = MIN len mx` THEN
  SUBGOAL_THEN `kk <= mx /\ kk <= len /\ kk <= 16384` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN UNDISCH_TAC `mx <= 16384` THEN ARITH_TAC; ALL_TAC];;

(* At the s2n_blob_init of the record: X1 and X2 in normal form              *)

let S2N_RWV_RECORD_TAC =
  S2N_RWV_NORM_REGS_TAC ["X1"; "X2"];;

(* The 32-bit load of the low half of the 64-bit slot at sp + off            *)

let S2N_RWV_LOW32_TAC off =
  W(fun (asl,w) ->
    let s = rand w in
    let a = mk_binop `word_add:int64->int64->int64` `stackpointer:int64`
              (mk_comb(`word:num->int64`,mk_small_numeral off)) in
    let l64 = vsubst[a,`a:int64`; s,`s:armstate`]
                `read (memory :> bytes64 (a:int64)) (s:armstate)` in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l64)
                      asl) in
    let eq32 = REWRITE_RULE[th; S2N_RWV_ZX_WORD32]
                 (ISPECL [a; s] S2N_RWV_BYTES32_OF_64) in
    ASSUME_TAC eq32);;

let S2N_RWV_OUT_NZ5_TAC =
  MP_TAC(SPECL [`odata:int64`; `osize:int32`; `owc:int32`; `5`]
               S2N_RWV_OUT_NZ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_ACCEPT_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC;
      S2N_RWV_ARITH_TAC];
    ALL_TAC] THEN DISCH_TAC;;

(* The pure facts right after the case on the cipher                         *)
let S2N_RWV_PURE_TAC =
  S2N_RWV_FLG_TAC THEN
  S2N_RWV_FACTS_TAC THEN
  S2N_RWV_STACK_FACTS_TAC THEN
  S2N_RWV_ROOM_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> match t with
         Const("s2n_record_writev_payload_gcc13_O2",_) -> true | _ -> false))
         (concl th)
    then REWRITE_RULE[s2n_record_writev_payload_gcc13_O2] th else th) THEN
  S2N_RWV_NOWRAP_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `offs < LENGTH(x:byte list) ==> ~(idata:int64 = word 0)`
    then ASSUME_TAC(MATCH_MP (TAUT `(a ==> ~b) ==> ~(a /\ b)`) th)
    else NO_TAC);;

let S2N_RWV_DRAIN_OK = prove
 (`!cfl:int32 owc:int32 orc:int32.
     (bit 14 cfl \/ owc = orc) ==> ~(~bit 14 cfl /\ ~(orc = owc))`,
  MESON_TAC[]);;

let S2N_RWV_DRAIN_FACT_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `bit 14 (cfl:int32) \/ owc:int32 = orc`
    then ASSUME_TAC(MATCH_MP (SPECL [`cfl:int32`; `owc:int32`; `orc:int32`]
                                    S2N_RWV_DRAIN_OK) th)
    else NO_TAC);;

(* The call of s2n_record_max_write_payload_size on the paths that fail: the *)
(* arguments are the values in the state, whatever the case                  *)

let S2N_RWV_PAYLOAD_ERR_CALL k =
  s2n_rwv_sim
   S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["conn",`conn:int64`; "out",`read X1 s`;
     "config",`read (memory :> bytes64 (word_add conn (word 8))) s`;
     "mfl",`read (memory :> bytes16 (word_add conn (word 2064))) s`;
     "override",`read (memory :> bytes32 (word_add
        (read (memory :> bytes64 (word_add conn (word 8))) s) (word 500))) s`;
     "htype",`read (memory :> bytes32 (word_add conn (word 2028))) s`;
     "version",`word 34:byte`] @ s2n_rwv_env) k;;

let s2n_rwv_calls_err () =
  map (fun (n,f) ->
        if n = layout "s2n_record_max_write_payload_size"
        then (n,S2N_RWV_PAYLOAD_ERR_CALL) else (n,f)) (s2n_rwv_calls());;

let S2N_RWV_LENGTH_RECORD = prove
 (`!(f:byte list) kk. LENGTH f = kk + 17
     ==> LENGTH(tls_record (word 23,word 771,f)) = kk + 22`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_record; tls_vector; LENGTH; LENGTH_APPEND; LENGTH_TLS_UINT;
              tls_u16] THEN ASM_ARITH_TAC);;

let S2N_RWV_RECORD_EQ = prove
 (`!(f:byte list) kk.
     LENGTH f = kk + 17 /\ kk <= 16384
     ==> tls_record (word 23,word 771,f) =
         APPEND [word 23] (APPEND (tls_u16 (word 771))
                            (APPEND (tls_u16 (word (kk + 17):int16)) f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tls_uint 2 (LENGTH(f:byte list)) =
                tls_u16 (word (kk + 17):int16)`
  ASSUME_TAC THENL
   [REWRITE_TAC[tls_u16; VAL_WORD; DIMINDEX_16] THEN
    SUBGOAL_THEN `(kk + 17) MOD 2 EXP 16 = kk + 17` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[tls_record; tls_vector; APPEND] THEN ASM_REWRITE_TAC[]);;

let S2N_RWV_RECORD_BYTES = prove
 (`!(a:int64) (f:byte list) s kk.
     LENGTH f = kk + 17 /\ kk <= 16384 /\
     read (memory :> bytes8 a) s = word 23 /\
     read (memory :> bytelist(word_add a (word 1),2)) s = tls_u16 (word 771) /\
     read (memory :> bytelist(word_add a (word 3),2)) s =
     tls_u16 (word (kk + 17)) /\
     read (memory :> bytelist(word_add a (word 5),kk + 17)) s = f
     ==> read (memory :>
                bytelist(a,LENGTH(tls_record (word 23,word 771,f)))) s =
         tls_record (word 23,word 771,f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:byte list`; `kk:num`] S2N_RWV_RECORD_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[read_bytelist_append; LENGTH; LENGTH_TLS_U16] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; S2N_RWV_BYTES1; num_of_bytelist;
              MULT_CLAUSES; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RWV_OWC_ADD = prove
 (`!(owc:int32) n. word_add owc (word n):int32 = word(val owc + n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_RWV_OWC_ADD64 = prove
 (`!(odata:int64) (owc:int32) n.
     word_add (word_add odata (word(val owc))) (word n) =
     word_add odata (word(val owc + n))`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let S2N_RWV_ZX_WORD64 = prove
 (`!n. n < 2 EXP 32 ==> word_zx (word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_RWV_VAL_5K = prove
 (`!k. k < 2 EXP 31 ==> val(word_add (word 5) (word k):int32) = 5 + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `5 MOD 2 EXP 32 = 5 /\ k MOD 2 EXP 32 = k /\
                (5 + k) MOD 2 EXP 32 = 5 + k` (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `k < 2 EXP 31` THEN ARITH_TAC);;


let S2N_RWV_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_RWV_SUBLIST_LEN = prove
 (`!(x:byte list) offs kk. offs + kk <= LENGTH x
     ==> LENGTH(SUB_LIST(offs,kk) x) = kk`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC);;

let S2N_RWV_WRITTEN_AEAD = prove
 (`!(conn:int64) (cp:int64) (spp:int64) (odata:int64) (osize:int32) (owc:int32)
    (ohwm:int32) kk (f:byte list) (s:armstate).
     LENGTH f = kk + 17 /\ kk <= 16384 /\
     val owc + kk + 22 <= val osize /\
     read (memory :> bytes32 (word_add conn (word 1780))) s =
     word_add owc (word_add (word 5) (word_sub (word (kk + 17)) (word 0))) /\
     read (memory :> bytes32 (word_add conn (word 1784))) s =
     word (MAX (val ohwm)
            (val owc + val (word_add (word 5:int32)
                             (word_sub (word (kk + 17)) (word 0))))) /\
     read (memory :> bytes8 (word_add odata (word (val owc)))) s = word 23 /\
     read (memory :> bytelist (word_add odata (word (val owc + 1)),2)) s =
     tls_u16 (word 771) /\
     read (memory :> bytelist (word_add odata (word (val owc + 3)),2)) s =
     tls_u16 (word (17 + kk)) /\
     read (memory :> bytelist (word_add odata (word (val owc + 5)),
                               kk + 17)) s = f /\
     read (memory :> bytes64 (word_add conn (word 576))) s = cp /\
     read (memory :> bytes64 (word_add conn (word 584))) s = spp
     ==> s2n_record_writev_written_gcc13_O2 conn cp spp odata osize owc ohwm kk
           (tls_record (word 23,word 771,f))
           (word_zx (word_zx (word kk:int64):int32):int64) (read memory s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(tls_record (word 23,word 771,f)) = kk + 22`
  ASSUME_TAC THENL [MATCH_MP_TAC S2N_RWV_LENGTH_RECORD THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (word 5) (word_sub (word (kk + 17))
                                                (word 0)):int32)
                = kk + 22` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_SUB_0; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `val(word (5 + (kk + 17)):int32) = 5 + (kk + 17)`
    (fun th -> REWRITE_TAC[th] THEN ARITH_TAC) THEN
    MATCH_MP_TAC S2N_RWV_VAL_WORD32 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_record_writev_written_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_zx (word_zx (word kk:int64):int32):int64 = word kk`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RWV_ZX_WORD32] THEN MATCH_MP_TAC S2N_RWV_ZX_WORD64 THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[WORD_SUB_0; GSYM WORD_ADD; S2N_RWV_OWC_ADD] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC;
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[]] THEN
  (* the bytes of the record *)
  MP_TAC(SPECL [`word_add (odata:int64) (word (val(owc:int32)))`;
                `f:byte list`; `s:armstate`; `kk:num`]
               S2N_RWV_RECORD_BYTES) THEN
  ASM_REWRITE_TAC[S2N_RWV_OWC_ADD64] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN MATCH_MP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_RWV_RESULT_AEAD_OK_TAC =
  REWRITE_TAC[s2n_record_writev_result_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[s2n_record_writev_aad_gcc13_O2; tls_inner_plaintext; REPLICATE;
                APPEND_NIL] THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    REWRITE_TAC[s2n_record_writev_record_gcc13_O2; COND_CLAUSES] THEN
    SUBGOAL_THEN `LENGTH(SUB_LIST(offs,kk) (x:byte list)) = kk`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC S2N_RWV_SUBLIST_LEN THEN S2N_RWV_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[s2n_record_writev_aad_gcc13_O2; tls_inner_plaintext; REPLICATE;
                APPEND_NIL] THEN
    MATCH_MP_TAC S2N_RWV_WRITTEN_AEAD THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; S2N_RWV_ARITH_TAC;
           W(fun (_,w) -> print_string "UNPROVED: "; print_term w;
                          print_newline(); FAIL_TAC "unproved")];
    ALL_TAC];;

let S2N_RWV_FRAME_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32` || ty = `:int16`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs) THEN
  S2N_MONOTONE_MAYCHANGE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths that fail: the result predicate with the failed     *)
(* outcome, then the frame.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_ERR_RESULT_TAC =
  REWRITE_TAC[s2n_record_writev_result_gcc13_O2;
              s2n_record_writev_failed_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[];;

(* After ENSURES_FINAL_STATE_TAC: the result (rtac, which must leave the     *)
(* frame, if it leaves any goal) and the frame                               *)

let S2N_RWV_END_TAC rtac =
  ENSURES_FINAL_STATE_TAC THEN rtac THEN
  W(fun (asl,w) ->
    if maychange_term w then S2N_RWV_FRAME_TAC
    else if is_conj w && maychange_term(rand w)
    then CONJ_TAC THENL [ALL_TAC; S2N_RWV_FRAME_TAC]
    else ALL_TAC);;

let S2N_RWV_RESULT_E5_TAC =
  REWRITE_TAC[s2n_record_writev_result_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    REWRITE_TAC[s2n_record_writev_failed_gcc13_O2;
                GSYM READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The call of the encrypt function of an AEAD cipher through its contract   *)
(* (labelled enc).                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_ENC_PREP_TAC key =
  (* the AEAD context in the normal form of the address (key: the offset of
     the session key in the parameters p) *)
  W(fun (asl,w) ->
    let s = rand w in
    let l = vsubst [s,`s:armstate`]
      (parse_term ("read (memory :> bytes64 (word_add (word_add p (word " ^
                   string_of_int key ^ ")) (word 8))) (s:armstate)")) in
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV
                     NORMALIZE_RELATIVE_ADDRESS_CONV) th)
      else NO_TAC)) THEN
  (* the size of the blob en, 16-bit arithmetic on kk *)
  W(fun (asl,w) ->
    let s = rand w in
    let l = vsubst [s,`s:armstate`]
      `read (memory :> bytes32 (word_add stackpointer (word 4064)))
            (s:armstate)` in
    let ths = s2n_rwv_lemmas() @ s2n_rwv_flag_lemmas asl in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then CONV_RULE(RAND_CONV(REWRITE_CONV ths THENC
                               TRY_CONV S2N_RWV_W16_CONV)) th
      else th)) THEN
  (* the plaintext as bytes: the data and the content type *)
  W(fun (asl,w) ->
    let s = rand w in
    let a = `word_add odata (word (val(owc:int32) + 5)):int64` in
    let th = SPECL [a; `kk:num`; `SUB_LIST(offs,kk) (x:byte list)`;
                    `ct:byte`; s] S2N_RWV_PT in
    let ants = lhand(concl th) in
    SUBGOAL_THEN ants (fun ath -> ASSUME_TAC(MP th ath)) THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_ACCEPT_TAC;
        REWRITE_TAC[LENGTH_SUB_LIST; SUB_0] THEN
        UNDISCH_TAC `offs + len <= LENGTH(x:byte list)` THEN
        UNDISCH_TAC `kk <= len` THEN ARITH_TAC;
        SUBGOAL_THEN `word_add (word_add (odata:int64)
                         (word (val(owc:int32) + 5))) (word kk) =
                      word_add odata (word (val owc + 5 + kk))`
        (fun e -> REWRITE_TAC[e]) THENL
         [CONV_TAC WORD_RULE; FIRST_ASSUM MATCH_ACCEPT_TAC]];
      ALL_TAC]);;

let S2N_RWV_VAL_KK17 = prove
 (`!kk. kk <= 16384 ==> val(word(kk + 17):int32) = kk + 17`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `kk <= 16384` THEN ARITH_TAC);;

let S2N_RWV_ENC_SIDE_TAC =
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
         NONOVERLAPPING_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ARITH_TAC;
         S2N_RWV_ARITH_TAC;
         W(fun (_,w) ->
           print_string "S2N_RWV_ENC_SIDE_TAC: unproved condition:\n";
           print_term w; print_newline();
           FAIL_TAC "S2N_RWV_ENC_SIDE_TAC")];;

let s2n_rwv_nonce =
  list_mk_comb(`tls_record_nonce`,
    [s2n_rwv_ivlist; mk_comb(`tls_num`,s2n_rwv_qlist)]);;

let S2N_RWV_ENCRYPT_TAC =
  W(fun (asl,w) ->
    let k = s2n_rwv_state_num w + 1 in
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let ilist =
      [mk_comb(`read X0`,s); s2n_rwv_sp 3832; s2n_rwv_sp 3856;
       s2n_rwv_sp 4056; `actx:int64`; s2n_rwv_sp 3816; s2n_rwv_sp 3800;
       `word 5:int32`; `word_add odata (word(val(owc:int32) + 5)):int64`;
       `word(kk + 17):int32`; `a:num`; `k:byte list`; s2n_rwv_nonce;
       `CONS (word 23:byte) (APPEND (tls_u16 (word 771:int16))
                                    (tls_u16 (word(kk + 17):int16)))`;
       `APPEND (SUB_LIST(offs,kk) (x:byte list)) [ct:byte]`; `m:num`;
       mk_comb(`read X30`,s); mk_comb(`read SP`,s)] in
    let vk = MATCH_MP S2N_RWV_VAL_KK17 (ASSUME `kk <= 16384`) in
    REMOVE_THEN "enc" (fun th ->
      MP_TAC(REWRITE_RULE[vk; ARITH_RULE `(kk + 17) - 16 = kk + 1`]
               (CONV_RULE S2N_RWV_REDUCE_CONV (SPECL ilist th))) THEN
      ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                      MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                      MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                      MODIFIABLE_UPPER_SIMD_REGS; fst S2N_RWV_EX] THEN
      REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      ANTS_TAC THENL [S2N_RWV_ENC_SIDE_TAC; ALL_TAC] THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
      ASM_REWRITE_TAC[] THEN
      ARM_BIGSTEP_TAC S2N_RWV_EX ("s"^string_of_int k)));;

(* The statement of a tail lemma from the goal ensures arm P Q C: the facts  *)
(* as a conjunction (parsed in the context of the goal), the post of the     *)
(* goal with the registers preserved, the frame of the goal, with the term   *)
(* seqp replaced by sq.                                                      *)

let s2n_rwv_regs_post_strs =
  ["read SP s = word_add stackpointer (word 4096)";
   "read X30 s = returnaddress"; "read X29 s = x29_init";
   "read X19 s = x19_init"; "read X20 s = x20_init"; "read X21 s = x21_init";
   "read X22 s = x22_init"; "read X23 s = x23_init"; "read X24 s = x24_init";
   "read X25 s = x25_init"; "read X26 s = x26_init"; "read X27 s = x27_init";
   "read X28 s = x28_init"];;

let s2n_rwv_tail_ghosts =
  map (fun n -> mk_var(n,`:int64`))
   ["x19_init"; "x20_init"; "x21_init"; "x22_init"; "x23_init"; "x24_init";
    "x25_init"; "x26_init"; "x27_init"; "x28_init"; "x29_init"];;

let s2n_rwv_tail_stmt w pre_strs ante ghosts sqterm =
  let sv = `s:armstate` in
  let extra = parse_term(String.concat " ,, " (map (fun r ->
    "MAYCHANGE [" ^ r ^ "]")
    ["SP"; "X30"; "X29"; "X19"; "X20"; "X21"; "X22"; "X23"; "X24"; "X25";
     "X26"; "X27"; "X28"])) in
  let seq_arm =
    `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
          (armstate->armstate->bool)` in
  let c = mk_binop seq_arm (vsubst[sqterm,`seqp:int64`] (rand w)) extra in
  let q = vsubst[sqterm,`seqp:int64`] (rand(rator w)) in
  let pre = mk_abs(sv,list_mk_conj(map parse_term pre_strs)) in
  let qv,qb = dest_abs q in
  let rg = list_mk_conj(map parse_term s2n_rwv_regs_post_strs) in
  let rg' = vsubst[qv,sv] rg in
  let post = mk_abs(qv,mk_conj(qb,rg')) in
  let ens = list_mk_icomb "ensures" [`arm`; pre; post; c] in
  list_mk_forall(ghosts,
                 if ante = [] then ens else mk_imp(list_mk_conj ante,ens));;

let s2n_rwv_tail_names =
  ["tailAs"; "tailAc"; "tailNs"; "tailNc"; "tailNsc"; "tailNcc"];;

(* The other tail lemmas are not needed for the proof of one of them         *)

let S2N_RWV_DROP_TAILS =
  MAP_EVERY (fun n -> TRY(REMOVE_THEN n (K ALL_TAC))) s2n_rwv_tail_names;;

let S2N_RWV_TAIL_TAC name pre_strs ante ghosts sqterm tac =
  W(fun (asl,w) ->
    let stmt = s2n_rwv_tail_stmt w pre_strs ante ghosts sqterm in
    SUBGOAL_THEN stmt (LABEL_TAC name) THENL
     [S2N_RWV_DROP_TAILS THEN tac; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the state at the label 7c224 for the tail lemmas of both     *)
(* kinds of cipher and both modes: sq, iv and key are the offsets of the     *)
(* sequence number, the implicit IV and the session key of the writing side  *)
(* in the crypto parameters at p (client: 936, 904, 8; server: 944, 920, 24);*)
(* flag is the word at sp + 156 (ct = 20); ncl and nsv the client and server *)
(* pointers of the connection now; scl and ssv those saved at sp + 168 and   *)
(* sp + 136.                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_rwv_t2_mem w a v =
  "read (memory :> bytes" ^ w ^ " (" ^ a ^ ")) s = " ^ v;;

let s2n_rwv_t2_x27 = "word_zx (word_zx (ct:byte):int32):int64";;

let s2n_rwv_t2_regs x27 =
  ["aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc";
   "read PC s = word(pc + 508452)";
   "read SP s = word_add stackpointer (word 3568)";
   "read X29 s = word_add stackpointer (word 3568)";
   "read X30 s = returnaddress";
   "read X19 s = conn"; "read X20 s = word len"; "read X24 s = cs";
   "read X27 s = " ^ x27;
   "read X1 s = ra";
   "read X21 s = x21_init"; "read X22 s = x22_init";
   "read X23 s = x23_init"; "read X25 s = x25_init";
   "read X26 s = x26_init"; "read X28 s = x28_init"];;

let s2n_rwv_t2_stack sq iv key flag scl ssv =
  let m a v = s2n_rwv_t2_mem "64"
    ("word_add stackpointer (word " ^ string_of_int a ^ ")") v in
  [m 3568 "x29_init"; m 3576 "returnaddress"; m 3584 "x19_init";
   m 3592 "x20_init"; m 3616 "x23_init"; m 3624 "x24_init";
   m 3632 "x25_init"; m 3640 "x26_init"; m 3648 "x27_init";
   m 3656 "x28_init";
   m 3664 ("word_add p (word " ^ string_of_int sq ^ ")");
   m 3672 "iov";
   s2n_rwv_t2_mem "32" "word_add stackpointer (word 3680)" "word 1";
   m 3688 "word offs";
   m 3704 ssv;
   m 3712 ("word_add p (word " ^ string_of_int key ^ ")");
   s2n_rwv_t2_mem "32" "word_add stackpointer (word 3724)" flag;
   m 3728 ("word_add p (word " ^ string_of_int iv ^ ")");
   m 3736 scl;
   m 3816 "word 0"; m 3824 "word 0"; m 3832 "word 0"; m 3840 "word 0";
   m 3848 "word 0"];;

let s2n_rwv_t2_conn mode ncl nsv =
  let cf w off v = s2n_rwv_t2_mem w
    ("word_add conn (word " ^ string_of_int off ^ ")") v in
  [s2n_rwv_t2_mem "64" "iov" "idata";
   s2n_rwv_t2_mem "64" "word_add iov (word 8)" "word(LENGTH (x:byte list))";
   "read (memory :> bytelist(idata,LENGTH x)) s = x";
   s2n_rwv_t2_mem "32" "conn" "cfl";
   cf "64" 8 "cfg";
   "~(cfg = word 0) ==> " ^
   s2n_rwv_t2_mem "32" "word_add cfg (word 500)" "ovr";
   cf "16" 2064 "mfl"; cf "32" 2028 "htype"; cf "32" 92 mode;
   cf "8" 162 "spv"; cf "8" 163 "word 34"; cf "64" 168 "ip";
   cf "64" 576 ncl; cf "64" 584 nsv; cf "64" 1752 "odata";
   cf "32" 1760 "osize"; cf "32" 1776 "orc"; cf "32" 1780 "owc";
   cf "32" 1784 "ohwm"; cf "8" 1788 "ofl";
   s2n_rwv_t2_mem "64" "p" "cs";
   s2n_rwv_t2_mem "64" "word_add cs (word 48)" "ra";
   s2n_rwv_t2_mem "64" "ra" "c";
   s2n_rwv_t2_mem "32" "word_add ra (word 8)" "word 0";
   s2n_rwv_t2_mem "32" "word_add ra (word 12)" "flg"];;

let s2n_rwv_t2_env =
  [s2n_rwv_t2_mem "64" "word(pc + 1048336)" "word(pc + 1017784)";
   s2n_rwv_t2_mem "32" "word(pc + 1017784)" "word 0";
   s2n_rwv_t2_mem "64" "word_add (word(pc + 1017784)) (word 16)"
     "word(pc + 230320)";
   s2n_rwv_t2_mem "64" "word(pc + 1048344)" "word(pc + 1221748)";
   s2n_rwv_t2_mem "8" "word(pc + 1221748)" "word 0";
   s2n_rwv_t2_mem "64" "word(pc + 1047856)" "tga";
   s2n_rwv_t2_mem "64" "word(pc + 1047848)" "mmf";
   s2n_rwv_t2_mem "64" "word(pc + 1046728)" "slf";
   s2n_rwv_t2_mem "8" "word(pc + 1147304)" "word 0";
   "read (memory :> bytes(ea,el)) s = ev";
   "read (memory :> bytes(ka,kl)) s = m"];;

let s2n_rwv_t2_seq sq =
  "read (memory :> bytelist(word_add p (word " ^ string_of_int sq ^
  "),8)) s = seq";;

let s2n_rwv_t2_cipher_a sq iv key =
  [s2n_rwv_t2_seq sq;
   s2n_rwv_t2_mem "32" "c" "word 2";
   s2n_rwv_t2_mem "8" "word_add c (word 8)" "word 12";
   s2n_rwv_t2_mem "8" "word_add c (word 9)" "word 0";
   s2n_rwv_t2_mem "8" "word_add c (word 10)" "word 16";
   s2n_rwv_t2_mem "64" "word_add c (word 24)" "encf";
   "read (memory :> bytelist(word_add p (word " ^ string_of_int iv ^
   "),12)) s = ivb";
   s2n_rwv_t2_mem "64"
     ("word_add (word_add p (word " ^ string_of_int key ^ ")) (word 8)")
     "actx"];;

let s2n_rwv_t2_cipher_n sq = [s2n_rwv_t2_seq sq];;

(* AEAD: not CCS; the writing side p is spp (server) or cp (client)          *)

let s2n_rwv_t2_a_srv =
  let sq,iv,key = 944,920,24 in
  s2n_rwv_t2_regs s2n_rwv_t2_x27 @
  s2n_rwv_t2_stack sq iv key "word 0" "cp" "p" @
  s2n_rwv_t2_conn "mode" "cp" "p" @ s2n_rwv_t2_env @
  s2n_rwv_t2_cipher_a sq iv key;;

let s2n_rwv_t2_a_cli =
  let sq,iv,key = 936,904,8 in
  s2n_rwv_t2_regs s2n_rwv_t2_x27 @
  s2n_rwv_t2_stack sq iv key "word 0" "p" "spp" @
  s2n_rwv_t2_conn "mode" "p" "spp" @ s2n_rwv_t2_env @
  s2n_rwv_t2_cipher_a sq iv key;;

(* null cipher, ct not 20 and not 23: the pointers client and server are     *)
(* those of the connection                                                   *)

let s2n_rwv_t2_n_srv_nc =
  let sq = 944 in
  s2n_rwv_t2_regs s2n_rwv_t2_x27 @
  s2n_rwv_t2_stack sq 920 24 "word 0" "cp" "p" @
  s2n_rwv_t2_conn "mode" "cp" "p" @ s2n_rwv_t2_env @
  s2n_rwv_t2_cipher_n sq;;

let s2n_rwv_t2_n_cli_nc =
  let sq = 936 in
  s2n_rwv_t2_regs s2n_rwv_t2_x27 @
  s2n_rwv_t2_stack sq 904 8 "word 0" "p" "spp" @
  s2n_rwv_t2_conn "mode" "p" "spp" @ s2n_rwv_t2_env @
  s2n_rwv_t2_cipher_n sq;;

(* null cipher, ct = 20: the pointers are those of the initial parameters    *)
(* p = ip and cp, spp are saved at sp + 168 and sp + 136                     *)

let s2n_rwv_t2_n_srv_ccs =
  let sq = 944 in
  s2n_rwv_t2_regs "word 20" @
  s2n_rwv_t2_stack sq 920 24 "word 1" "cp" "spp" @
  s2n_rwv_t2_conn "mode" "p" "p" @ s2n_rwv_t2_env @
  s2n_rwv_t2_cipher_n sq;;

let s2n_rwv_t2_n_cli_ccs =
  let sq = 936 in
  s2n_rwv_t2_regs "word 20" @
  s2n_rwv_t2_stack sq 904 8 "word 1" "cp" "spp" @
  s2n_rwv_t2_conn "mode" "p" "p" @ s2n_rwv_t2_env @
  s2n_rwv_t2_cipher_n sq;;

(* ------------------------------------------------------------------------- *)
(* The record version of a plaintext record (TLS 1.3, actual version 34,     *)
(* unknown protocol version 0): from the comparisons of the server protocol  *)
(* version and of the content type to the computation of legacy_record_      *)
(* version, 0x0301 for a handshake record while the server version is still  *)
(* unknown, 0x0303 otherwise.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_ZX8_EQ0 =
  MP (SPECL [`x:byte`; `0`] S2N_RWV_ZX8_EQ) (ARITH_RULE `0 < 256`);;

let S2N_RWV_IF_AND = prove
 (`!a b. (if a then b else F) <=> a /\ b`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `a:bool` THEN REWRITE_TAC[]);;

let S2N_RWV_VERS_PC_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    CONV_TAC(LAND_CONV(RAND_CONV S2N_RWV_ZX_CONV)) THEN
    REWRITE_TAC[VAL_EQ_0; WORD_SUB_0; WORD_SUB_EQ_0; S2N_RWV_CT_EQ;
                S2N_RWV_ZX8_EQ0; S2N_RWV_IF_AND] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_RWV_VERSION = prove
 (`!(ct:byte) (spv:byte) pc.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 508780) /\
               read X2 s = word_zx (word_zx spv:int32):int64 /\
               read X1 s = word 0 /\
               read X0 s = word 34 /\
               read X27 s = word_zx (word_zx ct:int32):int64)
          (\s. read PC s = word(pc + 508852) /\
               read X26 s =
               word_zx (s2n_record_writev_version_gcc13_O2 spv ct))
          (MAYCHANGE [PC] ,, MAYCHANGE [X0; X1; X2; X26] ,,
           MAYCHANGE [NF; ZF; CF; VF] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_RWV_EX (1--3) THEN
  ASM_CASES_TAC `spv:byte = word 0 /\ ct:byte = word 22` THENL
   [S2N_RWV_VERS_PC_TAC THEN
    ARM_STEPS_TAC S2N_RWV_EX (4--23) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[s2n_record_writev_version_gcc13_O2] THEN
    CONV_TAC WORD_REDUCE_CONV;
    S2N_RWV_VERS_PC_TAC THEN
    ARM_STEPS_TAC S2N_RWV_EX (4--18) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[s2n_record_writev_version_gcc13_O2] THEN
    CONV_TAC WORD_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The null cipher: the call of the encrypt function                         *)
(* s2n_stream_cipher_null_endecrypt through the pointer of the cipher (in    *)
(* place: the blobs in and out are the same), the drivers that know it, and  *)
(* the pointer to the five bytes after the header being not NULL.            *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_NULL_ENC_CALL k =
  s2n_rwv_sim
   S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (["key",`read X0 s`; "inb",`read X1 s`; "outb",`read X2 s`;
     "idata",`read (memory :> bytes64(read X1 s)) s`;
     "isize",`read (memory :> bytes32(word_add (read X1 s) (word 8))) s`;
     "odata",`read (memory :> bytes64(read X2 s)) s`;
     "osize",`read (memory :> bytes32(word_add (read X2 s) (word 8))) s`;
     "x",`read (memory :> bytes(read (memory :> bytes64(read X1 s)) s,
            val(read (memory :> bytes32
                   (word_add (read X1 s) (word 8))) s))) s`]
    @ s2n_rwv_env) k;;

let s2n_rwv_calls_n () =
  s2n_rwv_calls() @
  [layout "s2n_stream_cipher_null_endecrypt", S2N_RWV_NULL_ENC_CALL];;

let s2n_rwv_calls_ne () =
  s2n_rwv_calls_err() @
  [layout "s2n_stream_cipher_null_endecrypt", S2N_RWV_NULL_ENC_CALL];;

let s2n_rwv_drn stops =
  S2N_RWV_DRIVE_TAC (s2n_rwv_lemmas()) (s2n_rwv_calls_n()) stops;;

let s2n_rwv_dren stops =
  S2N_RWV_DRIVE_TAC (s2n_rwv_lemmas()) (s2n_rwv_calls_ne()) stops;;

(* The pointer after the header of the record is not NULL (no wrap of the    *)
(* address of the five bytes after the write cursor)                         *)

let S2N_RWV_OUT_NZ_B = prove
 (`!(odata:int64) (owc:int32) i.
     ~(odata = word 0) /\ val odata + val owc + i < 2 EXP 64
     ==> ~(word_add odata (word (val owc + i)) = word 0)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `word_add (odata:int64) (word (val(owc:int32) + i)) = word 0` THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(val(owc:int32) + i) MOD 2 EXP 64 = val owc + i`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(odata:int64) + val(owc:int32) + i) MOD 2 EXP 64 =
                val odata + val owc + i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(odata:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  ARITH_TAC);;

let S2N_RWV_OUT_NZ5B_TAC =
  MP_TAC(SPECL [`odata:int64`; `owc:int32`; `5`] S2N_RWV_OUT_NZ_B) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN DISCH_TAC;;

(* The record of a null cipher: tls_record (ct,v,d) for the data d of kk     *)
(* bytes, from the bytes of the header and of the data in out                *)

let S2N_RWV_LENGTH_RECORD_N = prove
 (`!(ct:byte) (v:int16) (d:byte list) kk. LENGTH d = kk
     ==> LENGTH(tls_record (ct,v,d)) = kk + 5`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_record; tls_vector; LENGTH; LENGTH_APPEND; LENGTH_TLS_UINT;
              tls_u16] THEN ASM_ARITH_TAC);;

let S2N_RWV_RECORD_EQ_N = prove
 (`!(ct:byte) (v:int16) (d:byte list) kk.
     LENGTH d = kk /\ kk <= 16384
     ==> tls_record (ct,v,d) =
         APPEND [ct] (APPEND (tls_u16 v)
                       (APPEND (tls_u16 (word kk:int16)) d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tls_uint 2 (LENGTH(d:byte list)) = tls_u16 (word kk:int16)`
  ASSUME_TAC THENL
   [REWRITE_TAC[tls_u16; VAL_WORD; DIMINDEX_16] THEN
    SUBGOAL_THEN `kk MOD 2 EXP 16 = kk` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[tls_record; tls_vector; APPEND] THEN ASM_REWRITE_TAC[]);;

let S2N_RWV_RECORD_BYTES_N = prove
 (`!(a:int64) (ct:byte) (v:int16) (d:byte list) s kk.
     LENGTH d = kk /\ kk <= 16384 /\
     read (memory :> bytes8 a) s = ct /\
     read (memory :> bytelist(word_add a (word 1),2)) s = tls_u16 v /\
     read (memory :> bytelist(word_add a (word 3),2)) s = tls_u16 (word kk) /\
     read (memory :> bytelist(word_add a (word 5),kk)) s = d
     ==> read (memory :> bytelist(a,LENGTH(tls_record (ct,v,d)))) s =
         tls_record (ct,v,d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ct:byte`; `v:int16`; `d:byte list`; `kk:num`]
               S2N_RWV_RECORD_EQ_N) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[read_bytelist_append; LENGTH; LENGTH_TLS_U16] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; S2N_RWV_BYTES1; num_of_bytelist;
              MULT_CLAUSES; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The end of the null cipher paths: the record of kk bytes is written       *)
(* (header: content type, version, length; then the data) and the cursors of *)
(* out are advanced.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_SUBWORD_ZX16 = prove
 (`!v:int16. word_subword (word_zx v:int32) (0,16):int16 = v`,
  CONV_TAC WORD_BLAST);;

let S2N_RWV_BYTES_BYTELIST_D = prove
 (`!(a:int64) n (d:byte list) s.
     LENGTH d = n /\ read (memory :> bytes(a,n)) s = num_of_bytelist d
     ==> read (memory :> bytelist(a,n)) s = d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  MESON_TAC[]);;

let S2N_RWV_WRITTEN_NULL = prove
 (`!(conn:int64) (cp:int64) (spp:int64) (odata:int64) (osize:int32)
    (owc:int32) (ohwm:int32) kk (ct:byte) (ver:int16) (d:byte list)
    (s:armstate).
     LENGTH d = kk /\ kk <= 16384 /\
     val owc + kk + 5 <= val osize /\
     read (memory :> bytes32 (word_add conn (word 1780))) s =
     word_add owc (word_add (word 5) (word_sub (word kk) (word 0))) /\
     read (memory :> bytes32 (word_add conn (word 1784))) s =
     word (MAX (val ohwm)
            (val owc + val (word_add (word 5:int32)
                             (word_sub (word kk) (word 0))))) /\
     read (memory :> bytes8 (word_add odata (word (val owc)))) s = ct /\
     read (memory :> bytelist (word_add odata (word (val owc + 1)),2)) s =
     tls_u16 (word_subword (word_zx ver:int32) (0,16)) /\
     read (memory :> bytelist (word_add odata (word (val owc + 3)),2)) s =
     tls_u16 (word_subword (word_and (word kk:int32) (word 65535)) (0,16)) /\
     read (memory :> bytes (word_add odata (word (val owc + 5)),kk)) s =
     num_of_bytelist d /\
     read (memory :> bytes64 (word_add conn (word 576))) s = cp /\
     read (memory :> bytes64 (word_add conn (word 584))) s = spp
     ==> s2n_record_writev_written_gcc13_O2 conn cp spp odata osize owc ohwm kk
           (tls_record (ct,ver,d))
           (word_zx (word_zx (word kk:int64):int32):int64) (read memory s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(tls_record (ct,ver,d)) = kk + 5` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RWV_LENGTH_RECORD_N THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (word 5) (word_sub (word kk) (word 0)):int32)
                = kk + 5` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_SUB_0; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `val(word (5 + kk):int32) = 5 + kk`
    (fun th -> REWRITE_TAC[th] THEN ARITH_TAC) THEN
    MATCH_MP_TAC S2N_RWV_VAL_WORD32 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_record_writev_written_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_zx (word_zx (word kk:int64):int32):int64 = word kk`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RWV_ZX_WORD32] THEN MATCH_MP_TAC S2N_RWV_ZX_WORD64 THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[WORD_SUB_0; GSYM WORD_ADD; S2N_RWV_OWC_ADD] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC;
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[]] THEN
  (* the bytes of the record *)
  MP_TAC(SPECL [`word_add (odata:int64) (word (val(owc:int32)))`; `ct:byte`;
                `ver:int16`; `d:byte list`; `s:armstate`; `kk:num`]
               S2N_RWV_RECORD_BYTES_N) THEN
  ASM_REWRITE_TAC[S2N_RWV_OWC_ADD64] THEN
  SUBGOAL_THEN `word_subword (word_and (word kk:int32) (word 65535)) (0,16) =
                (word kk:int16)` ASSUME_TAC THENL
   [SUBGOAL_THEN `kk < 65536` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_RWV_AND16W; S2N_RWV_SUBWORD16];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytelist (word_add (odata:int64)
                   (word (val(owc:int32) + 5)),kk)) (s:armstate) = d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RWV_BYTES_BYTELIST_D THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[S2N_RWV_SUBWORD_ZX16; GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[]);;

let S2N_RWV_RESULT_NULL_OK_TAC =
  REWRITE_TAC[s2n_record_writev_result_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_record_writev_record_gcc13_O2; COND_CLAUSES] THEN
    SUBGOAL_THEN `LENGTH(SUB_LIST(offs,kk) (x:byte list)) = kk`
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_RWV_SUBLIST_LEN THEN S2N_RWV_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_RWV_WRITTEN_NULL THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; S2N_RWV_ARITH_TAC;
           W(fun (_,w) -> print_string "UNPROVED: "; print_term w;
                          print_newline(); FAIL_TAC "unproved")];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The tail lemmas of the AEAD ciphers: the state at the label 7c224, the    *)
(* offsets sq, iv and key of the sequence number, the implicit IV and the    *)
(* session key in the parameters p; eq is the equation (spp = p for the      *)
(* server, cp = p for the client) used to substitute the writing side.       *)
(* ------------------------------------------------------------------------- *)

let s2n_rwv_dr stops =
  S2N_RWV_DRIVE_TAC (s2n_rwv_lemmas()) (s2n_rwv_calls()) stops;;

let s2n_rwv_dre stops =
  S2N_RWV_DRIVE_TAC (s2n_rwv_lemmas()) (s2n_rwv_calls_err()) stops;;

let S2N_RWV_DRAIN_CALL =
  LABEL_TAC "drain" S2N_RWV_DRAIN THEN
  W(fun (asl,w) ->
    let k = s2n_rwv_state_num w + 1 in
    S2N_CALL_TAC "drain" S2N_RWV_EX
     [`conn:int64`; `cfl:int32`; `orc:int32`; `owc:int32`; `pc:num`] k);;

let S2N_RWV_CFG_FACTS_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(cfg:int64 = word 0)` &&
    can (find_term (fun t -> match t with
                      Const("nonoverlapping",_) -> true | _ -> false))
        (rand(concl th)))) THEN
  ASM_REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(cfg:int64 = word 0)`
    then MP th (ASSUME `~(cfg:int64 = word 0)`) else th);;

let S2N_RWV_ERR_END = S2N_RWV_END_TAC S2N_RWV_ERR_RESULT_TAC;;

let S2N_RWV_OFF n = 508256 + n;;

let S2N_RWV_TAIL_A_TAC (sq,iv,key) eq =
  let wd n = mk_comb(`word:num->int64`,mk_small_numeral n) in
  let seqp = mk_comb(mk_comb(`word_add:int64->int64->int64`,`p:int64`),
                     wd sq)
  and ivp = mk_comb(mk_comb(`word_add:int64->int64->int64`,`p:int64`),
                    wd iv) in
  let drn n = s2n_rwv_dr [n] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = eq)) THEN
  REWRITE_TAC[s2n_record_writev_payload_gcc13_O2] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* the record stuffer needs draining *)
  (ASM_CASES_TAC `bit 14 (cfl:int32) \/ owc:int32 = orc` THENL
    [ALL_TAC;
     POP_ASSUM MP_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
     ASSUME_TAC(GSYM(ASSUME `~(owc:int32 = orc)`)) THEN
     s2n_rwv_dr [] THEN
     S2N_RWV_ERR_END]) THEN
  S2N_RWV_DRAIN_FACT_TAC THEN
  (* no configuration *)
  (ASM_CASES_TAC `cfg:int64 = word 0` THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
       concl th = `cfg:int64 = word 0`)) THEN
     drn 508512 THEN S2N_RWV_DRAIN_CALL THEN s2n_rwv_dre [] THEN
     S2N_RWV_ERR_END;
     ALL_TAC]) THEN
  S2N_RWV_CFG_FACTS_TAC THEN
  drn 508512 THEN S2N_RWV_DRAIN_CALL THEN
  (* the largest payload *)
  drn 508548 THEN
  (ASM_CASES_TAC `mfl:int16 = word 0` THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
       concl th = `mfl:int16 = word 0`)) THEN
     s2n_rwv_dre [] THEN S2N_RWV_ERR_END;
     ALL_TAC]) THEN
  (ASM_CASES_TAC `~(ovr:int32 = word 0) /\
                  val ovr <= s2n_record_max_write_extra_gcc13_O2 htype
                               (word 34)` THENL
    [s2n_rwv_dre [] THEN S2N_RWV_ERR_END; ALL_TAC]) THEN
  drn 508560 THEN drn (S2N_RWV_OFF 0x14c) THEN
  S2N_RWV_KK_TAC THEN drn (S2N_RWV_OFF 0x1c8) THEN
  S2N_RWV_RECORD_TAC THEN drn 509660 THEN
  S2N_RWV_DIGITS_TAC seqp ivp THEN drn 509664 THEN drn 508860 THEN
  drn 508932 THEN drn (S2N_RWV_OFF 0xb50) THEN drn (S2N_RWV_OFF 0xb7c) THEN
  S2N_RWV_NONCE_TAC THEN S2N_RWV_CLEAN_TAC seqp ivp THEN
  drn (S2N_RWV_OFF 0xbc4) THEN drn (S2N_RWV_OFF 0xbc4 + 4) THEN
  S2N_RWV_LOW32_TAC 3688 THEN
  drn (S2N_RWV_OFF 0x2e0) THEN drn (S2N_RWV_OFF 0x2e0 + 4) THEN
  drn (S2N_RWV_OFF 0x3a4) THEN
  (* the sequence number overflows *)
  (ASM_CASES_TAC `tls_num [q_0;q_1;q_2;q_3;q_4;q_5;q_6;q_7] + 1 < 2 EXP 64`
   THENL [ALL_TAC; s2n_rwv_dr [] THEN S2N_RWV_ERR_END]) THEN
  drn (S2N_RWV_OFF 0x3a4 + 4) THEN drn (S2N_RWV_OFF 0x3cc) THEN
  drn (S2N_RWV_OFF 0x440) THEN S2N_RWV_OUT_NZ5_TAC THEN
  drn (S2N_RWV_OFF 0xbec) THEN
  (* the encryption *)
  S2N_RWV_ENC_PREP_TAC key THEN
  W(fun (asl,w) ->
    let k = s2n_rwv_state_num w + 1 in ARM_STEPS_TAC S2N_RWV_EX [k]) THEN
  S2N_RWV_ENCRYPT_TAC THENL
   [s2n_rwv_dr [] THEN S2N_RWV_END_TAC S2N_RWV_RESULT_AEAD_OK_TAC;
    s2n_rwv_dr [] THEN S2N_RWV_END_TAC S2N_RWV_RESULT_E5_TAC];;

(* ------------------------------------------------------------------------- *)
(* The tail lemmas of the null cipher (plaintext records): the same state at *)
(* the label 7c224 with the offset sq of the sequence number of the writing  *)
(* side in the parameters p; eq is the equation (spp = p for the server, cp  *)
(* = p for the client, ip = p for change_cipher_spec), ccs tells whether the *)
(* content type is change_cipher_spec (ct = word 20, substituted).           *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_ZX20 = prove
 (`word_zx (word_zx (word 20:byte):int32):int64 = word 20`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_RWV_VERS_CALL cterm ccs =
  (if ccs then ASSUME_TAC S2N_RWV_ZX20 else ALL_TAC) THEN
  LABEL_TAC "vers" S2N_RWV_VERSION THEN
  W(fun (asl,w) ->
    let k = s2n_rwv_state_num w + 1 in
    S2N_CALL_TAC "vers" S2N_RWV_EX [cterm; `spv:byte`; `pc:num`] k);;

let S2N_RWV_TAIL_N_TAC sq eq ccs fin =
  let cterm = if ccs then `word 20:byte` else `ct:byte` in
  let drn n = s2n_rwv_drn [n] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = eq)) THEN
  (if ccs then FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
                 concl th = `ct:byte = word 20`))
   else ALL_TAC) THEN
  REWRITE_TAC[s2n_record_writev_payload_gcc13_O2] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* the record stuffer needs draining *)
  (ASM_CASES_TAC `bit 14 (cfl:int32) \/ owc:int32 = orc` THENL
    [ALL_TAC;
     POP_ASSUM MP_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
     ASSUME_TAC(GSYM(ASSUME `~(owc:int32 = orc)`)) THEN
     s2n_rwv_drn [] THEN S2N_RWV_ERR_END]) THEN
  S2N_RWV_DRAIN_FACT_TAC THEN
  (* no configuration *)
  (ASM_CASES_TAC `cfg:int64 = word 0` THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
       concl th = `cfg:int64 = word 0`)) THEN
     drn 508512 THEN S2N_RWV_DRAIN_CALL THEN s2n_rwv_dren [] THEN
     S2N_RWV_ERR_END;
     ALL_TAC]) THEN
  S2N_RWV_CFG_FACTS_TAC THEN
  drn 508512 THEN S2N_RWV_DRAIN_CALL THEN
  (* the largest payload *)
  drn 508548 THEN
  (ASM_CASES_TAC `mfl:int16 = word 0` THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
       concl th = `mfl:int16 = word 0`)) THEN
     s2n_rwv_dren [] THEN S2N_RWV_ERR_END;
     ALL_TAC]) THEN
  (ASM_CASES_TAC `~(ovr:int32 = word 0) /\
                  val ovr <= s2n_record_max_write_extra_gcc13_O2 htype
                               (word 34)` THENL
    [s2n_rwv_dren [] THEN S2N_RWV_ERR_END; ALL_TAC]) THEN
  drn 508560 THEN drn (S2N_RWV_OFF 0x14c) THEN
  S2N_RWV_KK_TAC THEN drn (S2N_RWV_OFF 0x1c8) THEN
  S2N_RWV_RECORD_TAC THEN drn (S2N_RWV_OFF 0x20c) THEN
  (* the version of the record *)
  S2N_RWV_VERS_CALL cterm ccs THEN
  ABBREV_TAC
   `ver = s2n_record_writev_version_gcc13_O2 (spv:byte) (ct:byte)` THEN
  drn (S2N_RWV_OFF 0x2cc) THEN S2N_RWV_LOW32_TAC 3688 THEN
  drn (S2N_RWV_OFF 0x2e0) THEN drn (S2N_RWV_OFF 0x2e0 + 4) THEN
  drn (S2N_RWV_OFF 0x3a4) THEN
  (* the sequence number overflows *)
  (ASM_CASES_TAC `tls_num seq + 1 < 2 EXP 64` THENL
    [ALL_TAC; s2n_rwv_drn [] THEN S2N_RWV_ERR_END]) THEN
  drn (S2N_RWV_OFF 0x3a4 + 4) THEN drn (S2N_RWV_OFF 0x3cc) THEN
  drn (S2N_RWV_OFF 0x440) THEN S2N_RWV_OUT_NZ5B_TAC THEN
  drn (S2N_RWV_OFF 0x87c) THEN
  s2n_rwv_drn [] THEN fin;;

(* ------------------------------------------------------------------------- *)
(* The paths from the entry of the function to the label 7c224, where they   *)
(* merge: normalization of the facts that the tail lemmas need in the form   *)
(* of their statements, and the call of the tail lemma.                      *)
(* ------------------------------------------------------------------------- *)

(* The AEAD context of the session key at p + key, at the current state      *)

let S2N_RWV_NORM_ACTX_TAC key =
  W(fun (asl,w) ->
    let s = rand w in
    let l = vsubst [s,`s:armstate`]
      (parse_term ("read (memory :> bytes64 (word_add (word_add p (word " ^
                   string_of_int key ^ ")) (word 8))) (s:armstate)")) in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th
      else th));;

(* The flag of change_cipher_spec in the frame, at the current state         *)

let S2N_RWV_NORM_FLAG_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let l = vsubst [s,`s:armstate`]
      `read (memory :> bytes32 (word_add stackpointer (word 3724)))
            (s:armstate)` in
    let cs = mapfilter (fun (_,th) ->
      let t = concl th in
      if t = `~(ct:byte = word 20)` then EQF_INTRO th
      else if t = `ct:byte = word 20` then EQT_INTRO th
      else fail()) asl in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then CONV_RULE(RAND_CONV(REWRITE_CONV (s2n_rwv_lemmas() @ cs) THENC
                               DEPTH_CONV WORD_RED_CONV)) th
      else th));;

let S2N_RWV_TAIL_CALL name =
  W(fun (asl,w) ->
    let k = s2n_rwv_state_num w + 1 in
    S2N_CALL_TAC name S2N_RWV_EX s2n_rwv_tail_ghosts k);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the tail lemmas of the two kinds of cipher and the paths  *)
(* from the entry of the function to the label 7c224, one for each of the    *)
(* cases of the mode, of the content type and of the configuration.          *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_KEEP_TAIL name =
  MAP_EVERY (fun n -> if n = name then ALL_TAC
                      else TRY(REMOVE_THEN n (K ALL_TAC)))
            s2n_rwv_tail_names;;

(* The case on the configuration, before the simulation: for a NULL config   *)
(* the guarded facts are not needed; otherwise they are applied.             *)

let S2N_RWV_CFG_SPLIT_TAC tac =
  ASM_CASES_TAC `cfg:int64 = word 0` THENL
   [tac; S2N_RWV_CFG_FACTS_TAC THEN tac];;

(* A path through the tail lemma name (AEAD ciphers: the AEAD context at the *)
(* session key at p + key is normalized) *)

let S2N_RWV_PREFIX_A key name =
  S2N_RWV_KEEP_TAIL name THEN
  S2N_RWV_CFG_SPLIT_TAC
   (S2N_RWV_SUBST_TAC THEN S2N_RWV_INIT_TAC THEN
    S2N_RWV_NORM_ACTX_TAC key THEN s2n_rwv_dr [508452] THEN
    S2N_RWV_NORM_FLAG_TAC THEN S2N_RWV_TAIL_CALL name THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RWV_PREFIX_N name =
  S2N_RWV_KEEP_TAIL name THEN
  S2N_RWV_CFG_SPLIT_TAC
   (S2N_RWV_SUBST_TAC THEN S2N_RWV_INIT_TAC THEN
    s2n_rwv_dr [508452] THEN
    S2N_RWV_NORM_FLAG_TAC THEN S2N_RWV_TAIL_CALL name THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* A null cipher and the content type application_data: the error of the     *)
(* prefix (the numerals of the content types are compared by evaluation)     *)

let S2N_RWV_E1_RESULT_TAC =
  S2N_RWV_ERR_RESULT_TAC THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  ASM_REWRITE_TAC[];;

let S2N_RWV_PREFIX_E1 =
  S2N_RWV_DROP_TAILS THEN
  S2N_RWV_SUBST_TAC THEN S2N_RWV_INIT_TAC THEN
  s2n_rwv_dr [] THEN S2N_RWV_END_TAC S2N_RWV_E1_RESULT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem: the null cipher (four tail lemmas: server or client, with or *)
(* without change_cipher_spec) or an AEAD cipher (two: server or client).    *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_NULL_TAILS_TAC =
  let fin = S2N_RWV_END_TAC S2N_RWV_RESULT_NULL_OK_TAC in
  S2N_RWV_TAIL_TAC "tailNs" s2n_rwv_t2_n_srv_nc
    [`~(mode:int32 = word 1)`; `~(ct:byte = word 20)`;
     `~(ct:byte = word 23)`; `spp:int64 = p`]
    s2n_rwv_tail_ghosts `word_add p (word 944):int64`
    (S2N_RWV_TAIL_N_TAC 944 `spp:int64 = p` false fin) THEN
  S2N_RWV_TAIL_TAC "tailNc" s2n_rwv_t2_n_cli_nc
    [`mode:int32 = word 1`; `~(ct:byte = word 20)`;
     `~(ct:byte = word 23)`; `cp:int64 = p`]
    s2n_rwv_tail_ghosts `word_add p (word 936):int64`
    (S2N_RWV_TAIL_N_TAC 936 `cp:int64 = p` false fin) THEN
  S2N_RWV_TAIL_TAC "tailNsc" s2n_rwv_t2_n_srv_ccs
    [`~(mode:int32 = word 1)`; `ct:byte = word 20`; `ip:int64 = p`]
    s2n_rwv_tail_ghosts `word_add p (word 944):int64`
    (S2N_RWV_TAIL_N_TAC 944 `ip:int64 = p` true fin) THEN
  S2N_RWV_TAIL_TAC "tailNcc" s2n_rwv_t2_n_cli_ccs
    [`mode:int32 = word 1`; `ct:byte = word 20`; `ip:int64 = p`]
    s2n_rwv_tail_ghosts `word_add p (word 936):int64`
    (S2N_RWV_TAIL_N_TAC 936 `ip:int64 = p` true fin);;

let S2N_RWV_AEAD_TAILS_TAC =
  S2N_RWV_TAIL_TAC "tailAc" s2n_rwv_t2_a_cli
    [`mode:int32 = word 1`; `cp:int64 = p`]
    s2n_rwv_tail_ghosts `word_add p (word 936):int64`
    (S2N_RWV_TAIL_A_TAC (936,904,8) `cp:int64 = p`) THEN
  S2N_RWV_TAIL_TAC "tailAs" s2n_rwv_t2_a_srv
    [`~(mode:int32 = word 1)`; `spp:int64 = p`]
    s2n_rwv_tail_ghosts `word_add p (word 944):int64`
    (S2N_RWV_TAIL_A_TAC (944,920,24) `spp:int64 = p`);;

let S2N_RWV_AEAD_PATHS_TAC =
  S2N_RWV_PURE_TAC THEN S2N_RWV_AEAD_TAILS_TAC THEN
  ASM_CASES_TAC `mode:int32 = word 1` THENL
   [S2N_RWV_PREFIX_A 8 "tailAc"; S2N_RWV_PREFIX_A 24 "tailAs"];;

let S2N_RWV_NULL_PATHS_TAC =
  S2N_RWV_PURE_TAC THEN S2N_RWV_NULL_TAILS_TAC THEN
  ASM_CASES_TAC `ct:byte = word 20` THENL
   [ASM_CASES_TAC `mode:int32 = word 1` THENL
     [S2N_RWV_PREFIX_N "tailNcc"; S2N_RWV_PREFIX_N "tailNsc"];
    ASM_CASES_TAC `ct:byte = word 23` THENL
     [ASM_CASES_TAC `mode:int32 = word 1` THENL
       [S2N_RWV_PREFIX_E1; S2N_RWV_PREFIX_E1];
      ASM_CASES_TAC `mode:int32 = word 1` THENL
       [S2N_RWV_PREFIX_N "tailNc"; S2N_RWV_PREFIX_N "tailNs"]]];;

(* The AEAD ciphers first (the null cipher is the first case of the split)   *)

let S2N_RWV_MAIN_TAC =
  S2N_RWV_INTRO_TAC THEN
  S2N_RWV_CASES_TAC THENL [ALL_TAC; S2N_RWV_AEAD_PATHS_TAC] THEN
  S2N_RWV_NULL_PATHS_TAC;;

(* ------------------------------------------------------------------------- *)
(* The contract of the encrypt function, from the theorems of the AES-GCM    *)
(* and ChaCha20-Poly1305 encrypt functions, for an EVP_AEAD_CTX_seal that    *)
(* uses at most sk bytes of stack (sk + 64 <= 3568): the theorem of the      *)
(* function for the output in place (odata = idata, osize = isize) and the   *)
(* IV size 12, with its stack region inside that of the contract, and its    *)
(* precondition, postcondition and frame weakened to those of the contract.  *)
(* ------------------------------------------------------------------------- *)

let S2N_RWV_DIS_WEAKEN = prove
 (`!P Q C P' Q' C'.
     ensures arm P Q C
     ==> (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s) /\ C subsumed C'
         ==> ensures arm P' Q' C'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `C:armstate->armstate->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC `P:armstate->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:armstate->bool` THEN ASM_REWRITE_TAC[]);;

let S2N_RWV_DIS_CONTAINED = prove
 (`!(sp:int64) sk.
     sk + 64 <= 3568
     ==> contained (word_sub sp (word(sk + 64)),sk + 64)
                   (word_sub sp (word 3568),3568)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word(sk + 64))) (word_sub sp (word 3568)):int64 =
    word(3568 - (sk + 64))`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE `word_sub (word_sub x a) (word_sub x b):int64 =
                           word_sub b a`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(3568 - (sk + 64)) MOD 2 EXP 64 = 3568 - (sk + 64)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

(* Disjointness for the stack of the function from that of the contract      *)

(* The plaintext of the encrypt function is the first isize - 16 bytes of    *)
(* the blob: a region inside the whole blob                                  *)

let S2N_RWV_DIS_SUB16 = prove
 (`!(a:int64) n. contained (a,n - 16) (a,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC);;

let rec s2n_rwv_dis_nov_tac (g:goal) =
  let stk = `(word_sub stackpointer (word 3568):int64,3568)` in
  let small t =
    match t with
      Comb(Comb(Const(",",_),Comb(Comb(Const("word_sub",_),_),
                                  Comb(Const("word",_),n))),_) ->
        not(is_numeral n)
    | _ -> false in
  let sub16 t =
    match t with
      Comb(Comb(Const(",",_),_),n) ->
        is_binary "-" n && rand n = `16`
    | _ -> false in
  let sub_tac =
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC stk THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RWV_DIS_CONTAINED THEN ASM_REWRITE_TAC[];
      NONOVERLAPPING_TAC] in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("nonoverlapping",_),x),y) when small x -> sub_tac
    | Comb(Comb(Const("nonoverlapping",_),x),y) when small y ->
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN sub_tac
    | Comb(Comb(Const("nonoverlapping",_),x),y) when sub16 y ->
        let whole = mk_pair(lhand y,lhand(rand y)) in
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
        MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC whole THEN
        CONJ_TAC THENL
         [MATCH_ACCEPT_TAC S2N_RWV_DIS_SUB16; s2n_rwv_dis_nov_tac]
    | _ -> NONOVERLAPPING_TAC ORELSE (ASM_REWRITE_TAC[] THEN NO_TAC)) g;;

let S2N_RWV_DIS_NOV_TAC = s2n_rwv_dis_nov_tac;;

(* The frame of the function inside that of the contract (as in              *)
(* s2n_hash_reset_proof.ml, with the containment of the stacks above)        *)

let S2N_RWV_DIS_LEAF_TAC =
  let contained_tac =
    FIRST [MATCH_ACCEPT_TAC CONTAINED_REFL;
           MATCH_MP_TAC S2N_RWV_DIS_CONTAINED THEN ASM_REWRITE_TAC[]] in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN contained_tac in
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

let S2N_RWV_DIS_SUBSUMED_TAC =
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
      | _ -> S2N_RWV_DIS_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RWV_ENCRYPT_CONTRACT_TAC th =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_writev_encrypt_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`key:int64`; `iv:int64`; `aad:int64`; `inb:int64`; `actx:int64`;
    `ivdata:int64`; `aaddata:int64`; `aadsize:int32`; `idata:int64`;
    `isize:int32`; `a:num`; `k:byte list`; `ivb:byte list`;
    `adb:byte list`; `pt:byte list`; `m:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(isize:int32) < 16)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`key:int64`; `iv:int64`; `aad:int64`; `inb:int64`; `inb:int64`;
    `actx:int64`; `ivdata:int64`; `word 12:int32`; `aaddata:int64`;
    `aadsize:int32`; `idata:int64`; `isize:int32`; `idata:int64`;
    `isize:int32`; `a:num`; `k:byte list`; `ivb:byte list`;
    `adb:byte list`; `pt:byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `slf:int64`;
    `sk:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] th) THEN
  ASM_REWRITE_TAC[ALL; LT_REFL] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LE_REFL; ARITH_RULE `n - 16 <= n`] THEN REPEAT CONJ_TAC THEN
    S2N_RWV_DIS_NOV_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP S2N_RWV_DIS_WEAKEN) THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN ASM_REWRITE_TAC[LT_REFL];
    ASM_REWRITE_TAC[] THEN S2N_RWV_DIS_SUBSUMED_TAC];;

let S2N_RECORD_WRITEV_ENCRYPT_AES_GCM = prove
 (`!pc tga slf sk tlsb ea el ev ka kl
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list).
     evp_aead_ctx_seal_contract slf ea el ev sk ka kl aeadv blkv cipv ko
                                SEAL /\
     sk + 64 <= 3568
     ==> s2n_record_writev_encrypt_contract_gcc13_O2
          (word(pc + s2n_aead_cipher_aes_gcm_encrypt)) 3568 pc tga slf tlsb
          ea el ev ka kl aeadv blkv cipv ko SEAL`,
  S2N_RWV_ENCRYPT_CONTRACT_TAC
   S2N_AEAD_CIPHER_AES_GCM_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_RECORD_WRITEV_ENCRYPT_CHACHA20_POLY1305 = prove
 (`!pc tga slf sk tlsb ea el ev ka kl
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list).
     evp_aead_ctx_seal_contract slf ea el ev sk ka kl aeadv blkv cipv ko
                                SEAL /\
     sk + 64 <= 3568
     ==> s2n_record_writev_encrypt_contract_gcc13_O2
          (word(pc + s2n_aead_chacha20_poly1305_encrypt)) 3568 pc tga slf
          tlsb ea el ev ka kl aeadv blkv cipv ko SEAL`,
  S2N_RWV_ENCRYPT_CONTRACT_TAC
   S2N_AEAD_CHACHA20_POLY1305_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RWV_MAIN_TAC);;
