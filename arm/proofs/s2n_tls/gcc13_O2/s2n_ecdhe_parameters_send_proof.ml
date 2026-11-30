(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ecdhe_parameters_send_spec.ml (relative to    *)
(* the contract S2N_EPS_SEND_PUBLIC_KEY there): the NULL tests and the       *)
(* generation function are split on before the simulation, which             *)
(* S2N_RUN_TAC does, with the two writes of 16-bit numbers and the call of   *)
(* s2n_ecdhe_send_public_key by their theorems; the write cursor after each  *)
(* write is put in the form word(val wc + n). At the end the three pieces of *)
(* bytes make the KeyShareEntry (S2N_EPS_ENTRY), and the high water mark is  *)
(* simplified (S2N_EPS_MAX).                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecdhe_parameters_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_ecdhe_parameters_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: bytes read as two parts, the KeyShareEntry from its three pieces, *)
(* the cursors and the high water mark, and the 16-bit arguments.            *)
(* ------------------------------------------------------------------------- *)

let S2N_EPS_BYTELIST_APPEND = prove
 (`!m (a:int64) n s.
     read (memory :> bytelist(a,m + n)) s =
     APPEND (read (memory :> bytelist(a,m)) s)
            (read (memory :> bytelist(word_add a (word m),n)) s)`,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
              APPEND; WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1; ADD_SYM]);;

let S2N_EPS_ENTRY = prove
 (`!(bdata:int64) (wc:int32) (iana:int16) (cs:byte) (l:byte list) s.
     LENGTH l = val cs /\
     read (memory :> bytelist(word_add bdata (word(val wc)),2)) s =
     tls_u16 iana /\
     read (memory :> bytelist(word_add bdata (word(val wc + 2)),2)) s =
     tls_u16 (word_zx cs) /\
     read (memory :> bytelist(word_add bdata (word(val wc + 4)),val cs)) s =
     l
     ==> read (memory :> bytelist(word_add bdata (word(val wc)),4 + val cs))
              s =
         tls_key_share_server (iana,l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_u16 (word_zx (cs:byte)) = tls_uint 2 (val cs)`
  ASSUME_TAC THENL
   [REWRITE_TAC[tls_u16; VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_16] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `cs:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_key_share_server; tls_key_share_entry; tls_vector] THEN
  REWRITE_TAC[ARITH_RULE `4 + n = 2 + (2 + n)`] THEN
  REWRITE_TAC[S2N_EPS_BYTELIST_APPEND] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `x + 2 + 2 = x + 4`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_EPS_ADD = prove
 (`!(w:int32) k. word_add w (word k) = word(val w + k)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_EPS_SUBWORD_ZX = prove
 (`(!x:int16. word_subword (word_zx (word_zx (word_zx x:int32):int64):int32)
                           (0,16) = x) /\
   (!x:int16. word_subword (word_zx (word_zx x:int64):int32) (0,16) = x) /\
   (!x:int16. word_subword (word_zx x:int32) (0,16) = x) /\
   (!x:byte. word_subword (word_zx (word_zx (word_zx x:int32):int64):int32)
                          (0,16) = (word_zx x:int16)) /\
   (!x:byte. word_subword (word_zx (word_zx x:int64):int32) (0,16) =
             (word_zx x:int16)) /\
   (!x:byte. word_subword (word_zx x:int32) (0,16) = (word_zx x:int16))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_EPS_U16_TAC u =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (vsubst [s,`s:armstate`; u,`u:int16`]
                   `read (W1 :> bottom_16) s = u`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
      ASM_REWRITE_TAC[S2N_EPS_SUBWORD_ZX; WORD_ZX_ZX; DIMINDEX_8;
                      DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
      TRY(CONV_TAC WORD_BLAST) THEN NO_TAC;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The composition of the changes of AWS-LC's objects is not needed here:    *)
(* the contract of s2n_ecdhe_send_public_key gives them. The val forms of    *)
(* the facts that values are not 0, the conditional postconditions of the    *)
(* callees and the result.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_EPS_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_EPS_COND_TAC =
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC);;

let S2N_EPS_RESULT_TAC k =
  let x0 = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  W(fun (asl,w) ->
    if exists (fun (_,th) -> is_eq(concl th) && lhs(concl th) = x0) asl
    then ALL_TAC else
    ASM_CASES_TAC (mk_eq(x0,`word 0:int64`)) THEN
    FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
      if is_cond(concl th) then
        STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
      else NO_TAC)));;

(* The cursor and the high water mark after a write, in the forms that the   *)
(* next call takes (in the facts about the state only)                       *)

let S2N_EPS_CURSOR_TAC =
  W(fun (asl,w) ->
    let is_vfact th =
      is_eq(concl th) &&
      (match lhs(concl th) with
         Comb(Const("val",_),Comb(Const("word",_),_)) -> true
       | _ -> false) in
    let vths = filter is_vfact (map snd asl) in
    let is_state th =
      can (find_term (fun t -> match t with
                                 Const("read",_) -> true | _ -> false))
          (concl th) in
    RULE_ASSUM_TAC(fun th ->
      if is_vfact th || not(is_state th) then th else
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (REWRITE_RULE(S2N_EPS_ADD::GSYM ADD_ASSOC::vths) th)));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EPS_RUN_TAC =
  let ex = S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wu = sim S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and pk = sim S2N_EPS_SEND_PUBLIC_KEY in
  let wu_call k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let fact t =
        rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
          lhs(concl th) = vsubst [s,`s:armstate`] t) asl))) in
      let args =
        try let wct = fact
                `read (memory :> bytes32(word_add out (word 28))) s`
            and hwt = fact
                `read (memory :> bytes32(word_add out (word 32))) s` in
            let u = if wct = `wc:int32` then `iana:int16`
                    else `word_zx(cs:byte):int16` in
            [u; `bdata:int64`; `bsize:int32`; wct; hwt]
        with Failure _ ->
          [`iana:int16`; `read (memory :> bytes64 out) s`;
           `read (memory :> bytes32(word_add out (word 8))) s`;
           `read (memory :> bytes32(word_add out (word 28))) s`;
           `read (memory :> bytes32(word_add out (word 32))) s`] in
      S2N_EPS_U16_TAC (hd args) THEN
      wu ([`out:int64`] @ args @
          [`read (memory :> bytes8(word_add out (word 36))) s`; `pc:num`;
           `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
           `ea:int64`; `el:num`; `ev:num`]) k) THEN
    S2N_EPS_COND_TAC THEN S2N_EPS_CURSOR_TAC
  and pk_call k =
    pk [`params:int64`; `out:int64`; `curve:int64`; `gk:int64`;
        `nid:int32`; `cs:byte`; `bdata:int64`; `bsize:int32`;
        `read (memory :> bytes32(word_add out (word 28))) s`;
        `read (memory :> bytes32(word_add out (word 32))) s`;
        `read (memory :> bytes8(word_add out (word 36))) s`;
        `read (memory :> bytes(ka:int64,kl:num)) s`; `pc:num`; `read X30 s`;
        `read SP s`; `tga:int64`; `cnf:int64`; `pif:int64`; `scf:int64`;
        `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`; `pff:int64`;
        `cff:int64`; `mmf:int64`; `gef:int64`; `osf:int64`; `sk:num`;
        `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
        `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k THEN
    S2N_EPS_COND_TAC THEN S2N_EPS_RESULT_TAC k in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_write_uint16", wu_call;
    layout "s2n_ecdhe_send_public_key", pk_call]);;

(* ------------------------------------------------------------------------- *)
(* Stack regions at the top of a bigger one (as in                           *)
(* s2n_server_key_share_send_hybrid_partial_ecc_proof.ml).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_EPS_STACK_BOUND = prove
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

let S2N_EPS_SUB_NONOV = prove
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

let S2N_EPS_CONTAINED_SUB = prove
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

let S2N_EPS_SUBREGION_TH_TAC cth =
  let r1,r2 = CONJ_PAIR S2N_EPS_SUB_NONOV in
  let reg = rand(concl cth) in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),r),_) when r = reg ->
        ASSUME_TAC(MATCH_MP r1 (CONJ cth th))
    | Comb(Comb(Const("nonoverlapping",_),_),r) when r = reg ->
        ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
          (MATCH_MP r1 (CONJ cth (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th))))
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
        when r = reg ->
        ASSUME_TAC(MATCH_MP r2 (CONJ cth th))
    | _ -> ALL_TAC) ths);;

(* The frame at the end of a path (as in                                     *)
(* s2n_server_key_share_send_hybrid_partial_ecc_proof.ml)                    *)

let S2N_EPS_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' ->
             MATCH_MP_TAC S2N_EPS_CONTAINED_SUB THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c)))) THEN
             ARITH_TAC
         | _ ->
           let t = list_mk_icomb "word_sub" [a;b] in
           let fvs = filter (fun v -> type_of v = `:int64` ||
                                      type_of v = `:num`) (frees t) in
           let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                          else `word 0:int64`),v) fvs) t in
           let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
           let d = rand(rhs(concl dth)) in
           let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                           REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
           MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
           REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
           CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC)
    | _ -> failwith "S2N_EPS_CONTAINED_TAC");;

let S2N_EPS_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_EPS_CONTAINED_TAC) in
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

let S2N_EPS_SUBSUMED_TAC =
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
      | _ -> S2N_EPS_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EPS_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EPS_SUBSUMED_TAC;;

let S2N_EPS_PATH_TAC final =
  let run = S2N_EPS_RUN_TAC in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] in
  S2N_EPS_VALS_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN final;;

let S2N_EPS_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `out:int64`; `curve:int64`; `iana:int16`; `gk:int64`;
    `nid:int32`; `cs:byte`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cnf:int64`; `pif:int64`;
    `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`;
    `pff:int64`; `cff:int64`; `mmf:int64`; `gef:int64`; `osf:int64`;
    `sk:num`; `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`;
    `ko:num->K`; `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 256 = (sk + 224) + 32`] THEN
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
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 224) + 32 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_EPS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 224 <= 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `(sk + 224) + 32 <= 2 EXP 64` THEN ARITH_TAC; ALL_TAC] THEN
  S2N_EPS_SUBREGION_TH_TAC
   (UNDISCH(SPECL [`stackpointer:int64`; `176`; `176`; `sk + 224`;
                   `sk + 224`] S2N_EPS_CONTAINED_SUB |>
    REWRITE_RULE[ARITH_RULE `176 <= sk + 224 /\ ((sk + 224) - 176) + 176 <=
                             sk + 224 /\ sk + 224 < 2 EXP 64 <=>
                             sk + 224 < 2 EXP 64`]) |>
    PROVE_HYP (UNDISCH(ARITH_RULE `(sk + 224) + 32 <= 2 EXP 64
                                   ==> sk + 224 < 2 EXP 64`)) |>
    PROVE_HYP (ASSUME `(sk + 224) + 32 <= 2 EXP 64`));;

let S2N_EPS_SPLIT_TAC t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;

let S2N_EPS_RESOLVE_IMP_TAC t =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = t
    then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC);;

(* The facts about the cursors for the writes when the 4 + cs bytes fit      *)

let S2N_EPS_ROOM_TAC =
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `~(val(bsize:int32) < val(wc:int32) + 2) /\ val wc <= val bsize /\
    val wc + 2 <= val bsize /\ ~(val bsize < (val wc + 2) + 2) /\
    val(word_add wc (word 2):int32) = val wc + 2 /\
    val(word(val wc + 2):int32) = val wc + 2 /\
    val(word(val wc + 4):int32) = val wc + 4 /\
    val wc + 4 <= val bsize /\ (val wc + 4) + val(cs:byte) <= val bsize /\
    val(word(MAX (val(hwm:int32)) (val wc + 2)):int32) =
    MAX (val hwm) (val wc + 2) /\
    val(word(MAX (MAX (val(hwm:int32)) (val wc + 2)) (val wc + 4)):int32) =
    MAX (val hwm) (val wc + 4)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `MAX (MAX a (x + 2)) (x + 4) = MAX a (x + 4)`] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC MOD_LT) THEN
    UNDISCH_TAC `val(wc:int32) + 4 + val(cs:byte) <= val(bsize:int32)` THEN
    UNDISCH_TAC `val(bsize:int32) < 2 EXP 32` THEN
    UNDISCH_TAC `val(hwm:int32) < 2 EXP 32` THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MAX] THEN ARITH_TAC;
    ALL_TAC];;

(* The end of a path: the KeyShareEntry from its pieces, the high water      *)
(* mark, the witnesses of the callee's postcondition, and the frame          *)

let S2N_EPS_MAX = prove
 (`!a b c. b <= c ==> MAX (MAX a b) c = MAX a c`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

let S2N_EPS_END_TAC =
  let post =
    REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN
    ASM_REWRITE_TAC[EVP_KEX_FRAME_REFL] THEN
    TRY(MATCH_MP_TAC S2N_EPS_ENTRY THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC S2N_EPS_ENTRY THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(AP_TERM_TAC THEN MATCH_MP_TAC S2N_EPS_MAX THEN ARITH_TAC) THEN
    TRY(W(fun (asl,w) ->
          let x = fst(dest_exists w) in
          let ks = mapfilter (fun (_,th) -> match concl th with
              Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),_),_)),
                   Comb(Const("SOME",_),Comb(Const("Kex_pkey",_),
                     Comb(Comb(Const("Evp_pkey_pair",_),_),k)))) -> k
            | _ -> fail()) asl in
          EXISTS_TAC (hd ks)) THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
        TRY(MATCH_MP_TAC S2N_EPS_ENTRY THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY(AP_TERM_TAC THEN MATCH_MP_TAC S2N_EPS_MAX THEN ARITH_TAC) THEN
        NO_TAC) THEN
    ASM_MESON_TAC[] in
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w && maychange_term(rand w)
    then CONJ_TAC THENL [post; S2N_EPS_FRAME_TAC]
    else if maychange_term w then S2N_EPS_FRAME_TAC
    else post);;

let S2N_EPS_MAIN_TAC final =
  let path = S2N_EPS_PATH_TAC final
  and split = S2N_EPS_SPLIT_TAC and resolve = S2N_EPS_RESOLVE_IMP_TAC in
  S2N_EPS_SETUP_TAC THEN
  split `params:int64 = word 0` THENL
   [path;
    resolve `~(params:int64 = word 0)` THEN
    SUBGOAL_THEN `~(params:int64 = word 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    split `curve:int64 = word 0` THENL
     [path;
      resolve `~(curve:int64 = word 0)` THEN
      split `out:int64 = word 0` THENL
       [path;
        resolve `~(out:int64 = word 0)` THEN S2N_EPS_ROOM_TAC THEN
        split `gk:int64 = word 0` THENL
         [path;
          resolve `~(gk:int64 = word 0)` THEN path]]]];;

let S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_EPS_MAIN_TAC S2N_EPS_END_TAC);;
