(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_key_material_init_spec.ml: the common tail    *)
(* from the label join2 (the blob and the stuffer in the frame, then the six *)
(* reads of the key block and the six blobs) is a lemma S2N_KMI_TAIL for any *)
(* sizes, proved with a corollary of s2n_stuffer_raw_read for the stuffer    *)
(* over the key block and a split after each read on whether it fits; the    *)
(* main proof splits on the NULL tests, on the type of the cipher, the HMAC  *)
(* algorithm and the protocol version (the branches decided by the case      *)
(* facts and arithmetic), runs each path to join2 and ends it with the       *)
(* lemma, called as a subroutine.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_material_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_KEY_MATERIAL_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_key_material_init"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Zero extensions (as in s2n_server_hello_write_message_proof.ml), and the  *)
(* fact read wr s = v for a 32-bit register of the current state.            *)
(* ------------------------------------------------------------------------- *)

let S2N_KMI_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_KMI_ZX_CONV =
  SIMP_CONV[S2N_KMI_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

(* The value of the 32-bit register wr in the current state, from that of    *)
(* the 64-bit register xr, as an assumption                                  *)

let S2N_KMI_VALUE asl c s =
  let l = mk_comb(c,s) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                      asl)));;

let S2N_KMI_WREG_TAC xr wr =
  W(fun (asl,w) ->
    let s = rand w in
    let v = S2N_KMI_VALUE asl xr s in
    let t = mk_comb(`word_zx:int64->int32`,v) in
    let th = (S2N_KMI_ZX_CONV THENC WORD_REDUCE_CONV) t in
    let v' = rand(concl th) in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v')) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN ACCEPT_TAC th;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL; the first 64-bit word of a blob from its 24 bytes.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_KMI_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_KMI_BYTES64_OF_24 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s =
     word(read (memory :> bytes(a,24)) s MOD 2 EXP 64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_READ_BYTES24] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 128 = 2 EXP 64 * 2 EXP 64`] THEN
  REWRITE_TAC[GSYM MULT_ASSOC; GSYM LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN
  SIMP_TAC[MOD_LT; VAL_BOUND_64; WORD_VAL]);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_raw_read for a stuffer with a non-NULL data pointer km, the   *)
(* read cursor at most 160 and the write cursor 160, and a byte count x.     *)
(* ------------------------------------------------------------------------- *)

let S2N_KMI_ZX8V = prove
 (`!k:byte. val(word_zx k:int32) = val k`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `k:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_KMI_RAW_READ = prove
 (`!stuffer km r (x:byte) fl pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(km = word 0) /\ r <= 160 /\
     ALL (nonoverlapping (stuffer,40))
       [word pc,libs2n_size; word_sub stackpointer (word 48),48;
        tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_raw_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = word_zx x /\
               read (memory :> bytes64 stuffer) s = km /\
               read (memory :> bytes32(word_add stuffer (word 24))) s =
               word r /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word 160 /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if 160 < r + val x then read X0 s = word 0
                else read X0 s = word_add km (word r) /\
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     word(r + val x)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           MAYCHANGE [memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word r:int32) = r` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `r <= 160` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`stuffer:int64`; `word_zx(x:byte):int32`; `km:int64`; `word r:int32`;
    `word 160:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_KMI_ZX8V] THEN
  W(fun (_,w) ->
    if is_imp w && is_imp(lhand w) then
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC]
    else ALL_TAC) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_POSTCONDITION_THM)) THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[word_zx; WORD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The common tail of the paths, from join2 (the blob and the stuffer in the *)
(* frame set up, then the six blobs) to the return, for the frame pointer    *)
(* stackpointer of the function, the MAC key size in the byte mac at         *)
(* stackpointer + 79, the key size kms in X23 and the IV size iv in X22.     *)
(* ------------------------------------------------------------------------- *)

let S2N_KMI_TAIL_STMT =
 `!km (mac:byte) (kms:byte) (iv:byte) x29v rav x19v x20v x21v x22v x23v pc
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),272))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (km,s2n_key_material_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 128),272; tlsb,libs2n_tls_size;
          ea,el; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_key_material_init_join2) /\
               read SP s = stackpointer /\
               read X20 s = km /\ read X22 s = word_zx iv /\
               read X23 s = word_zx kms /\
               read (memory :> bytes8(word_add stackpointer (word 79))) s =
               mac /\
               read (memory :> bytes64 stackpointer) s = x29v /\
               read (memory :> bytes64(word_add stackpointer (word 8))) s =
               rav /\
               read (memory :> bytes64(word_add stackpointer (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add stackpointer (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add stackpointer (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add stackpointer (word 40))) s =
               x22v /\
               read (memory :> bytes64(word_add stackpointer (word 48))) s =
               x23v /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = rav /\
               read SP s = word_add stackpointer (word 144) /\
               read X19 s = x19v /\ read X20 s = x20v /\ read X21 s = x21v /\
               read X22 s = x22v /\ read X23 s = x23v /\ read X29 s = x29v /\
               read X30 s = rav /\
               (if 160 < 2 * val mac + 2 * val kms + 2 * val iv then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64(word_add km (word 160))) s = km /\
                  read (memory :> bytes32(word_add km (word 168))) s =
                  word(val mac) /\
                  read (memory :> bytes32(word_add km (word 172))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add km (word 176))) s) /\
                  read (memory :> bytes64(word_add km (word 184))) s =
                  word_add km (word(val mac)) /\
                  read (memory :> bytes32(word_add km (word 192))) s =
                  word(val mac) /\
                  read (memory :> bytes32(word_add km (word 196))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add km (word 200))) s) /\
                  read (memory :> bytes64(word_add km (word 208))) s =
                  word_add km (word(2 * val mac)) /\
                  read (memory :> bytes32(word_add km (word 216))) s =
                  word_zx kms /\
                  read (memory :> bytes32(word_add km (word 220))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add km (word 224))) s) /\
                  read (memory :> bytes64(word_add km (word 232))) s =
                  word_add km (word(2 * val mac + val kms)) /\
                  read (memory :> bytes32(word_add km (word 240))) s =
                  word_zx kms /\
                  read (memory :> bytes32(word_add km (word 244))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add km (word 248))) s) /\
                  read (memory :> bytes64(word_add km (word 256))) s =
                  word_add km (word(2 * val mac + 2 * val kms)) /\
                  read (memory :> bytes32(word_add km (word 264))) s =
                  word(val iv) /\
                  read (memory :> bytes32(word_add km (word 268))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add km (word 272))) s) /\
                  read (memory :> bytes64(word_add km (word 280))) s =
                  word_add km (word(2 * val mac + 2 * val kms + val iv)) /\
                  read (memory :> bytes32(word_add km (word 288))) s =
                  word(val iv) /\
                  read (memory :> bytes32(word_add km (word 292))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add km (word 296))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128);
                      memory :> bytes(stackpointer,144);
                      memory :> bytes(word_add km (word 160),144);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* The facts ~(word_add a (word i) = word 0) and ~(val(...) = 0) for a       *)
(* region (a,k) disjoint from (word 0,1) and i < k                           *)

let S2N_KMI_NZ_TAC a k i =
  MP_TAC(SPECL [a; k; i] S2N_KMI_NONZERO) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        let c = concl th in
        (is_binary "<=" c || is_binary "<" c) &&
        type_of(lhand c) = `:num` &&
        not(can (find_term (fun t -> t = `word:num->int64` ||
                                     t = `word:num->int32`)) c)))) THEN
      ARITH_TAC];
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
                         ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th))];;

(* Split on the condition of a conditional assumption (a callee's            *)
(* postcondition), keeping the case fact                                     *)

let S2N_KMI_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        ASM_CASES_TAC c THEN
        FIRST_ASSUM(fun cth ->
          if concl cth = c || concl cth = mk_neg c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
          else NO_TAC)
    | _ -> NO_TAC);;

(* Linear arithmetic with the numeric facts that do not mention words        *)

let S2N_KMI_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    (is_binary "<=" c' || is_binary "<" c') &&
    type_of(lhand c') = `:num` &&
    not(can (find_term (fun t -> match t with
              Const("read",_) -> true | _ -> false)) c)))) THEN
  ARITH_TAC;;

let S2N_KMI_TAIL_RUN_TAC =
  let ex = S2N_KEY_MATERIAL_INIT_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let rest = [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let bi_tac k =
    S2N_KMI_WREG_TAC `read X2:armstate->int64` `read W2` THEN
    W(fun (asl,w) ->
      let s = rand w in
      let v = S2N_KMI_VALUE asl `read W2:armstate->int32` s in
      S2N_SUBROUTINE_SIM_TAC (lth,ex,
        S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       ([`read X0 s`; `read X1 s`; v] @ rest) k)
  and iw_tac k =
    W(fun (asl,w) ->
      let s = rand w in
      ABBREV_TAC (mk_eq(`blob:num`,
        list_mk_comb(`read:(armstate,num)component->armstate->num`,
          [`memory :> bytes(word_add stackpointer (word 80),24)`; s]))) THEN
      SUBGOAL_THEN `word(blob MOD 2 EXP 64):int64 = km` ASSUME_TAC THENL
       [EXPAND_TAC "blob" THEN REWRITE_TAC[GSYM S2N_KMI_BYTES64_OF_24] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      S2N_SUBROUTINE_SIM_TAC (lth,ex,
        S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       ([`word_add stackpointer (word 104):int64`;
         `word_add stackpointer (word 80):int64`; `blob:num`;
         `word 160:int32`] @ rest) k THEN
      W(fun (asl,w) ->
        let s' = rand w in
        let l = list_mk_comb(`read:(armstate,int64)component->armstate->int64`,
          [`memory :> bytes64(word_add stackpointer (word 104))`; s']) in
        SUBGOAL_THEN (mk_eq(l,`km:int64`)) ASSUME_TAC THENL
         [REWRITE_TAC[S2N_KMI_BYTES64_OF_24] THEN ASM_REWRITE_TAC[];
          ALL_TAC]))
  and rr_tac k =
    S2N_KMI_WREG_TAC `read X1:armstate->int64` `read W1` THEN
    W(fun (asl,w) ->
      let s = rand w in
      let v = S2N_KMI_VALUE asl `read W1:armstate->int32` s in
      let x = rand v in
      let rcv = S2N_KMI_VALUE asl
        `read (memory :> bytes32(word_add stackpointer (word 128)))` s in
      let r = rand rcv in
      let c = mk_binop `(<):num->num->bool` `160`
                (mk_binop `(+):num->num->num` r
                   (mk_comb(`val:byte->num`,x))) in
      (if r = `0` then ASSUME_TAC(ARITH_RULE `0 <= 160`) else ALL_TAC) THEN
      S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_KMI_RAW_READ)
       ([`word_add stackpointer (word 104):int64`; `km:int64`; r; x;
         `read (memory :> bytes8(word_add stackpointer (word 140))) s`] @
        rest) k THEN
      ASM_CASES_TAC c THEN
      FIRST_X_ASSUM(fun th ->
        match concl th with
          Comb(Comb(Comb(Const("COND",_),c'),_),_) when c' = c ->
            FIRST_ASSUM(fun cth ->
              if concl cth = c || concl cth = mk_neg c then
                STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
              else NO_TAC)
        | _ -> NO_TAC) THEN
      W(fun (asl,w) ->
        if exists (fun (_,th) -> concl th = c) asl then ALL_TAC else
        ASSUME_TAC(MP (ARITH_RULE(mk_imp(mk_neg c,
          mk_binop `(<=):num->num->bool` (rand c) `160`)))
          (snd(find (fun (_,th) -> concl th = mk_neg c) asl))) THEN
        S2N_KMI_NZ_TAC `km:int64` `s2n_key_material_size:num` r)) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_init", bi_tac;
    layout "s2n_stuffer_init_written", iw_tac;
    layout "s2n_stuffer_raw_read", rr_tac]);;

let S2N_KMI_TAIL_END_TAC =
  let t = `160 < 2 * val(mac:byte) + 2 * val(kms:byte) + 2 * val(iv:byte)` in
  FIRST [SUBGOAL_THEN t ASSUME_TAC THENL [S2N_KMI_ARITH_TAC; ALL_TAC];
         SUBGOAL_THEN (mk_neg t) ASSUME_TAC THENL [S2N_KMI_ARITH_TAC; ALL_TAC]]
  THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE) THEN
  TRY(REWRITE_TAC[word_zx; WORD_ADD_0] THEN NO_TAC) THEN
  TRY(AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_KMI_TAIL = prove
 (S2N_KMI_TAIL_STMT,
  MAP_EVERY X_GEN_TAC
   [`km:int64`; `mac:byte`; `kms:byte`; `iv:byte`; `x29v:int64`;
    `rav:int64`; `x19v:int64`; `x20v:int64`; `x21v:int64`; `x22v:int64`;
    `x23v:int64`; `pc:num`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  MAP_EVERY (fun k -> S2N_KMI_NZ_TAC `km:int64` `s2n_key_material_size:num`
                        (mk_small_numeral k))
   [0; 160; 184; 208; 232; 256; 280] THEN
  MAP_EVERY (fun k -> S2N_KMI_NZ_TAC `word_sub stackpointer (word 128):int64`
                        `272` (mk_small_numeral k)) [208; 232] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0;
    WORD_RULE `word_add (word_sub stackpointer (word 128)) (word 208):int64 =
               word_add stackpointer (word 80)`;
    WORD_RULE `word_add (word_sub stackpointer (word 128)) (word 232):int64 =
               word_add stackpointer (word 104)`]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_KMI_TAIL_RUN_TAC THEN S2N_KMI_TAIL_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tests of the type of the cipher and of the protocol version.          *)
(* ------------------------------------------------------------------------- *)

let S2N_KMI_SUBK = prove
 (`!x:int32 k. k < 2 EXP 32 ==> (val(word_sub x (word k)) = 0 <=> val x = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_KMI_SUBK_THS =
  map (fun k -> REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
         (SPEC (mk_small_numeral k) (SPEC `x:int32` S2N_KMI_SUBK))))
      [1; 2; 3; 31];;

(* The digest sizes of the HMAC algorithms are bytes                         *)

let S2N_KMI_EL_DIGEST = prove
 (`!i. i <= 8 ==> EL i s2n_hmac_digest_sizes_gcc13_O2 < 256`,
  REWRITE_TAC[ARITH_RULE `i <= 8 <=> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/
                                      i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/
                                      i = 8`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* The carry flag of CMP with an immediate                                   *)

let S2N_KMI_NOCARRY = prove
 (`!x:int32 k. k < 2 EXP 32
               ==> (&(val x) - &k:int = &(val(word_sub x (word k))) <=>
                    k <= val x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int32`; `word k:int32`] NOCARRY_WORD_SUB) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_KMI_NOCARRY_THS =
  map (fun k -> REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
         (SPEC (mk_small_numeral k) (SPEC `x:int32` S2N_KMI_NOCARRY))))
      [31];;

(* A branch of the current state decided by the assumptions: the condition   *)
(* rewritten (zero extensions, the flags of CMP, the case facts), then       *)
(* decided by arithmetic from the numeric case facts if need be              *)

let S2N_KMI_DECIDE_CONV asl tm =
  let facts = filter (fun t ->
      let t' = if is_neg t then dest_neg t else t in
      (is_eq t' || is_binary "<=" t' || is_binary "<" t') &&
      type_of(lhand t') = `:num` &&
      not(can (find_term (fun u -> match u with
                Const("read",_) -> true | _ -> false)) t))
    (map (concl o snd) asl) in
  let hyp = if facts = [] then `T` else list_mk_conj facts in
  try EQT_INTRO(MP (ARITH_RULE(mk_imp(hyp,tm))) (end_itlist CONJ
        (map (fun t -> snd(find (fun (_,th) -> concl th = t) asl)) facts)))
  with Failure _ ->
  try EQF_INTRO(MP (ARITH_RULE(mk_imp(hyp,mk_neg tm))) (end_itlist CONJ
        (map (fun t -> snd(find (fun (_,th) -> concl th = t) asl)) facts)))
  with Failure _ -> REFL tm;;

let S2N_KMI_BRANCH_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let pct = mk_comb(`read PC:armstate->int64`,s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl) in
    let asms = filter (fun t -> not(concl t = concl th) &&
      (let c = concl t in
       let c' = if is_neg c then dest_neg c else c in
       not(can (find_term (fun u -> match u with
                 Const("read",_) -> true | _ -> false)) c'))) (map snd asl) in
    let cc = S2N_KMI_ZX_CONV THENC
             REWRITE_CONV (S2N_KMI_SUBK_THS @ S2N_KMI_NOCARRY_THS @
                           [S2N_KMI_ZX8V] @ asms) THENC
             NUM_REDUCE_CONV THENC
             (fun t -> if t = `T` || t = `F` then REFL t
                       else S2N_KMI_DECIDE_CONV asl t) in
    let th' = CONV_RULE(RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV cc)) THENC
                                  REWRITE_CONV[COND_CLAUSES])) th in
    if is_cond(rand(concl th')) then
      failwith "S2N_KMI_BRANCH_TAC: branch not decided"
    else
      UNDISCH_THEN (concl th) (K ALL_TAC) THEN ASSUME_TAC th');;

(* The tail for the IV size 0 (the register X22 zeroed)                      *)

let S2N_KMI_TAIL0 =
  let th = SPEC_ALL S2N_KMI_TAIL in
  let vs = fst(strip_forall(concl S2N_KMI_TAIL)) in
  let iv = find (fun v -> fst(dest_var v) = "iv") vs in
  let zth = WORD_REDUCE_CONV `word_zx(word 0:byte):int64` in
  GENL (filter ((<>) iv) vs)
   (REWRITE_RULE[VAL_WORD_0; zth] (INST [`word 0:byte`,iv] th));;

(* The value of the byte of the digest size, for an HMAC algorithm at most 8 *)

let S2N_KMI_VAL_EL = prove
 (`!halg:int32.
     val halg <= 8
     ==> val(word(EL (val halg) s2n_hmac_digest_sizes_gcc13_O2):byte) =
         EL (val halg) s2n_hmac_digest_sizes_gcc13_O2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPEC `val(halg:int32)` S2N_KMI_EL_DIGEST) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* Zero extensions in the values of the assumptions                          *)

let S2N_KMI_ZX_NORM_TAC =
  let is_zx t = match t with
      Comb(Const("word_zx",_),_) -> true | _ -> false in
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && can (find_term is_zx) (rand(concl th))
    then CONV_RULE(RAND_CONV(S2N_KMI_ZX_CONV THENC
                             TRY_CONV WORD_REDUCE_CONV)) th
    else th);;

let S2N_KMI_MAIN_RUN_TAC =
  let ex = S2N_KEY_MATERIAL_INIT_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sp' = `word_sub stackpointer (word 144):int64` in
  let byte79 = mk_comb(`read:(armstate,byte)component->armstate->byte`,
     mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                          (int64->byte,byte)component->
                          (armstate,byte)component`,`memory`),
       mk_comb(`bytes8:int64->(int64->byte,byte)component`,
         mk_comb(mk_comb(`word_add:int64->int64->int64`,sp'),
                 `word 79:int64`)))) in
  let saved = [`x29_init:int64`; `returnaddress:int64`; `x19_init:int64`;
               `x20_init:int64`; `x21_init:int64`; `x22_init:int64`;
               `x23_init:int64`] in
  let rest = [`pc:num`; sp'; `tga:int64`; `tlsb:int64`; `ea:int64`;
              `el:num`; `ev:num`] in
  let hds_tac k =
    S2N_KMI_WREG_TAC `read X0:armstate->int64` `read W0` THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,
      S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`halg:int32`; `read X1 s`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k
  and tail_tac k =
    S2N_KMI_ZX_NORM_TAC THEN
    W(fun (asl,w) ->
      let s = rand w in
      let x22 = S2N_KMI_VALUE asl `read X22:armstate->int64` s in
      let mb = S2N_KMI_VALUE asl byte79 s in
      if x22 = `word 0:int64` then
        S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_KMI_TAIL0)
         ([`km:int64`; mb; `kms:byte`] @ saved @ rest) k
      else
        S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_KMI_TAIL)
         ([`km:int64`; mb; `kms:byte`; rand x22] @ saved @ rest) k) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_hmac_digest_size_fn", hds_tac;
    layout "s2n_key_material_init_join2", tail_tac]) in
  let rec drive n g =
    if n = 0 then failwith "S2N_KMI_MAIN_RUN_TAC: too many branches" else
    (run THEN
     W(fun (asl,w) ->
       let s = rand w in
       let pc = S2N_KMI_VALUE asl `read PC:armstate->int64` s in
       if is_cond pc then S2N_KMI_BRANCH_TAC THEN drive (n - 1)
       else ALL_TAC)) g in
  drive 8;;

let S2N_KMI_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_KMI_INIT_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* The end of a path: the outcomes of the tail split, the size of the MAC    *)
(* keys from the digest size                                                 *)

let S2N_KMI_FINISH_TAC =
  TRY(FIRST_ASSUM(fun th ->
        if concl th = `val(halg:int32) <= 8`
        then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_KMI_VAL_EL th])
        else NO_TAC)) THEN
  REPEAT S2N_KMI_COND_TAC THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE) THEN
  TRY(REWRITE_TAC[word_zx; WORD_ADD_0] THEN NO_TAC) THEN
  TRY(AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_KMI_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`km:int64`; `conn:int64`; `sec:int64`; `cs:int64`; `ra:int64`;
    `ciph:int64`; `ver:byte`; `halg:int32`; `ctype:int32`; `ivb:byte`;
    `mks:byte`; `kms:byte`; `mac:num`; `iv:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest);;

(* mac or iv (the variable v) as the value t, from its equation              *)

let S2N_KMI_SUBST_TAC v t =
  SUBGOAL_THEN (mk_eq(v,t)) SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = v then
        SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[s2n_key_material_mac_size_gcc13_O2;
                s2n_key_material_iv_size_gcc13_O2; VAL_WORD_0] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* The output byte of s2n_hmac_digest_size in the frame is not NULL          *)

let S2N_KMI_OUT_TAC =
  MP_TAC(SPECL [`word_sub stackpointer (word 272):int64`; `272`; `207`]
                S2N_KMI_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  ALL_TAC] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_sub stackpointer (word 272)) (word 207):int64 =
    word_add (word_sub stackpointer (word 144)) (word 79)`] THEN
  DISCH_TAC;;

let S2N_KMI_PATH_TAC =
  S2N_KMI_VALS_TAC THEN S2N_KMI_OUT_TAC THEN S2N_KMI_INIT_TAC THEN
  S2N_KMI_MAIN_RUN_TAC THEN S2N_KMI_FINISH_TAC;;

let S2N_KMI_MAIN_TAC =
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let null_path = STRIP_TAC THEN S2N_KMI_PATH_TAC in
  let el = `EL (val(halg:int32)) s2n_hmac_digest_sizes_gcc13_O2` in
  let path m i = S2N_KMI_SUBST_TAC `mac:num` m THEN
                   S2N_KMI_SUBST_TAC `iv:num` i THEN S2N_KMI_PATH_TAC in
  S2N_KMI_SETUP_TAC THEN
  split `km:int64 = word 0` THENL [null_path; ALL_TAC] THEN
  split `conn:int64 = word 0` THENL [null_path; ALL_TAC] THEN
  split `sec:int64 = word 0` THENL [null_path; ALL_TAC] THEN
  split `cs:int64 = word 0` THENL [null_path; ALL_TAC] THEN
  split `ra:int64 = word 0` THENL [null_path; ALL_TAC] THEN
  split `ciph:int64 = word 0` THENL [null_path; ALL_TAC] THEN
  split `val(ctype:int32) = 3` THENL
   [STRIP_TAC THEN ASM_CASES_TAC `val(ver:byte) <= 31` THENL
     [path `val(mks:byte)` `val(ivb:byte)`;
      path `val(mks:byte)` `0`];
    split `8 < val(halg:int32)` THENL
     [STRIP_TAC THEN S2N_KMI_PATH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `val(halg:int32) <= 8` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val(ver:byte) <= 31` THENL
     [ASM_CASES_TAC `val(ctype:int32) = 1` THENL
       [path el `val(ivb:byte)`; ALL_TAC] THEN
      ASM_CASES_TAC `val(ctype:int32) = 0` THENL
       [SUBGOAL_THEN `ctype:int32 = word 0` SUBST_ALL_TAC THENL
         [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0]) THEN
        path el `0`; ALL_TAC] THEN
      ASM_CASES_TAC `val(ctype:int32) = 2` THENL
       [path el `val(ivb:byte)`; path el `0`];
      ASM_CASES_TAC `val(ctype:int32) = 2` THENL
       [path el `val(ivb:byte)`; path el `0`]]];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_MATERIAL_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEY_MATERIAL_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KMI_MAIN_TAC);;
