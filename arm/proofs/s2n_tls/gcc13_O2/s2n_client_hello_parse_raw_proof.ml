(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_hello_parse_raw_spec.ml, and           *)
(* S2N_CLIENT_HELLO_PARSE_RAW_RFC, the comparison of what the function       *)
(* accepts with tls_decode tls_get_client_hello. The decoder is split into   *)
(* stages (after the random, the session id, the cipher suites and the       *)
(* compression methods), and the simulation of the code follows them: at     *)
(* each check of the code, a case split on the condition that decides it,    *)
(* with the decoder and its error in the failing case, and the parts of the  *)
(* message after the field in the other. The extensions are parsed by        *)
(* s2n_extension_list_parse, whose table is carried to the return of the     *)
(* function.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The decoding of the code of the function and the PLT stub it calls.       *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_hello_parse_raw"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Bytes of the message in memory (as bytelists, numbers, 16-bit values and  *)
(* bytes), parts of regions of memory, sublists, and a version of            *)
(* S2N_SUBROUTINE_SIM_TAC with extra rewrites that fails visibly when a side *)
(* condition is not proved and allows the precondition to be discharged in   *)
(* the step.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_CLIENT_HELLO_PARSE_RAW_SPLIT3 = prove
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

let S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_CLIENT_HELLO_PARSE_RAW_SPLIT3) THEN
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
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_BYTEREVERSE = prove
 (`!(x:byte) (y:byte).
     val(word_bytereverse(word(val x + 256 * val y):int16)) =
     256 * val x + val y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word(val(x:byte) + 256 * val(y:byte)):int16 =
                word_join (y:byte) (x:byte)` SUBST1_TAC THENL
   [REWRITE_TAC[word_join; DIMINDEX_8] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_bytereverse(word_join (y:byte) (x:byte):int16) =
                word_join x y` SUBST1_TAC THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_8; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_CLIENT_HELLO_PARSE_RAW_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_SUB th) THEN
    ASSUME_TAC(MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_LENGTH
      (CONJUNCT1 th)) THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_LENGTH_EQ_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES;
              S2N_CLIENT_HELLO_PARSE_RAW_BYTEREVERSE]
  THEN ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_BYTES8 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k < n
     ==> read (memory :> bytes8(word_add a (word k))) s = EL k l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_SUB
    (CONJ (CONJUNCT1 th) (REWRITE_RULE[ARITH_RULE `k < n <=> k + 1 <= n`]
      (CONJUNCT2 th)))) THEN
    ASSUME_TAC(MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_LENGTH
    (CONJUNCT1 th)) THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  ASM_REWRITE_TAC[SUB_LIST_1] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[num_of_bytelist; MULT_CLAUSES; ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[WORD_VAL]);;

let S2N_CLIENT_HELLO_PARSE_RAW_READ_SUB = prove
 (`!(a:int64) n k m s.
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_READ_SUB_EQ = prove
 (`!(a:int64) n k m s s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s' =
         read (memory :> bytes(word_add a (word k),m)) s`,
  SIMP_TAC[S2N_CLIENT_HELLO_PARSE_RAW_READ_SUB]);;

let S2N_CLIENT_HELLO_PARSE_RAW_READ_BYTESN = prove
 (`(!(a:int64) s.
      read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read]);;

let S2N_CLIENT_HELLO_PARSE_RAW_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_CLIENT_HELLO_PARSE_RAW_SUB_LIST_APPEND_LEFT = prove
 (`!(l1:A list) l2 k m.
     k + m <= LENGTH l1 ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k,m) l1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC; CONS_11] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n k m.
     k + m <= n /\ j + n <= LENGTH l
     ==> SUB_LIST(k,m) (SUB_LIST(j,n) l) = SUB_LIST(j + k,m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `j:num`; `n:num`]
    S2N_CLIENT_HELLO_PARSE_RAW_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,j) (l:A list)) = j /\
                LENGTH(SUB_LIST(j,n) (l:A list)) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o
    LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_SUB_LIST_APPEND_RIGHT] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_SIM_TAC (lenth,execth,subth) extra =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC([C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] @ extra) THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    (fun (asl,w as gl) ->
       if is_imp w && is_imp(lhand w) then
        (ANTS_TAC THENL
          [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
           ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
           TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
           (NONOVERLAPPING_TAC ORELSE
            DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
            DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
            (ASM_REWRITE_TAC extra THEN S2N_VAL_ARITH_TAC) ORELSE
            (PRINT_GOAL_TAC THEN
             FAIL_TAC "S2N_CLIENT_HELLO_PARSE_RAW_SIM_TAC: side condition"));
           ALL_TAC]) gl
       else ALL_TAC gl) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC extra THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      if (try fst(dest_const(fst(strip_comb w))) = "eventually"
          with Failure _ -> false)
      then RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      else
       (REWRITE_TAC[ADD_CLAUSES] THEN
        (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
         (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
        (PRINT_GOAL_TAC THEN FAIL_TAC
          "S2N_CLIENT_HELLO_PARSE_RAW_SIM_TAC: precondition")));;

let S2N_CLIENT_HELLO_PARSE_RAW_BYTEREVERSE_VAL = prove
 (`!(x:int16) m. val(word_bytereverse x) = m ==> x = word_bytereverse(word m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL; WORD_BYTEREVERSE_BYTEREVERSE]);;

let S2N_CLIENT_HELLO_PARSE_RAW_ZX16 = prove
 (`!m. m < 65536 ==> word_zx(word m:int16):int32 = word m /\
                     word_zx(word m:int16):int64 = word m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_NONZERO = prove
 (`!(b:int64) k. val b + k < 2 EXP 64 /\ ~(b = word 0)
                 ==> ~(word_add b (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
    DIMINDEX_64] THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_COPY24 = prove
 (`!(a:int64) b s.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_READ_BYTESN] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  SIMP_TAC[S2N_CLIENT_HELLO_PARSE_RAW_READ_SUB; ARITH_RULE `0 + 8 <= 24`;
           ARITH_RULE `8 + 4 <= 24`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_CHAIN_TAC =
  let is_read t = match t with
      Comb(Comb(Const("read",_),_),_) -> true | _ -> false in
  let is_copy th =
    let c = concl th in is_eq c && is_read(rand c) in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_copy th then
      FIRST_ASSUM(fun th2 ->
        if is_eq(concl th2) && lhand(concl th2) = rand(concl th) &&
           not(is_read(rand(concl th2)))
        then ASSUME_TAC(TRANS th th2) else NO_TAC)
    else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The table of the ids of the extension types as in                         *)
(* s2n_extension_list_parse_spec.ml from a ghost of its bytes, pure facts,   *)
(* the 32-bit registers, and a run that resolves the branches it stops at.   *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_IDS_BYTE = prove
 (`!pc d i s.
     i < 60
     ==> read (memory :> bytes8(word(pc + d + i))) s =
         word((read (memory :> bytes(word(pc + d),60)) s DIV 2 EXP (8 * i)) MOD
              2 EXP 8)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2
    S2N_CLIENT_HELLO_PARSE_RAW_READ_BYTESN))]
  THEN REWRITE_TAC[ADD_ASSOC] THEN
  SUBST1_TAC(ISPECL [`pc + d:num`; `i:num`] (INST_TYPE [`:64`,`:N`] WORD_ADD))
  THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`word(pc + d):int64`; `60`; `i:num`; `1`; `s:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_READ_SUB) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 60 ==> i + 1 <= 60`; MULT_CLAUSES]);;

let S2N_CLIENT_HELLO_PARSE_RAW_IDS_PURE = prove
 (`!pc s.
     (!i. i < 60
          ==> read (memory :> bytes8(word(pc + data_s2n_extension_ianas_to_ids
                                          + i))) s =
              word(s2n_extension_id_gcc13_O2(word i)))
     ==> !i. i < 60
             ==> word((read (memory :> bytes(word(pc +
                         data_s2n_extension_ianas_to_ids),60)) s
                       DIV 2 EXP (8 * i)) MOD 2 EXP 8):byte =
                 word(s2n_extension_id_gcc13_O2(word i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM S2N_CLIENT_HELLO_PARSE_RAW_IDS_BYTE]);;

let S2N_CLIENT_HELLO_PARSE_RAW_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_CLIENT_HELLO_PARSE_RAW_WREG_TAC sname reg v =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                       [reg; s]), v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    ASM_SIMP_TAC[S2N_CLIENT_HELLO_PARSE_RAW_ZX16];
    ALL_TAC];;

let S2N_CLIENT_HELLO_PARSE_RAW_RUN_ALL_TAC run ths =
  let pcr = `read PC:armstate->int64` in
  let rec loop n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(pcr,rand w) in
      let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      if rand(concl th) = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC ths THEN loop (n - 1)) in
  loop 8;;

(* ------------------------------------------------------------------------- *)
(* Small facts: the pointers into the stack are not NULL, values of 32-bit   *)
(* words, the condition HI after a comparison with an immediate, and the     *)
(* copy of the raw_message blob into the local stuffer.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_SP_NONZERO = prove
 (`!sp:int64.
     352 <= val(word_add sp (word 352))
     ==> ~(val(word_add sp (word 302)) = 0) /\
         ~(val(word_add sp (word 303)) = 0) /\
         ~(val(word_add sp (word 304)) = 0) /\
         ~(val(word_add sp (word 310)) = 0) /\
         ~(val(word_add sp (word 312)) = 0)`,
  GEN_TAC THEN MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REPEAT STRIP_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SIMP_TAC[MOD_ADD_CASES; ARITH_RULE `352 < 18446744073709551616`;
           ARITH_RULE `302 < 18446744073709551616`;
           ARITH_RULE `303 < 18446744073709551616`;
           ARITH_RULE `304 < 18446744073709551616`;
           ARITH_RULE `310 < 18446744073709551616`;
           ARITH_RULE `312 < 18446744073709551616`] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_VAL32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN SIMP_TAC[MOD_LT]);;

let S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS = prove
 (`val(word 0:int32) = 0 /\ val(word 1:int32) = 1 /\ val(word 2:int32) = 2 /\
   val(word 32:int32) = 32 /\ val(word 34:int32) = 34 /\
   val(word 35:int32) = 35`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CLIENT_HELLO_PARSE_RAW_VAL_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_ZX16_VAL = prove
 (`!n. n < 65536 ==> val(word_zx(word n:int16):int32) = n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word n:int16) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_ZX; DIMINDEX_16; DIMINDEX_32; ARITH_RULE `16 <= 32`]);;

let S2N_CLIENT_HELLO_PARSE_RAW_HI = prove
 (`!n (b:int32).
     n < 2 EXP 32
     ==> ((&n - &(val b):int = &(val(word_sub (word n) b)) /\
           ~(val(word_sub (word n) b) = 0)) <=> val b < n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word n:int32`; `b:int32`] S2N_WORD_HI_LEMMA) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_CLIENT_HELLO_PARSE_RAW_HI_IMM = prove
 (`!(a:int32) n.
     n < 2 EXP 32
     ==> ((&(val a) - &n:int = &(val(word_sub a (word n))) /\
           ~(val(word_sub a (word n)) = 0)) <=> n < val a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word n:int32`] S2N_WORD_HI_LEMMA) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_CLIENT_HELLO_PARSE_RAW_UNWIND = prove
 (`!P (a:tls_client_hello) (b:byte list).
     (!h rest. SOME(a,b) = SOME(h,rest) ==> P h rest) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_COPY_TAC =
  FIRST_X_ASSUM(fun th1 ->
    if concl th1 =
       `read (memory :> bytes(word_add stackpointer (word 312),24)) s13 =
        blob`
    then FIRST_ASSUM(fun th2 ->
      if concl th2 = `read (memory :> bytes(ch,24)) s13 = blob`
      then STRIP_ASSUME_TAC
            (CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                       DEPTH_CONV NUM_ADD_CONV)
              (MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_COPY24
                (TRANS th1 (SYM th2))))
      else NO_TAC)
    else NO_TAC) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_CHAIN_TAC;;

(* ------------------------------------------------------------------------- *)
(* The decoder and its error in stages, and the stages at the checks of the  *)
(* code: the message shorter than 35 bytes (START) or not (BEGIN), and the   *)
(* session id (R), the cipher suites (S) and the compression methods (C)     *)
(* failing or decoded.                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_client_hello_parse_raw_after_m = new_definition
 `s2n_client_hello_parse_raw_after_m v r s c m l5 =
    if LENGTH l5 < 2 then SOME(ClientHello v r s c m NONE,l5)
    else tls_bind (s2n_get_extension_list_gcc13_O2 l5) (\es l6.
         SOME(ClientHello v r s c m (SOME es),l6))`;;

let s2n_client_hello_parse_raw_after_c = new_definition
 `s2n_client_hello_parse_raw_after_c v r s c l4 =
    tls_bind (tls_get_vector 1 0 (2 EXP 8 - 1) l4)
     (\m l5. s2n_client_hello_parse_raw_after_m v r s c m l5)`;;

let s2n_client_hello_parse_raw_after_s = new_definition
 `s2n_client_hello_parse_raw_after_s v r s l3 =
    tls_bind (tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 l3)
     (\c l4. s2n_client_hello_parse_raw_after_c v r s c l4)`;;

let s2n_client_hello_parse_raw_after_r = new_definition
 `s2n_client_hello_parse_raw_after_r v r l2 =
    tls_bind (tls_get_vector 1 0 32 l2)
     (\s l3. s2n_client_hello_parse_raw_after_s v r s l3)`;;

let s2n_client_hello_parse_raw_err_c = new_definition
 `s2n_client_hello_parse_raw_err_c l4 =
    if l4 = [] then S2N_ERR_STUFFER_OUT_OF_DATA
    else s2n_client_hello_on_error_gcc13_O2
          (tls_get_vector 1 0 (2 EXP 8 - 1) l4)
          S2N_ERR_BAD_MESSAGE (\(m:byte list) l5.
         if s2n_extension_list_duplicate_gcc13_O2 l5
         then S2N_ERR_DUPLICATE_EXTENSION
         else S2N_ERR_BAD_MESSAGE)`;;

let s2n_client_hello_parse_raw_err_s = new_definition
 `s2n_client_hello_parse_raw_err_s l3 =
    if LENGTH l3 < 2 then S2N_ERR_STUFFER_OUT_OF_DATA
    else s2n_client_hello_on_error_gcc13_O2
          (tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 l3)
          S2N_ERR_BAD_MESSAGE
          (\(c:int16 list) l4. s2n_client_hello_parse_raw_err_c l4)`;;

let s2n_client_hello_parse_raw_err_r = new_definition
 `s2n_client_hello_parse_raw_err_r l2 =
    s2n_client_hello_on_error_gcc13_O2 (tls_get_vector 1 0 32 l2)
     S2N_ERR_BAD_MESSAGE
     (\(s:byte list) l3. s2n_client_hello_parse_raw_err_s l3)`;;

let S2N_CLIENT_HELLO_PARSE_RAW_GET = prove
 (`!l. s2n_get_client_hello_gcc13_O2 l =
       tls_bind (tls_get_u16 l) (\v l1.
       tls_bind (tls_get_bytes 32 l1) (\r l2.
       s2n_client_hello_parse_raw_after_r v r l2))`,
  REWRITE_TAC[s2n_get_client_hello_gcc13_O2;
              s2n_client_hello_parse_raw_after_r;
              s2n_client_hello_parse_raw_after_s;
              s2n_client_hello_parse_raw_after_c;
              s2n_client_hello_parse_raw_after_m]);;

let S2N_CLIENT_HELLO_PARSE_RAW_ERROR = prove
 (`!l. s2n_client_hello_error_gcc13_O2 l =
       if LENGTH l < 35 then S2N_ERR_STUFFER_OUT_OF_DATA
       else s2n_client_hello_parse_raw_err_r (SUB_LIST(34,LENGTH l - 34) l)`,
  REWRITE_TAC[s2n_client_hello_error_gcc13_O2;
              s2n_client_hello_parse_raw_err_r;
              s2n_client_hello_parse_raw_err_s;
              s2n_client_hello_parse_raw_err_c]);;

let S2N_CLIENT_HELLO_PARSE_RAW_GET_VECTOR1 = prove
 (`!lo hi t.
     ~(t = [])
     ==> tls_get_vector 1 lo hi t =
         if lo <= val(HD t) /\ val(HD t) <= hi /\ 1 + val(HD t) <= LENGTH t
         then SOME(SUB_LIST(1,val(HD t)) t,
                   SUB_LIST(1 + val(HD t),LENGTH t - (1 + val(HD t))) t)
         else NONE`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `t:byte list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; LENGTH] THEN
  REWRITE_TAC[tls_get_vector; tls_get_uint; tls_get_bytes; LENGTH;
              ARITH_RULE `1 <= SUC n`; tls_bind] THEN
  REWRITE_TAC[num_CONV `1`; SUB_LIST_CLAUSES; SUC_SUB1] THEN
  REWRITE_TAC[tls_num; REVERSE; APPEND; num_of_bytelist; MULT_CLAUSES;
              ADD_CLAUSES] THEN
  REWRITE_TAC[SUB_LIST_LENGTH; LE_SUC; SUB_LIST_CLAUSES; SUB_SUC] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_GET_U16_PREFIX = prove
 (`!t. 2 <= LENGTH t
       ==> tls_get_u16 t =
           SOME(word(tls_num(SUB_LIST(0,2) t)):int16,
                SUB_LIST(2,LENGTH t - 2) t)`,
  REWRITE_TAC[tls_get_u16; tls_get_bytes] THEN SIMP_TAC[tls_bind]);;

let S2N_CLIENT_HELLO_PARSE_RAW_LENGTH_U16S = prove
 (`!c. LENGTH(tls_list tls_u16 c) = 2 * LENGTH c`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16]
  THEN ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_U16S = prove
 (`!n b. LENGTH b = 2 * n ==> ?c. LENGTH c = n /\ tls_list tls_u16 c = b`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `[]:int16 list` THEN ASM_REWRITE_TAC[LENGTH; TLS_LIST_CLAUSES];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `b:byte list` S2N_CLIENT_HELLO_PARSE_RAW_GET_U16_PREFIX) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_U16] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUB_LIST(2,LENGTH b - 2) (b:byte list)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int16 list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CONS (word(tls_num(SUB_LIST(0,2) b)):int16) c` THEN
  REWRITE_TAC[LENGTH; TLS_LIST_CLAUSES] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_CS_DECODES =
  REWRITE_RULE[tls_decodes]
   (MATCH_MP TLS_DECODES_GET_U16_LIST
     (ARITH_RULE `2 EXP 16 - 2 < 256 EXP 2`));;

let S2N_CLIENT_HELLO_PARSE_RAW_CS_SOME = prove
 (`!t c r.
     tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 t = SOME(c,r)
     ==> tls_num(SUB_LIST(0,2) t) = 2 * LENGTH c /\
         2 <= 2 * LENGTH c /\
         t = APPEND (SUB_LIST(0,2) t) (APPEND (tls_list tls_u16 c) r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_CS_DECODES] THEN
  REWRITE_TAC[tls_bounded; tls_vector; S2N_CLIENT_HELLO_PARSE_RAW_LENGTH_U16S;
              GSYM APPEND_ASSOC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `SUB_LIST(0,2) t = tls_uint 2 (2 * LENGTH(c:int16 list))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`tls_uint 2 (2 * LENGTH(c:int16 list))`;
                   `APPEND (tls_list tls_u16 c) r`; `2`]
      SUB_LIST_APPEND_LEFT) THEN
    REWRITE_TAC[LENGTH_TLS_UINT; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUB_LIST_REFL THEN REWRITE_TAC[LENGTH_TLS_UINT; LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TLS_NUM_TLS_UINT] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_CS_NONE = prove
 (`!t. 2 <= LENGTH t /\
       (tls_num(SUB_LIST(0,2) t) = 0 \/ ODD(tls_num(SUB_LIST(0,2) t)) \/
        LENGTH t < 2 + tls_num(SUB_LIST(0,2) t))
       ==> tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 t = NONE`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(TAUT `(~q ==> ~p) ==> p ==> q`) THEN
  MP_TAC(ISPEC `tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 t`
    (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_CS_SOME) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o AP_TERM `LENGTH:byte list->num`))) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_CLIENT_HELLO_PARSE_RAW_LENGTH_U16S;
              LENGTH_SUB_LIST; GSYM NOT_EVEN; EVEN_DOUBLE] THEN
  ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_CS_OK = prove
 (`!t. 2 <= LENGTH t /\ ~(tls_num(SUB_LIST(0,2) t) = 0) /\
       EVEN(tls_num(SUB_LIST(0,2) t)) /\
       2 + tls_num(SUB_LIST(0,2) t) <= LENGTH t
       ==> ?c. 2 * LENGTH c = tls_num(SUB_LIST(0,2) t) /\
               tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 t =
               SOME(c,SUB_LIST(2 + tls_num(SUB_LIST(0,2) t),
                               LENGTH t - (2 + tls_num(SUB_LIST(0,2) t))) t)`,
  GEN_TAC THEN ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (t:byte list))` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m:num` o REWRITE_RULE[EVEN_EXISTS]) THEN
  MP_TAC(ISPECL [`m:num`; `SUB_LIST(2,n) (t:byte list)`]
    S2N_CLIENT_HELLO_PARSE_RAW_U16S) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int16 list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:int16 list` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_CS_DECODES] THEN
  REWRITE_TAC[tls_bounded; tls_vector; S2N_CLIENT_HELLO_PARSE_RAW_LENGTH_U16S;
              GSYM APPEND_ASSOC] THEN
  SUBGOAL_THEN `n < 65536` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    W(MP_TAC o PART_MATCH lhand TLS_NUM_BOUND o lhand o snd) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN
    SUBGOAL_THEN `MIN 2 (LENGTH(t:byte list) - 0) = 2` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m /\ m < 32768` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tls_uint 2 (2 * LENGTH(c:int16 list)) = SUB_LIST(0,2) t`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `2 * LENGTH(c:int16 list) = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "n" THEN
    SUBGOAL_THEN `LENGTH(SUB_LIST(0,2) (t:byte list)) = 2` MP_TAC THENL
     [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[TLS_UINT_TLS_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_SPLIT3 THEN ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_START = prove
 (`!l. LENGTH l < 35
       ==> s2n_get_client_hello_gcc13_O2 l = NONE /\
           s2n_client_hello_error_gcc13_O2 l = S2N_ERR_STUFFER_OUT_OF_DATA`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_ERROR] THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_GET] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THENL
   [ASM_REWRITE_TAC[tls_get_u16; tls_get_bytes; GSYM NOT_LT; tls_bind];
    ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_CLIENT_HELLO_PARSE_RAW_GET_U16_PREFIX;
               ARITH_RULE `~(n < 2) ==> 2 <= n`; tls_bind] THEN
  REWRITE_TAC[tls_get_bytes; LENGTH_SUB_LIST] THEN
  COND_CASES_TAC THEN REWRITE_TAC[tls_bind] THEN
  REWRITE_TAC[s2n_client_hello_parse_raw_after_r; tls_get_vector;
              tls_get_uint; tls_get_bytes; LENGTH_SUB_LIST] THEN
  COND_CASES_TAC THEN REWRITE_TAC[tls_bind] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  UNDISCH_TAC `LENGTH(l:byte list) < 35` THEN ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_BEGIN = prove
 (`!l. 35 <= LENGTH l
       ==> s2n_get_client_hello_gcc13_O2 l =
           s2n_client_hello_parse_raw_after_r
            (word(tls_num(SUB_LIST(0,2) l))) (SUB_LIST(2,32) l)
            (SUB_LIST(34,LENGTH l - 34) l) /\
           s2n_client_hello_error_gcc13_O2 l =
           s2n_client_hello_parse_raw_err_r (SUB_LIST(34,LENGTH l - 34) l)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_ERROR; GSYM NOT_LE] THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_GET] THEN
  ASM_SIMP_TAC[S2N_CLIENT_HELLO_PARSE_RAW_GET_U16_PREFIX;
               ARITH_RULE `35 <= n ==> 2 <= n`; tls_bind] THEN
  REWRITE_TAC[tls_get_bytes; LENGTH_SUB_LIST] THEN
  SUBGOAL_THEN `32 <= MIN (LENGTH(l:byte list) - 2) (LENGTH l - 2)`
   (fun th -> REWRITE_TAC[th; tls_bind]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `MIN (LENGTH(l:byte list) - 2) (LENGTH l - 2) = LENGTH l - 2`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  BINOP_TAC THENL
   [MP_TAC(ISPECL [`l:byte list`; `2`; `LENGTH(l:byte list) - 2`; `0`; `32`]
      S2N_CLIENT_HELLO_PARSE_RAW_SUB_LIST_SUB_LIST) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ADD_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(l:byte list) - 2 - 32 = LENGTH l - 34` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:byte list`; `2`; `LENGTH(l:byte list) - 2`; `32`;
                 `LENGTH(l:byte list) - 34`]
    S2N_CLIENT_HELLO_PARSE_RAW_SUB_LIST_SUB_LIST) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 + 32 = 34`]);;

let S2N_CLIENT_HELLO_PARSE_RAW_R_FAIL = prove
 (`!v r t.
     ~(t = []) /\ (32 < val(HD t) \/ LENGTH t < 1 + val(HD t))
     ==> s2n_client_hello_parse_raw_after_r v r t = NONE /\
         s2n_client_hello_parse_raw_err_r t = S2N_ERR_BAD_MESSAGE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[s2n_client_hello_parse_raw_after_r;
               s2n_client_hello_parse_raw_err_r;
               S2N_CLIENT_HELLO_PARSE_RAW_GET_VECTOR1] THEN
  (COND_CASES_TAC THENL
    [ASM_ARITH_TAC;
     REWRITE_TAC[tls_bind; s2n_client_hello_on_error_gcc13_O2]]));;

let S2N_CLIENT_HELLO_PARSE_RAW_R_OK = prove
 (`!v r t.
     ~(t = []) /\ val(HD t) <= 32 /\ 1 + val(HD t) <= LENGTH t
     ==> s2n_client_hello_parse_raw_after_r v r t =
         s2n_client_hello_parse_raw_after_s v r (SUB_LIST(1,val(HD t)) t)
          (SUB_LIST(1 + val(HD t),LENGTH t - (1 + val(HD t))) t) /\
         s2n_client_hello_parse_raw_err_r t =
         s2n_client_hello_parse_raw_err_s
          (SUB_LIST(1 + val(HD t),LENGTH t - (1 + val(HD t))) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[s2n_client_hello_parse_raw_after_r;
               s2n_client_hello_parse_raw_err_r;
               S2N_CLIENT_HELLO_PARSE_RAW_GET_VECTOR1; LE_0] THEN
  REWRITE_TAC[tls_bind; s2n_client_hello_on_error_gcc13_O2]);;

let S2N_CLIENT_HELLO_PARSE_RAW_S_SHORT = prove
 (`!v r s t.
     LENGTH t < 2
     ==> s2n_client_hello_parse_raw_after_s v r s t = NONE /\
         s2n_client_hello_parse_raw_err_s t = S2N_ERR_STUFFER_OUT_OF_DATA`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[s2n_client_hello_parse_raw_err_s] THEN
  REWRITE_TAC[s2n_client_hello_parse_raw_after_s; tls_get_vector_of;
              tls_get_vector; tls_get_uint; tls_get_bytes] THEN
  ASM_REWRITE_TAC[GSYM NOT_LT; tls_bind]);;

let S2N_CLIENT_HELLO_PARSE_RAW_S_FAIL = prove
 (`!v r s t.
     2 <= LENGTH t /\
     (tls_num(SUB_LIST(0,2) t) = 0 \/ ODD(tls_num(SUB_LIST(0,2) t)) \/
      LENGTH t < 2 + tls_num(SUB_LIST(0,2) t))
     ==> s2n_client_hello_parse_raw_after_s v r s t = NONE /\
         s2n_client_hello_parse_raw_err_s t = S2N_ERR_BAD_MESSAGE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_CS_NONE) THEN
  ASM_REWRITE_TAC[s2n_client_hello_parse_raw_after_s;
                  s2n_client_hello_parse_raw_err_s; GSYM NOT_LE] THEN
  REWRITE_TAC[tls_bind; s2n_client_hello_on_error_gcc13_O2]);;

let S2N_CLIENT_HELLO_PARSE_RAW_S_OK = prove
 (`!v r s t.
     2 <= LENGTH t /\ ~(tls_num(SUB_LIST(0,2) t) = 0) /\
     EVEN(tls_num(SUB_LIST(0,2) t)) /\
     2 + tls_num(SUB_LIST(0,2) t) <= LENGTH t
     ==> ?c. 2 * LENGTH c = tls_num(SUB_LIST(0,2) t) /\
             s2n_client_hello_parse_raw_after_s v r s t =
             s2n_client_hello_parse_raw_after_c v r s c
              (SUB_LIST(2 + tls_num(SUB_LIST(0,2) t),
                        LENGTH t - (2 + tls_num(SUB_LIST(0,2) t))) t) /\
             s2n_client_hello_parse_raw_err_s t =
             s2n_client_hello_parse_raw_err_c
              (SUB_LIST(2 + tls_num(SUB_LIST(0,2) t),
                        LENGTH t - (2 + tls_num(SUB_LIST(0,2) t))) t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:int16 list` STRIP_ASSUME_TAC o
    MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_CS_OK) THEN
  EXISTS_TAC `c:int16 list` THEN
  ASM_REWRITE_TAC[s2n_client_hello_parse_raw_after_s;
                  s2n_client_hello_parse_raw_err_s; GSYM NOT_LE] THEN
  REWRITE_TAC[tls_bind; s2n_client_hello_on_error_gcc13_O2]);;

let S2N_CLIENT_HELLO_PARSE_RAW_C_EMPTY = prove
 (`!v r s c.
     s2n_client_hello_parse_raw_after_c v r s c [] = NONE /\
     s2n_client_hello_parse_raw_err_c [] = S2N_ERR_STUFFER_OUT_OF_DATA`,
  REWRITE_TAC[s2n_client_hello_parse_raw_after_c;
              s2n_client_hello_parse_raw_err_c] THEN
  REWRITE_TAC[tls_get_vector; tls_get_uint; tls_get_bytes; LENGTH;
              ARITH_RULE `~(1 <= 0)`; tls_bind]);;

let S2N_CLIENT_HELLO_PARSE_RAW_C_FAIL = prove
 (`!v r s c t.
     ~(t = []) /\ LENGTH t < 1 + val(HD t)
     ==> s2n_client_hello_parse_raw_after_c v r s c t = NONE /\
         s2n_client_hello_parse_raw_err_c t = S2N_ERR_BAD_MESSAGE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[s2n_client_hello_parse_raw_after_c;
               s2n_client_hello_parse_raw_err_c;
               S2N_CLIENT_HELLO_PARSE_RAW_GET_VECTOR1] THEN
  (COND_CASES_TAC THENL
    [ASM_ARITH_TAC;
     REWRITE_TAC[tls_bind; s2n_client_hello_on_error_gcc13_O2]]));;

let S2N_CLIENT_HELLO_PARSE_RAW_C_OK = prove
 (`!v r s c t.
     ~(t = []) /\ 1 + val(HD t) <= LENGTH t
     ==> s2n_client_hello_parse_raw_after_c v r s c t =
         s2n_client_hello_parse_raw_after_m v r s c
          (SUB_LIST(1,val(HD t)) t)
          (SUB_LIST(1 + val(HD t),LENGTH t - (1 + val(HD t))) t) /\
         s2n_client_hello_parse_raw_err_c t =
         (if s2n_extension_list_duplicate_gcc13_O2
               (SUB_LIST(1 + val(HD t),LENGTH t - (1 + val(HD t))) t)
          then S2N_ERR_DUPLICATE_EXTENSION else S2N_ERR_BAD_MESSAGE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(HD t:byte) <= 2 EXP 8 - 1` ASSUME_TAC THENL
   [MP_TAC(ISPEC `HD t:byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[s2n_client_hello_parse_raw_after_c;
               s2n_client_hello_parse_raw_err_c;
               S2N_CLIENT_HELLO_PARSE_RAW_GET_VECTOR1; LE_0] THEN
  REWRITE_TAC[tls_bind; s2n_client_hello_on_error_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* The comparison with tls_decode tls_get_client_hello (RFC 8446, 4.1.2):    *)
(* the two decoders read the same fields, but tls_get_client_hello requires  *)
(* at least one compression method, at least 8 bytes of extensions (if any)  *)
(* and nothing left, while s2n_get_client_hello_gcc13_O2 requires the        *)
(* supported types of the extensions to be distinct.                         *)
(* S2N_CLIENT_HELLO_PARSE_RAW_RFC: (1) a ClientHello that the function       *)
(* accepts is accepted by tls_decode tls_get_client_hello exactly when       *)
(* nothing is left, the compression methods are not empty and the            *)
(* extensions, if any, have at least 8 bytes; (2) a ClientHello that         *)
(* tls_decode tls_get_client_hello accepts is accepted by the function, with *)
(* nothing left, exactly when the supported types of its extensions are      *)
(* distinct.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_VECTOR_LO = prove
 (`!k lo hi l x r.
     hi < 256 EXP k
     ==> (tls_get_vector k lo hi l = SOME(x,r) <=>
          tls_get_vector k 0 hi l = SOME(x,r) /\ lo <= LENGTH x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[tls_decodes]
    (MATCH_MP TLS_DECODES_GET_VECTOR th)]) THEN
  REWRITE_TAC[tls_bounded; LE_0] THEN MESON_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_EXTENSIONS_LO = prove
 (`!lo l es r.
     tls_get_extensions lo (2 EXP 16 - 1) l = SOME(es,r) <=>
     tls_get_extensions 0 (2 EXP 16 - 1) l = SOME(es,r) /\
     lo <= LENGTH(tls_list tls_extension es)`,
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
   (MATCH_MP TLS_DECODES_GET_EXTENSIONS
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`))] THEN
  REWRITE_TAC[tls_extensions_wf; tls_bounded; LE_0] THEN MESON_TAC[]);;

let s2n_client_hello_parse_raw_rfc_after_c = new_definition
 `s2n_client_hello_parse_raw_rfc_after_c v r s c l4 =
    tls_bind (tls_get_vector 1 1 (2 EXP 8 - 1) l4) (\m l5.
    if l5 = [] then SOME(ClientHello v r s c m NONE,l5)
    else tls_bind (tls_get_extensions 8 (2 EXP 16 - 1) l5) (\es l6.
         SOME(ClientHello v r s c m (SOME es),l6)))`;;

let S2N_CLIENT_HELLO_PARSE_RAW_CHAINS = prove
 (`(!l. s2n_get_client_hello_gcc13_O2 l =
        tls_bind (tls_get_u16 l) (\v l1.
        tls_bind (tls_get_bytes 32 l1) (\r l2.
        tls_bind (tls_get_vector 1 0 32 l2) (\s l3.
        tls_bind (tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 l3) (\c l4.
        s2n_client_hello_parse_raw_after_c v r s c l4))))) /\
   (!l. tls_get_client_hello l =
        tls_bind (tls_get_u16 l) (\v l1.
        tls_bind (tls_get_bytes 32 l1) (\r l2.
        tls_bind (tls_get_vector 1 0 32 l2) (\s l3.
        tls_bind (tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 l3) (\c l4.
        s2n_client_hello_parse_raw_rfc_after_c v r s c l4)))))`,
  REWRITE_TAC[s2n_get_client_hello_gcc13_O2; tls_get_client_hello;
              s2n_client_hello_parse_raw_after_c;
              s2n_client_hello_parse_raw_after_m;
              s2n_client_hello_parse_raw_rfc_after_c]);;

let S2N_CLIENT_HELLO_PARSE_RAW_UNWIND2 = prove
 (`!(a:A) (b:B) P Q.
     (?x r0. ((a = x /\ b = r0) /\ P x) /\ Q x r0) <=> P a /\ Q a b`,
  MESON_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_RFC_C = prove
 (`!v r s c l4 m e rest.
     s2n_client_hello_parse_raw_after_c v r s c l4 =
     SOME(ClientHello v r s c m e,rest)
     ==> (s2n_client_hello_parse_raw_rfc_after_c v r s c l4 =
          SOME(ClientHello v r s c m e,[]) <=>
          rest = [] /\ ~(m = []) /\
          !es. e = SOME es ==> 8 <= LENGTH(tls_list tls_extension es))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_client_hello_parse_raw_after_c;
              s2n_client_hello_parse_raw_rfc_after_c; TLS_BIND_EQ_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `l5:byte list`
    STRIP_ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_VECTOR_LO
    (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`)] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_UNWIND2] THEN
  UNDISCH_TAC `s2n_client_hello_parse_raw_after_m v r s c m1 l5 =
               SOME(ClientHello v r s c m e,rest)` THEN
  REWRITE_TAC[s2n_client_hello_parse_raw_after_m] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; option_INJ; PAIR_EQ;
              injectivity "tls_client_hello"; injectivity "option"] THENL
   [DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_CASES_TAC `l5:byte list = []` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[option_DISTINCT; GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
      REWRITE_TAC[tls_get_extensions; tls_get_vector_of; tls_get_vector;
                  tls_get_uint; tls_get_bytes] THEN
      ASM_REWRITE_TAC[GSYM NOT_LT; tls_bind; option_DISTINCT]];
    DISCH_THEN(X_CHOOSE_THEN `es:tls_exts` (X_CHOOSE_THEN `r0:byte list`
      (CONJUNCTS_THEN2 MP_TAC
        (REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM))))) THEN
    REWRITE_TAC[s2n_get_extension_list_gcc13_O2] THEN
    ASM_REWRITE_TAC[TLS_BIND_EQ_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `es1:tls_exts` (X_CHOOSE_THEN `r1:byte list`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_cond(lhs(concl th)))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(l5:byte list = [])` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[TLS_BIND_EQ_SOME;
                    SPEC `8` S2N_CLIENT_HELLO_PARSE_RAW_EXTENSIONS_LO;
                    option_INJ; PAIR_EQ; injectivity "tls_client_hello";
                    injectivity "option"] THEN
    REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_UNWIND2; GSYM LENGTH_EQ_NIL] THEN
    MESON_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`]]);;

let S2N_CLIENT_HELLO_PARSE_RAW_RFC_C2 = prove
 (`!v r s c l4 h.
     s2n_client_hello_parse_raw_rfc_after_c v r s c l4 = SOME(h,[])
     ==> s2n_client_hello_parse_raw_after_c v r s c l4 =
         if !m es. h = ClientHello v r s c m (SOME es)
                   ==> s2n_extensions_distinct_gcc13_O2 es
         then SOME(h,[]) else NONE`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_client_hello_parse_raw_rfc_after_c; TLS_BIND_EQ_SOME] THEN
  ONCE_REWRITE_TAC[MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_VECTOR_LO
    (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`)] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:byte list` (X_CHOOSE_THEN `l5:byte list`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  ASM_REWRITE_TAC[s2n_client_hello_parse_raw_after_c; tls_bind;
                  s2n_client_hello_parse_raw_after_m] THEN
  ASM_CASES_TAC `l5:byte list = []` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ; LENGTH; ARITH_RULE `0 < 2`] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[injectivity "tls_client_hello"; option_DISTINCT];
    ALL_TAC] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME;
              SPEC `8` S2N_CLIENT_HELLO_PARSE_RAW_EXTENSIONS_LO;
              option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `es:tls_exts` (X_CHOOSE_THEN `l6:byte list`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `~(LENGTH(l5:byte list) < 2)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
      `tls_get_extensions`)) (concl th))) THEN
    REWRITE_TAC[REWRITE_RULE[tls_decodes]
     (MATCH_MP TLS_DECODES_GET_EXTENSIONS
       (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`))] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[tls_extensions; tls_vector; LENGTH_APPEND; LENGTH_TLS_UINT;
                LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_get_extension_list_gcc13_O2; tls_bind] THEN
  REWRITE_TAC[injectivity "tls_client_hello"; injectivity "option"] THEN
  REWRITE_TAC[MESON[] `(!m' (es':tls_exts). (m:byte list = m' /\ es = es')
                                             ==> P es') <=> P es`]
  THEN COND_CASES_TAC THEN REWRITE_TAC[tls_bind]);;

let S2N_CLIENT_HELLO_PARSE_RAW_AFTER_C_FORM = prove
 (`!v r s c l4 h rest.
     s2n_client_hello_parse_raw_after_c v r s c l4 = SOME(h,rest)
     ==> ?m e. h = ClientHello v r s c m e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_client_hello_parse_raw_after_c; TLS_BIND_EQ_SOME;
              s2n_client_hello_parse_raw_after_m] THEN
  STRIP_TAC THEN POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_RFC_AFTER_C_FORM = prove
 (`!v r s c l4 h rest.
     s2n_client_hello_parse_raw_rfc_after_c v r s c l4 = SOME(h,rest)
     ==> ?m e. h = ClientHello v r s c m e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_client_hello_parse_raw_rfc_after_c; TLS_BIND_EQ_SOME] THEN
  STRIP_TAC THEN POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_RFC = prove
 (`(!l v r s c m e rest.
      s2n_get_client_hello_gcc13_O2 l = SOME(ClientHello v r s c m e,rest)
      ==> (tls_decode tls_get_client_hello l =
           SOME(ClientHello v r s c m e) <=>
           rest = [] /\ ~(m = []) /\
           !es. e = SOME es ==> 8 <= LENGTH(tls_list tls_extension es))) /\
   (!l h. tls_decode tls_get_client_hello l = SOME h
          ==> s2n_get_client_hello_gcc13_O2 l =
              if !v r s c m es. h = ClientHello v r s c m (SOME es)
                                ==> s2n_extensions_distinct_gcc13_O2 es
              then SOME(h,[]) else NONE)`,
  REWRITE_TAC[TLS_DECODE_EQ_SOME; S2N_CLIENT_HELLO_PARSE_RAW_CHAINS] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[TLS_BIND_EQ_SOME]) THEN
  ASM_REWRITE_TAC[tls_bind] THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_AFTER_C_FORM) THEN
    REWRITE_TAC[injectivity "tls_client_hello"] THEN
    DISCH_THEN(X_CHOOSE_THEN `m':byte list`
     (X_CHOOSE_THEN `e':tls_exts option`
       (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC))) THEN
    FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_RFC_C);
    FIRST_ASSUM(MP_TAC o
      MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_RFC_AFTER_C_FORM) THEN
    DISCH_THEN(X_CHOOSE_THEN `m0:byte list`
     (X_CHOOSE_THEN `e0:tls_exts option` SUBST_ALL_TAC)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_RFC_C2) THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[injectivity "tls_client_hello"] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fields: the bytes of the version in the buffer and the internal       *)
(* version number that the code computes (10 times the first byte plus the   *)
(* second, modulo 256), the parts of the message after a field, and the      *)
(* table of the extensions kept by steps that do not write it.               *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_BYTES_OF = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         num_of_bytelist(SUB_LIST(k,m) l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `l:byte list`; `k:num`; `m:num`;
                `s:armstate`] S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN SIMP_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_BYTES2 = prove
 (`!(a:int64) x s.
     read (memory :> bytes(a,2)) s = x
     ==> read (memory :> bytes8 a) s = word(x MOD 256) /\
         read (memory :> bytes8(word_add a (word 1))) s = word(x DIV 256)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x < 65536` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`a:int64`; `2`; `read memory (s:armstate)`]
      READ_BYTES_BOUND) THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN CONV_TAC NUM_REDUCE_CONV
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2
    S2N_CLIENT_HELLO_PARSE_RAW_READ_BYTESN))] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,1) = bytes(word_add p (word 0),1)`] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_CLAUSES] THEN
  SIMP_TAC[S2N_CLIENT_HELLO_PARSE_RAW_READ_SUB; ARITH_RULE `0 + 1 <= 2`;
           ARITH_RULE `1 + 1 <= 2`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_1] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_LT THEN ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_VERSION_ARITH = prove
 (`!a b. (b + 2 * (4 * (a MOD 64) + a)) MOD 256 = (10 * a + b) MOD 256`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:num`; `64`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`a MOD 64`,`r:num`) THEN SPEC_TAC(`a DIV 64`,`q:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `10 * (q * 64 + r) + b = (2 * q) * 256 + (b + 2 * (4 * r + (q * 64 + r)))`
  SUBST1_TAC THENL [ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]]);;

let S2N_CLIENT_HELLO_PARSE_RAW_VERSION = prove
 (`!(x0:byte) (x1:byte).
     word_zx(word_add (word_zx x1:int32)
              (word_shl (word_add (word_shl (word_subword (word_zx x0:int32)
                                                          (0,6):int32) 2)
                                  (word_zx x0)) 1)):byte =
     word(10 * val x0 + val x1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD_SUBWORD;
              VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x0:byte` VAL_BOUND) THEN MP_TAC(ISPEC `x1:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`val(x0:byte)`,`a:num`) THEN SPEC_TAC(`val(x1:byte)`,`b:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a MOD 64 < 64` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `a MOD 4294967296 = a /\ b MOD 4294967296 = b /\
    (4 * a MOD 64) MOD 4294967296 = 4 * a MOD 64 /\
    (4 * a MOD 64 + a) MOD 4294967296 = 4 * a MOD 64 + a /\
    (2 * (4 * a MOD 64 + a)) MOD 4294967296 = 2 * (4 * a MOD 64 + a) /\
    (b + 2 * (4 * a MOD 64 + a)) MOD 4294967296 = b + 2 * (4 * a MOD 64 + a)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[DIV_1; S2N_CLIENT_HELLO_PARSE_RAW_VERSION_ARITH]);;

let S2N_CLIENT_HELLO_PARSE_RAW_VERSION_VAL = prove
 (`!b. LENGTH b = 2
       ==> word(10 * val(word(num_of_bytelist b MOD 256):byte) +
                val(word(num_of_bytelist b DIV 256):byte)):byte =
           word(10 * (val(word(tls_num b):int16) DIV 256) +
                val(word(tls_num b):int16) MOD 256)`,
  GEN_TAC THEN REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_LENGTH_EQ_2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND; MULT_CLAUSES;
              ADD_CLAUSES] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(val(y:byte) + 256 * val(x:byte)):int16) =
                val y + 256 * val x`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(val(x:byte) + 256 * val(y:byte)) MOD 256 = val x /\
    (val x + 256 * val y) DIV 256 = val y /\
    (val y + 256 * val x) DIV 256 = val x /\
    (val y + 256 * val x) MOD 256 = val y`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `val(y:byte)`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(x:byte)`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(y:byte)`;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `val(x:byte)`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_VAL]);;

let S2N_CLIENT_HELLO_PARSE_RAW_VERSION_TAC =
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,2) (l:byte list)) = 2` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(val(msz:int32) < 2)`; `LENGTH(l:byte list) = val(msz:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun lth ->
    if concl lth = `LENGTH(SUB_LIST(0,2) (l:byte list)) = 2` then
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c &&
         (try rator(lhand c) =
              `read (memory :> bytes8(word_add ch (word 832)))`
          with Failure _ -> false)
      then
        let th1 = CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64])) th in
        let th2 = REWRITE_RULE[S2N_CLIENT_HELLO_PARSE_RAW_VERSION] th1 in
        ASSUME_TAC(REWRITE_RULE
          [MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_VERSION_VAL lth] th2)
      else NO_TAC)
    else NO_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_DROP = prove
 (`!(md:int64) off n t k s.
     read (memory :> bytelist(word_add md (word off),n)) s = t /\ k <= n
     ==> read (memory :> bytelist(word_add md (word(off + k)),n - k)) s =
         SUB_LIST(k,LENGTH t - k) t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_LENGTH)
  THEN
  MP_TAC(SPECL [`word_add md (word off):int64`; `n:num`; `t:byte list`;
                `k:num`;
                `n - k:num`; `s:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_CLIENT_HELLO_PARSE_RAW_HD8 = prove
 (`!(a:int64) n t s.
     read (memory :> bytelist(a,n)) s = t /\ ~(n = 0)
     ==> read (memory :> bytes8 a) s = HD t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `t:byte list`; `0`; `s:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_BYTES8) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; EL] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_HD16 = prove
 (`!(a:int64) n t s.
     read (memory :> bytelist(a,n)) s = t /\ 2 <= n
     ==> val(word_bytereverse(read (memory :> bytes16 a) s)) =
         tls_num(SUB_LIST(0,2) t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `t:byte list`; `0`; `s:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_BYTES16) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

let S2N_CLIENT_HELLO_PARSE_RAW_ADD_ZX = prove
 (`!k (b:byte). word_add (word k) (word_zx b):int32 = word(k + val b)`,
  REWRITE_TAC[word_zx; WORD_ADD]);;

let S2N_CLIENT_HELLO_PARSE_RAW_SLOT_EQ = prove
 (`!p data e w s s'.
     read (memory :> bytes(p,32)) s' = read (memory :> bytes(p,32)) s
     ==> (s2n_parsed_extension_gcc13_O2 p data e w s' <=>
          s2n_parsed_extension_gcc13_O2 p data e w s)`,
  REWRITE_TAC[FORALL_PAIR_THM; s2n_parsed_extension_gcc13_O2] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_READ_BYTESN] THEN
  GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [MESON[WORD_ADD_0] `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  SUBGOAL_THEN
   `!k m. k + m <= 32
          ==> read (memory :> bytes(word_add p (word k),m)) s' =
              read (memory :> bytes(word_add p (word k),m)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_READ_SUB_EQ THEN
    EXISTS_TAC `32` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `0 + 8 <= 32 /\ 8 + 4 <= 32 /\ 12 + 4 <= 32 /\
                           16 + 1 <= 32 /\ 24 + 2 <= 32 /\ 26 + 2 <= 32 /\
                           28 + 1 <= 32`]);;

let S2N_CLIENT_HELLO_PARSE_RAW_INDEX_LE = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; LE_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0; LE_SUC]);;

let S2N_CLIENT_HELLO_PARSE_RAW_ID_LE = prove
 (`!t. s2n_extension_id_gcc13_O2 t <= 21`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(SPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_CLIENT_HELLO_PARSE_RAW_INDEX_LE) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN REWRITE_TAC[]);;

let S2N_CLIENT_HELLO_PARSE_RAW_TABLE_EQ = prove
 (`!list base es s s'.
     read (memory :> bytes(list,704)) s' = read (memory :> bytes(list,704)) s
     ==> (s2n_parsed_extensions_list_gcc13_O2 list base es s' <=>
          s2n_parsed_extensions_list_gcc13_O2 list base es s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k m. k + m <= 704
          ==> read (memory :> bytes(word_add list (word k),m)) s' =
              read (memory :> bytes(word_add list (word k),m)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_READ_SUB_EQ THEN
    EXISTS_TAC `704` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_parsed_extensions_list_gcc13_O2] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_SLOT_EQ THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPEC `FST(EL j (es:tls_exts))`
      S2N_CLIENT_HELLO_PARSE_RAW_ID_LE) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `k < 21` THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_READ_BYTESN] THEN
  ASM_SIMP_TAC[ARITH_RULE `672 + 8 <= 704 /\ 680 + 4 <= 704 /\
                           684 + 4 <= 704 /\ 688 + 1 <= 704 /\
                           696 + 2 <= 704`]);;

let S2N_CLIENT_HELLO_PARSE_RAW_TABLE_KEEP = prove
 (`!list base es s T.
     s2n_parsed_extensions_list_gcc13_O2 list base es s /\
     read (memory :> bytes(list,704)) s = T
     ==> !s'. read (memory :> bytes(list,704)) s' = T
              ==> s2n_parsed_extensions_list_gcc13_O2 list base es s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s':armstate` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`list:int64`; `base:int64`; `es:tls_exts`; `s:armstate`;
                `s':armstate`] S2N_CLIENT_HELLO_PARSE_RAW_TABLE_EQ) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_extension_list_parse for a decoded list of           *)
(* extensions, without its universal quantifier over the results.            *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_LIST_OK =
  let stmt = S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,imp = strip_forall stmt in
  let h,ens = dest_imp imp in
  let ensc,args = strip_comb ens in
  let q' =
   `\s. read PC s = returnaddress /\ read X0 s = word 0 /\
        read (memory :> bytes32(word_add stuffer (word 24))) s =
        word(val(wc:int32) - LENGTH(r:byte list)) /\
        read (memory :> bytes8(word_add stuffer (word 36))) s =
        word_or (fl:byte) (word 4) /\
        s2n_parsed_extensions_list_gcc13_O2 list
         (word_add bdata
           (word(val(rc:int32) + (if LENGTH(l:byte list) < 2 then 0 else 2))))
         es s` in
  let extra = [`~(stuffer:int64 = word 0)`; `~(list:int64 = word 0)`;
               `s2n_get_extension_list_gcc13_O2 l = SOME(es,r)`] in
  let (vs1,vs2) = chop_list 8 vs in
  let tm = list_mk_forall(vs1 @ [`es:tls_exts`; `r:byte list`] @ vs2,
             mk_imp(list_mk_conj(h::extra),
                    list_mk_comb(ensc,
                                 [el 0 args; el 1 args; q'; el 3 args]))) in
  prove(tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
    X_GEN_TAC `s:armstate` THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The simulation of the calls: the S2N_CLIENT_HELLO_PARSE_RAW_SIM_TAC of    *)
(* each callee and its arguments, for the local stuffer at stackpointer +    *)
(* 312 (stackpointer being the base of the 352 bytes of stack), whose read   *)
(* cursor is at stackpointer + 336; S2N_RUN_TAC with the error reports, and  *)
(* for the failure of s2n_stuffer_erase_and_read_bytes, whose statement      *)
(* allows it to write the 32 bytes after the version even when there are     *)
(* fewer, the simulation of its code (the check of the bytes left).          *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_ERASE_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_hello_parse_raw"; "s2n_stuffer_erase_and_read_bytes";
    "plt_tls_get_addr"];;

let S2N_CLIENT_HELLO_PARSE_RAW_SIM th =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_EXEC, th);;

let S2N_CLIENT_HELLO_PARSE_RAW_STUFFER =
  `word_add stackpointer (word 312):int64`;;

let S2N_CLIENT_HELLO_PARSE_RAW_RB_ARGS =
  [S2N_CLIENT_HELLO_PARSE_RAW_STUFFER;
   `word_add stackpointer (word 304):int64`; `word 2:int32`; `md:int64`;
   `msz:int32`; `word 0:int32`; `msz:int32`;
   `read (memory :> bytes(word_add md (word(val(word 0:int32))),
                          val(word 2:int32))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_CLIENT_HELLO_PARSE_RAW_ER_ARGS =
  [S2N_CLIENT_HELLO_PARSE_RAW_STUFFER;
   `word_add ch (word 24):int64`; `word 32:int32`; `md:int64`;
   `msz:int32`; `word 2:int32`; `msz:int32`;
   `read (memory :> bytes(word_add md (word(val(word 2:int32))),
                          val(word 32:int32))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_CLIENT_HELLO_PARSE_RAW_RU8_ARGS u rcv =
  [S2N_CLIENT_HELLO_PARSE_RAW_STUFFER; u; `md:int64`; `msz:int32`;
   rcv; `msz:int32`;
   mk_comb(mk_comb(`read:(armstate,byte)component->armstate->byte`,
     mk_comb(`(:>) (memory:(armstate,int64->byte)component):
               (int64->byte,byte)component->(armstate,byte)component`,
       mk_comb(`bytes8:int64->(int64->byte,byte)component`,
         mk_binop `word_add:int64->int64->int64` `md:int64`
           (mk_comb(`word:num->int64`, mk_comb(`val:int32->num`, rcv)))))),
     `s:armstate`);
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_CLIENT_HELLO_PARSE_RAW_RU16_ARGS u rcv =
  [S2N_CLIENT_HELLO_PARSE_RAW_STUFFER; u; `md:int64`; `msz:int32`;
   rcv; `msz:int32`;
   mk_comb(mk_comb(`read:(armstate,int16)component->armstate->int16`,
     mk_comb(`(:>) (memory:(armstate,int64->byte)component):
               (int64->byte,int16)component->(armstate,int16)component`,
       mk_comb(`bytes16:int64->(int64->byte,int16)component`,
         mk_binop `word_add:int64->int64->int64` `md:int64`
           (mk_comb(`word:num->int64`, mk_comb(`val:int32->num`, rcv)))))),
     `s:armstate`);
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_CLIENT_HELLO_PARSE_RAW_RRAW_ARGS n rcv =
  [S2N_CLIENT_HELLO_PARSE_RAW_STUFFER; n; `md:int64`; rcv; `msz:int32`;
   `read (memory :> bytes8(word_add stackpointer (word 348))) s`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let S2N_CLIENT_HELLO_PARSE_RAW_BINIT_ARGS b d n =
  [b; d; n; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_CLIENT_HELLO_PARSE_RAW_LP_ARGS extra =
  [S2N_CLIENT_HELLO_PARSE_RAW_STUFFER; `word_add ch (word 56):int64`;
   `md:int64`; `msz:int32`; `word o5:int32`; `msz:int32`;
   `read (memory :> bytes8(word_add stackpointer (word 348))) s`;
   `t5:byte list`] @ extra @
  [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
   `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_CLIENT_HELLO_PARSE_RAW_IW =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM
   S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_RB =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM
   S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_ER =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM
   S2N_STUFFER_ERASE_AND_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_RU8 =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM
   S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_RU16 =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM
   S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_RRAW =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM
   S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_BINIT =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM
   S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_LP =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM
   S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_LPOK =
  S2N_CLIENT_HELLO_PARSE_RAW_SIM S2N_CLIENT_HELLO_PARSE_RAW_LIST_OK;;

let S2N_CLIENT_HELLO_PARSE_RAW_RUN =
  let ex = S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]);;

let S2N_CLIENT_HELLO_PARSE_RAW_ERASE_RUN =
  let ex = S2N_CLIENT_HELLO_PARSE_RAW_ERASE_EXEC in
  let sim th = S2N_CLIENT_HELLO_PARSE_RAW_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [] [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [] [S2N_CLIENT_HELLO_PARSE_RAW_STUFFER; `pc:num`;
                     `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                     `ea:int64`; `el:num`; `ev:num`] k)]);;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths: the run to the return, after which the result is   *)
(* the expected one. The message size is abbreviated, so that the region of  *)
(* the random in the frame of s2n_stuffer_erase_and_read_bytes is seen to be *)
(* in the message by the containment check (which ignores facts about val).  *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_END_TAC =
  S2N_CLIENT_HELLO_PARSE_RAW_RUN THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC =
  S2N_CLIENT_HELLO_PARSE_RAW_RUN THEN ABBREV_TAC `nn = val(msz:int32)` THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC sname reg v =
  S2N_CLIENT_HELLO_PARSE_RAW_WREG_TAC sname reg v THEN
  TRY(CONV_TAC WORD_REDUCE_CONV);;

(* The read cursor of the local stuffer in the state sname, normalized       *)
let S2N_CLIENT_HELLO_PARSE_RAW_RC_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  let lhs = mk_comb(
    `read (memory :> bytes32(word_add stackpointer (word 336)))`, s) in
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = lhs then
      ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV
        [S2N_CLIENT_HELLO_PARSE_RAW_ADD_ZX; GSYM WORD_ADD; GSYM ADD_ASSOC]
        THENC
        DEPTH_CONV NUM_ADD_CONV)) th)
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The decoder at the place of a check: s2n_get_client_hello_gcc13_O2 l and  *)
(* the error after the random (BEGIN), the session id (S), the cipher        *)
(* suites (C) and the compression methods (M), for the parts t2, t3, t4 and  *)
(* t5 of the message after them and the length bytes b2 and b4.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_HEAD_IS name t =
  is_eq t &&
  (try fst(dest_const(fst(strip_comb(lhand t)))) = name
   with Failure _ -> false);;

let S2N_CLIENT_HELLO_PARSE_RAW_BEGIN_TAC =
  MP_TAC(SPEC `l:byte list` S2N_CLIENT_HELLO_PARSE_RAW_BEGIN) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(LENGTH(l:byte list) < 35)` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let S2N_CLIENT_HELLO_PARSE_RAW_R_TAC lemma =
  S2N_CLIENT_HELLO_PARSE_RAW_BEGIN_TAC THEN
  MP_TAC(SPECL [`word(tls_num(SUB_LIST(0,2) l)):int16`;
                `SUB_LIST(2,32) (l:byte list)`; `t2:byte list`] lemma) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let S2N_CLIENT_HELLO_PARSE_RAW_S_TAC =
  S2N_CLIENT_HELLO_PARSE_RAW_BEGIN_TAC THEN
  MP_TAC(SPECL [`word(tls_num(SUB_LIST(0,2) l)):int16`;
                `SUB_LIST(2,32) (l:byte list)`; `t2:byte list`]
    S2N_CLIENT_HELLO_PARSE_RAW_R_OK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun hb -> if concl hb = `HD(t2:byte list) = b2`
                        then REWRITE_TAC[hb] else NO_TAC) THEN
  FIRST_ASSUM(fun ht ->
    if concl ht = `SUB_LIST(1 + val(b2:byte),LENGTH t2 - (1 + val b2))
                           (t2:byte list) = t3`
    then REWRITE_TAC[ht] else NO_TAC) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let S2N_CLIENT_HELLO_PARSE_RAW_S_LEMMA_TAC lemma =
  S2N_CLIENT_HELLO_PARSE_RAW_S_TAC THEN
  MP_TAC(SPECL [`word(tls_num(SUB_LIST(0,2) l)):int16`;
                `SUB_LIST(2,32) (l:byte list)`;
                `SUB_LIST(1,val(b2:byte)) (t2:byte list)`; `t3:byte list`]
    lemma) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let S2N_CLIENT_HELLO_PARSE_RAW_C_TAC =
  S2N_CLIENT_HELLO_PARSE_RAW_S_TAC THEN
  FIRST_ASSUM(fun th ->
    if S2N_CLIENT_HELLO_PARSE_RAW_HEAD_IS
         "s2n_client_hello_parse_raw_after_s" (concl th)
    then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if S2N_CLIENT_HELLO_PARSE_RAW_HEAD_IS
         "s2n_client_hello_parse_raw_err_s" (concl th)
    then REWRITE_TAC[th] else NO_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_CL_TAC lemma =
  S2N_CLIENT_HELLO_PARSE_RAW_C_TAC THEN
  MP_TAC(SPECL [`word(tls_num(SUB_LIST(0,2) l)):int16`;
                `SUB_LIST(2,32) (l:byte list)`;
                `SUB_LIST(1,val(b2:byte)) (t2:byte list)`; `c:int16 list`;
                `t4:byte list`] lemma) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun hb -> if concl hb = `HD(t4:byte list) = b4`
                        then REWRITE_TAC[hb] else NO_TAC) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let S2N_CLIENT_HELLO_PARSE_RAW_M_TAC =
  S2N_CLIENT_HELLO_PARSE_RAW_CL_TAC S2N_CLIENT_HELLO_PARSE_RAW_C_OK THEN
  FIRST_ASSUM(fun ht ->
    if concl ht = `SUB_LIST(1 + val(b4:byte),LENGTH t4 - (1 + val b4))
                           (t4:byte list) = t5`
    then REWRITE_TAC[ht] else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The table of the extensions, carried from the return of                   *)
(* s2n_extension_list_parse to the return of the function.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_KEEP_TAC =
  ABBREV_TAC `TT = read (memory :> bytes(word_add ch (word 56),704)) s92` THEN
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) =
            "s2n_parsed_extensions_list_gcc13_O2" with Failure _ -> false)
    then FIRST_ASSUM(fun th2 ->
      if concl th2 =
         `read (memory :> bytes(word_add ch (word 56),704)) s92 = TT`
      then ASSUME_TAC(MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_TABLE_KEEP
                        (CONJ th th2))
      else NO_TAC)
    else NO_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_TABLE_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && can (find_term ((=) `TT:num`)) (concl th) then
      FIRST_ASSUM(fun th2 ->
        if is_eq(concl th2) && rand(concl th2) = `TT:num` &&
           can (find_term ((=) `s98:armstate`)) (concl th2)
        then ASSUME_TAC(MP th th2) else NO_TAC)
    else NO_TAC);;

let S2N_CLIENT_HELLO_PARSE_RAW_IS_TABLE_AT s t =
  (try fst(dest_const(fst(strip_comb t))) =
       "s2n_parsed_extensions_list_gcc13_O2" with Failure _ -> false) &&
  rand t = s;;

(* ------------------------------------------------------------------------- *)
(* The start of the proof, the NULL ch and the preserved registers (x21 to   *)
(* x23 for the code of s2n_stuffer_erase_and_read_bytes), the ghosts of the  *)
(* raw_message blob and the table of the ids, and pure facts.                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`ch:int64`; `md:int64`; `msz:int32`; `l:byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 352 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbound,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbound THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest);;

let S2N_CLIENT_HELLO_PARSE_RAW_NULL_TAC =
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_CLIENT_HELLO_PARSE_RAW_END_TAC;;

let S2N_CLIENT_HELLO_PARSE_RAW_PRESERVE_TAC =
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(ch:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  GHOST_INTRO_TAC `blob:num` `read (memory :> bytes(ch,24))` THEN
  GHOST_INTRO_TAC `IDS:num`
   `read (memory :> bytes(word(pc + data_s2n_extension_ianas_to_ids),60))` THEN
  S2N_CLIENT_HELLO_PARSE_RAW_PURE_TAC `LENGTH(l:byte list) = val(msz:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_LENGTH)) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_PURE_TAC
   `!i. i < 60 ==> word((IDS DIV 2 EXP (8 * i)) MOD 2 EXP 8):byte =
                   word(s2n_extension_id_gcc13_O2(word i))`
   (FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `IDS:num`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_IDS_PURE THEN
    ASM_REWRITE_TAC[]) THEN
  FIRST_ASSUM(fun th ->
    if is_binary "<=" (concl th) && can (find_term ((=) `352`)) (concl th)
    then let th' = MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_SP_NONZERO th in
         STRIP_ASSUME_TAC th' THEN
         STRIP_ASSUME_TAC(REWRITE_RULE[VAL_EQ_0] th')
    else NO_TAC) THEN
  SUBGOAL_THEN `~(word_add ch (word 784):int64 = word 0) /\
                ~(word_add ch (word 760):int64 = word 0) /\
                ~(word_add ch (word 808):int64 = word 0) /\
                ~(word_add ch (word 56):int64 = word 0) /\
                ~(word_add ch (word 24):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_NONZERO THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `val(ch:int64) + 840 <= 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add ch (word 56):int64) + 704 <= 2 EXP 64`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `56 MOD 2 EXP 64 = 56` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(val(ch:int64) + 56) MOD 2 EXP 64 = val ch + 56` SUBST1_TAC
    THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(ch:int64) + 840 <= 2 EXP 64`
      THEN ARITH_TAC;
      UNDISCH_TAC `val(ch:int64) + 840 <= 2 EXP 64` THEN ARITH_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The version and the random: s2n_stuffer_init_written, then                *)
(* s2n_stuffer_read_bytes for the 2 bytes of the version (which fails if     *)
(* fewer than 2 bytes) and the store of the internal version number, then    *)
(* s2n_stuffer_erase_and_read_bytes (which fails if fewer than 34).          *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_START_FAIL_TAC n =
  MP_TAC(SPEC `l:byte list` S2N_CLIENT_HELLO_PARSE_RAW_START) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC (mk_comb(`(<) (LENGTH(l:byte list))`, n)) THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let S2N_CLIENT_HELLO_PARSE_RAW_STAGE1_TAC =
  let ex = S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_EXEC in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--12) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_IW []
   [S2N_CLIENT_HELLO_PARSE_RAW_STUFFER; `ch:int64`; `blob:num`;
    `msz:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 13 THEN
  S2N_CLIENT_HELLO_PARSE_RAW_COPY_TAC THEN
  ARM_STEPS_TAC ex (14--19) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC "s19" `W2` `word 2:int32` THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_START_FAIL_TAC `2` THEN
    SUBGOAL_THEN `val(msz:int32) < 2` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(l:byte list) < 2` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_RB
     [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS; WORD_ADD_0; ADD_CLAUSES]
     S2N_CLIENT_HELLO_PARSE_RAW_RB_ARGS 20 THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(msz:int32) < 2)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(LENGTH(l:byte list) < 2)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RB
   [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS; WORD_ADD_0; ADD_CLAUSES]
   S2N_CLIENT_HELLO_PARSE_RAW_RB_ARGS 20 THEN
  MP_TAC(SPECL [`md:int64`; `val(msz:int32)`; `l:byte list`; `0`; `2`;
                `s20:armstate`] S2N_CLIENT_HELLO_PARSE_RAW_BYTES_OF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(val(msz:int32) < 2)` THEN ARITH_TAC;
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       can (find_term ((=) `word 304:int64`)) (lhand(concl th)) &&
       is_comb(rand(concl th)) &&
       can (find_term ((=) `md:int64`)) (rand(concl th))
    then MP_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes(md,2)) s20`
    then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
              DEPTH_CONV NUM_ADD_CONV) o
    MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTES2) THEN
  ARM_STEPS_TAC ex (21--30) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_VERSION_TAC THEN
  ARM_STEPS_TAC ex [31] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC "s31" `W2` `word 32:int32` THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 34` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_START_FAIL_TAC `34` THEN
    SUBGOAL_THEN `val(word_sub (msz:int32) (word 2)) < 32` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_CASES; S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
      THEN MAP_EVERY UNDISCH_TAC
       [`LENGTH(l:byte list) < 34`; `~(val(msz:int32) < 2)`;
        `LENGTH(l:byte list) = val(msz:int32)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_RUN_ALL_TAC S2N_CLIENT_HELLO_PARSE_RAW_ERASE_RUN
     [WORD_ZX_ZX_32_64; MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_HI
        (ARITH_RULE `32 < 2 EXP 32`)] THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(msz:int32) < 2 + 32)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(LENGTH(l:byte list) < 34)` THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`md:int64`; `val(msz:int32)`; `l:byte list`; `2`; `32`;
                `s31:armstate`] S2N_CLIENT_HELLO_PARSE_RAW_BYTES_OF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(val(msz:int32) < 2 + 32)` THEN
    ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`md:int64`; `val(msz:int32)`; `l:byte list`; `34`;
                `val(msz:int32) - 34`; `s31:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(val(msz:int32) < 2 + 32)` THEN
    ARITH_TAC;
    DISCH_TAC] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_ER
   [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS; WORD_ADD_0; ADD_CLAUSES; ARITH_EQ]
   S2N_CLIENT_HELLO_PARSE_RAW_ER_ARGS 32 THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RC_TAC "s32";;

(* ------------------------------------------------------------------------- *)
(* The legacy_session_id: its length byte b2 (s2n_stuffer_read_uint8 fails   *)
(* if the message ends after the random), the check that it is at most 32,   *)
(* s2n_stuffer_raw_read of its bytes (which fails if they do not fit) and    *)
(* s2n_blob_init of the blob session_id.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_STAGE2_TAC =
  let ex = S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_EXEC in
  ARM_STEPS_TAC ex (33--37) THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 35` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_START_FAIL_TAC `35` THEN
    SUBGOAL_THEN `val(msz:int32) < 34 + 1` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(l:byte list) < 35` THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_RU8 [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
     (S2N_CLIENT_HELLO_PARSE_RAW_RU8_ARGS
       `word_add stackpointer (word 302):int64` `word 34:int32`) 38 THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(msz:int32) < 34 + 1)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(LENGTH(l:byte list) < 35)` THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`word_add md (word 34):int64`; `val(msz:int32) - 34`;
                `SUB_LIST(34,val(msz:int32) - 34) (l:byte list)`; `0`;
                `s37:armstate`] S2N_CLIENT_HELLO_PARSE_RAW_BYTES8) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(val(msz:int32) < 34 + 1)` THEN
    ARITH_TAC;
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RU8 [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
   (S2N_CLIENT_HELLO_PARSE_RAW_RU8_ARGS
     `word_add stackpointer (word 302):int64` `word 34:int32`) 38 THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RC_TAC "s38" THEN
  ARM_STEPS_TAC ex (39--41) THEN
  ASM_CASES_TAC
   `32 < val(EL 0 (SUB_LIST(34,val(msz:int32) - 34) (l:byte list)))` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_BEGIN_TAC THEN
    MP_TAC(SPECL [`word(tls_num(SUB_LIST(0,2) l)):int16`;
                  `SUB_LIST(2,32) (l:byte list)`;
                  `SUB_LIST(34,val(msz:int32) - 34) (l:byte list)`]
      S2N_CLIENT_HELLO_PARSE_RAW_R_FAIL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM EL] THEN
      REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_SUB_LIST] THEN
      MAP_EVERY UNDISCH_TAC [`~(val(msz:int32) < 34 + 1)`;
        `LENGTH(l:byte list) = val(msz:int32)`] THEN ARITH_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ARM_STEPS_TAC ex [42] THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_HI_IMM
       (ARITH_RULE `32 < 2 EXP 32`); S2N_CLIENT_HELLO_PARSE_RAW_VAL_ZX8] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `t2 = SUB_LIST(34,val(msz:int32) - 34) (l:byte list)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EL]) THEN
  ABBREV_TAC `b2 = HD(t2:byte list)` THEN
  SUBGOAL_THEN `LENGTH(t2:byte list) = val(msz:int32) - 34 /\ ~(t2 = [])`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t2" THEN REWRITE_TAC[LENGTH_SUB_LIST; GSYM LENGTH_EQ_NIL] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex [42] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_HI_IMM
      (ARITH_RULE `32 < 2 EXP 32`); S2N_CLIENT_HELLO_PARSE_RAW_VAL_ZX8] THEN
  ARM_STEPS_TAC ex (43--44) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC "s44" `W1` `word_zx(b2:byte):int32` THEN
  ASM_CASES_TAC `val(msz:int32) < 35 + val(b2:byte)` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_R_TAC S2N_CLIENT_HELLO_PARSE_RAW_R_FAIL THEN
    S2N_CLIENT_HELLO_PARSE_RAW_RRAW
     [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS;
      S2N_CLIENT_HELLO_PARSE_RAW_VAL_ZX8]
     (S2N_CLIENT_HELLO_PARSE_RAW_RRAW_ARGS
       `word_zx(b2:byte):int32` `word 35:int32`) 45 THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add md (word 35):int64 = word 0) /\
                ~(val(word_add md (word 35):int64) = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0] THEN
    MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_NONZERO THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RRAW
   [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS; S2N_CLIENT_HELLO_PARSE_RAW_VAL_ZX8]
   (S2N_CLIENT_HELLO_PARSE_RAW_RRAW_ARGS
     `word_zx(b2:byte):int32` `word 35:int32`) 45 THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RC_TAC "s45" THEN
  ARM_STEPS_TAC ex (46--50) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC "s50" `W2` `word_zx(b2:byte):int32` THEN
  S2N_CLIENT_HELLO_PARSE_RAW_BINIT []
   (S2N_CLIENT_HELLO_PARSE_RAW_BINIT_ARGS `word_add ch (word 784):int64`
     `word_add md (word 35):int64` `word_zx(b2:byte):int32`) 51 THEN
  MP_TAC(SPECL [`md:int64`; `34`; `val(msz:int32) - 34`; `t2:byte list`;
                `1 + val(b2:byte)`; `s51:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_DROP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `34 + (1 + x) = 35 + x`;
              ARITH_RULE `(a - 34) - (1 + b) = a - (35 + b)`] THEN
  DISCH_TAC THEN
  ABBREV_TAC `t3 = SUB_LIST(1 + val(b2:byte),LENGTH t2 - (1 + val b2))
                    (t2:byte list)` THEN
  SUBGOAL_THEN `LENGTH(t3:byte list) = val(msz:int32) - (35 + val(b2:byte)) /\
                val(word(35 + val b2):int32) = 35 + val b2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "t3" THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
      S2N_VAL_ARITH_TAC;
      MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_VAL32 THEN
      MP_TAC(ISPEC `msz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_VAL_ARITH_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The cipher_suites: the length cl (s2n_stuffer_read_uint16 fails if fewer  *)
(* than 2 bytes are left), the checks that it is nonzero and even,           *)
(* s2n_stuffer_raw_read of the bytes and s2n_blob_init of cipher_suites.     *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_STAGE3_TAC =
  let ex = S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_EXEC in
  ARM_STEPS_TAC ex (52--56) THEN
  ASM_CASES_TAC `val(msz:int32) < (35 + val(b2:byte)) + 2` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_S_LEMMA_TAC
      S2N_CLIENT_HELLO_PARSE_RAW_S_SHORT THEN
    S2N_CLIENT_HELLO_PARSE_RAW_RU16 [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
     (S2N_CLIENT_HELLO_PARSE_RAW_RU16_ARGS
       `word_add stackpointer (word 310):int64`
       `word(35 + val(b2:byte)):int32`) 57 THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `o3 = 35 + val(b2:byte)` THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RU16 [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
   (S2N_CLIENT_HELLO_PARSE_RAW_RU16_ARGS
     `word_add stackpointer (word 310):int64` `word o3:int32`) 57 THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RC_TAC "s57" THEN
  MP_TAC(SPECL [`word_add md (word o3):int64`; `val(msz:int32) - o3`;
                `t3:byte list`; `s57:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_HD16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let th' = REWRITE_RULE[WORD_VAL]
      (MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_BYTEREVERSE_VAL th) in
    RULE_ASSUM_TAC(REWRITE_RULE[th'; WORD_BYTEREVERSE_BYTEREVERSE])) THEN
  ABBREV_TAC `cl = tls_num(SUB_LIST(0,2) (t3:byte list))` THEN
  ARM_STEPS_TAC ex (58--59) THEN
  SUBGOAL_THEN `cl < 65536` ASSUME_TAC THENL
   [EXPAND_TAC "cl" THEN
    W(MP_TAC o PART_MATCH lhand TLS_NUM_BOUND o lhand o snd) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN
    SUBGOAL_THEN `MIN 2 (LENGTH(t3:byte list) - 0) = 2` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_ZX16_VAL) THEN
  ARM_STEPS_TAC ex [60] THEN
  ASM_CASES_TAC `cl = 0` THENL
   [S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_ZX_0; VAL_WORD_0] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_S_LEMMA_TAC S2N_CLIENT_HELLO_PARSE_RAW_S_FAIL
    THEN S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN ARM_STEPS_TAC ex [61] THEN
  ASM_CASES_TAC `ODD cl` THENL
   [S2N_PC_TAC[WORD_ZX_ZX_32_64; BIT_LSB] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_S_LEMMA_TAC S2N_CLIENT_HELLO_PARSE_RAW_S_FAIL
    THEN S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; BIT_LSB] THEN
  ARM_STEPS_TAC ex (62--63) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC "s63" `W1`
   `word_zx(word cl:int16):int32` THEN
  SUBGOAL_THEN `val(word(o3 + 2):int32) = o3 + 2` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_VAL32 THEN
    MP_TAC(ISPEC `msz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(msz:int32) < (o3 + 2) + cl` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_S_LEMMA_TAC S2N_CLIENT_HELLO_PARSE_RAW_S_FAIL
    THEN
    S2N_CLIENT_HELLO_PARSE_RAW_RRAW [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
     (S2N_CLIENT_HELLO_PARSE_RAW_RRAW_ARGS
       `word_zx(word cl:int16):int32` `word(o3 + 2):int32`) 64 THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add md (word(o3 + 2)):int64 = word 0) /\
                ~(val(word_add md (word(o3 + 2)):int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0] THEN
    MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_NONZERO THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RRAW [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
   (S2N_CLIENT_HELLO_PARSE_RAW_RRAW_ARGS
     `word_zx(word cl:int16):int32` `word(o3 + 2):int32`) 64 THEN
  FIRST_ASSUM(fun th -> if concl th = `cl < 65536` then
    RULE_ASSUM_TAC(REWRITE_RULE
      [CONJUNCT1(MATCH_MP S2N_CLIENT_HELLO_PARSE_RAW_ZX16 th)])
    else NO_TAC) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RC_TAC "s64" THEN
  ARM_STEPS_TAC ex (65--69) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC "s69" `W2` `word cl:int32` THEN
  S2N_CLIENT_HELLO_PARSE_RAW_BINIT []
   (S2N_CLIENT_HELLO_PARSE_RAW_BINIT_ARGS `word_add ch (word 760):int64`
     `word_add md (word(o3 + 2)):int64` `word cl:int32`) 70 THEN
  MP_TAC(SPECL [`word(tls_num(SUB_LIST(0,2) l)):int16`;
                `SUB_LIST(2,32) (l:byte list)`;
                `SUB_LIST(1,val(b2:byte)) (t2:byte list)`; `t3:byte list`]
    S2N_CLIENT_HELLO_PARSE_RAW_S_OK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM NOT_ODD] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `tls_num(SUB_LIST(0,2) (t3:byte list)) = cl`
    then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int16 list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`md:int64`; `o3:num`; `val(msz:int32) - o3`; `t3:byte list`;
                `2 + cl`; `s70:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_DROP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(a - p) - (2 + c) = a - (p + 2 + c)`] THEN
  DISCH_TAC THEN
  ABBREV_TAC `t4 = SUB_LIST(2 + cl,LENGTH t3 - (2 + cl)) (t3:byte list)` THEN
  ABBREV_TAC `o4 = o3 + 2 + cl` THEN
  SUBGOAL_THEN `LENGTH(t4:byte list) = val(msz:int32) - o4 /\
                val(word o4:int32) = o4`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "t4" THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
      S2N_VAL_ARITH_TAC;
      MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_VAL32 THEN
      MP_TAC(ISPEC `msz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_VAL_ARITH_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The legacy_compression_methods: the length byte b4                        *)
(* (s2n_stuffer_read_uint8 fails if nothing is left), s2n_stuffer_raw_read   *)
(* of the bytes and s2n_blob_init of compression_methods.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_STAGE4_TAC =
  let ex = S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_EXEC in
  ARM_STEPS_TAC ex (71--75) THEN
  ASM_CASES_TAC `val(msz:int32) < o4 + 1` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_C_TAC THEN
    SUBGOAL_THEN `t4:byte list = []` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[] THEN
      S2N_VAL_ARITH_TAC;
      REWRITE_TAC[S2N_CLIENT_HELLO_PARSE_RAW_C_EMPTY]] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_RU8 [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
     (S2N_CLIENT_HELLO_PARSE_RAW_RU8_ARGS
       `word_add stackpointer (word 303):int64` `word o4:int32`) 76 THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`word_add md (word o4):int64`; `val(msz:int32) - o4`;
                `t4:byte list`; `s75:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_HD8) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `b4 = HD(t4:byte list)` THEN
  SUBGOAL_THEN `~(t4:byte list = [])` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RU8 [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS]
   (S2N_CLIENT_HELLO_PARSE_RAW_RU8_ARGS
     `word_add stackpointer (word 303):int64` `word o4:int32`) 76 THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RC_TAC "s76" THEN
  ARM_STEPS_TAC ex (77--80) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC "s80" `W1` `word_zx(b4:byte):int32` THEN
  SUBGOAL_THEN `val(word(o4 + 1):int32) = o4 + 1` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_VAL32 THEN
    MP_TAC(ISPEC `msz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(msz:int32) < (o4 + 1) + val(b4:byte)` THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_CL_TAC S2N_CLIENT_HELLO_PARSE_RAW_C_FAIL THEN
    S2N_CLIENT_HELLO_PARSE_RAW_RRAW
     [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS;
      S2N_CLIENT_HELLO_PARSE_RAW_VAL_ZX8]
     (S2N_CLIENT_HELLO_PARSE_RAW_RRAW_ARGS
       `word_zx(b4:byte):int32` `word(o4 + 1):int32`) 81 THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add md (word(o4 + 1)):int64 = word 0) /\
                ~(val(word_add md (word(o4 + 1)):int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0] THEN
    MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_NONZERO THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RRAW
   [S2N_CLIENT_HELLO_PARSE_RAW_VAL_CONSTS; S2N_CLIENT_HELLO_PARSE_RAW_VAL_ZX8]
   (S2N_CLIENT_HELLO_PARSE_RAW_RRAW_ARGS
     `word_zx(b4:byte):int32` `word(o4 + 1):int32`) 81 THEN
  S2N_CLIENT_HELLO_PARSE_RAW_RC_TAC "s81" THEN
  ARM_STEPS_TAC ex (82--86) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_WREGN_TAC "s86" `W2` `word_zx(b4:byte):int32` THEN
  S2N_CLIENT_HELLO_PARSE_RAW_BINIT []
   (S2N_CLIENT_HELLO_PARSE_RAW_BINIT_ARGS `word_add ch (word 808):int64`
     `word_add md (word(o4 + 1)):int64` `word_zx(b4:byte):int32`) 87 THEN
  MP_TAC(SPECL [`md:int64`; `o4:num`; `val(msz:int32) - o4`; `t4:byte list`;
                `1 + val(b4:byte)`; `s87:armstate`]
    S2N_CLIENT_HELLO_PARSE_RAW_BYTELIST_DROP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(a - p) - (1 + c) = a - (p + 1 + c)`] THEN
  DISCH_TAC THEN
  ABBREV_TAC `t5 = SUB_LIST(1 + val(b4:byte),LENGTH t4 - (1 + val b4))
                    (t4:byte list)` THEN
  ABBREV_TAC `o5 = o4 + 1 + val(b4:byte)` THEN
  SUBGOAL_THEN `LENGTH(t5:byte list) = val(msz:int32) - o5 /\
                val(word o5:int32) = o5`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "t5" THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
      S2N_VAL_ARITH_TAC;
      MATCH_MP_TAC S2N_CLIENT_HELLO_PARSE_RAW_VAL32 THEN
      MP_TAC(ISPEC `msz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (88--91);;

(* ------------------------------------------------------------------------- *)
(* The extensions: s2n_extension_list_parse fails (and the function returns  *)
(* its error) or succeeds, and then the fields are as stated.                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_FIELDS_TAC tail =
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(1,val(b2:byte)) (t2:byte list)) = val b2 /\
                LENGTH(SUB_LIST(1,val(b4:byte)) (t4:byte list)) = val b4`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[word_zx] THEN S2N_CLIENT_HELLO_PARSE_RAW_TABLE_TAC THEN
  SUBGOAL_THEN (list_mk_conj
   [`o3 + 2 = 37 + val(b2:byte)`; `o4 + 1 = 38 + val(b2:byte) + cl`; tail])
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`35 + val(b2:byte) = o3`; `o3 + 2 + cl = o4`;
                           `o4 + 1 + val(b4:byte) = o5`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    S2N_CLIENT_HELLO_PARSE_RAW_IS_TABLE_AT `s98:armstate` (concl th))) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_SUB_LIST] THEN
  UNDISCH_TAC `~(nn < 2 + 32)` THEN ARITH_TAC;;

let S2N_CLIENT_HELLO_PARSE_RAW_STAGE5_TAC =
  let ex = S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_EXEC in
  ASM_CASES_TAC `s2n_get_extension_list_gcc13_O2 t5 = NONE` THENL
   [SUBGOAL_THEN `~(LENGTH(t5:byte list) < 2)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `s2n_get_extension_list_gcc13_O2 t5 = NONE` THEN
      ASM_REWRITE_TAC[s2n_get_extension_list_gcc13_O2; option_DISTINCT];
      ALL_TAC] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_M_TAC THEN
    ASM_REWRITE_TAC[s2n_client_hello_parse_raw_after_m; tls_bind] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_LP [] (S2N_CLIENT_HELLO_PARSE_RAW_LP_ARGS [])
      92 THEN
    S2N_CLIENT_HELLO_PARSE_RAW_END2_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `s2n_get_extension_list_gcc13_O2 t5` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `es:tls_exts` (X_CHOOSE_THEN `r5:byte list`
    ASSUME_TAC)) THEN
  S2N_CLIENT_HELLO_PARSE_RAW_M_TAC THEN
  ASM_REWRITE_TAC[s2n_client_hello_parse_raw_after_m; tls_bind] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_LPOK []
   (S2N_CLIENT_HELLO_PARSE_RAW_LP_ARGS [`es:tls_exts`; `r5:byte list`]) 92
  THEN
  S2N_CLIENT_HELLO_PARSE_RAW_KEEP_TAC THEN
  ARM_STEPS_TAC ex (93--98) THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
    can (find_term ((=) `TT:num`)) (concl th)
    then ASSUME_TAC(SPEC `s98:armstate` th) else NO_TAC) THEN
  ABBREV_TAC `nn = val(msz:int32)` THEN S2N_FINAL_TAC THEN
  ASM_CASES_TAC `nn - o5 < 2` THEN
  ASM_REWRITE_TAC[option_DISTINCT; S2N_CLIENT_HELLO_PARSE_RAW_UNWIND] THEN
  REWRITE_TAC[s2n_client_hello_fields_gcc13_O2;
              s2n_client_hello_blob_gcc13_O2;
              option_DISTINCT; injectivity "option"] THENL
   [SUBGOAL_THEN `es:tls_exts = []` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `s2n_get_extension_list_gcc13_O2 t5 = SOME(es,r5)` THEN
      ASM_REWRITE_TAC[s2n_get_extension_list_gcc13_O2; option_INJ; PAIR_EQ]
      THEN MESON_TAC[];
      ALL_TAC] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_FIELDS_TAC
     `o5 = 38 + val(b2:byte) + cl + val(b4:byte)`;
    REWRITE_TAC[FORALL_UNWIND_THM1] THEN
    S2N_CLIENT_HELLO_PARSE_RAW_FIELDS_TAC
     `o5 + 2 = 40 + val(b2:byte) + cl + val(b4:byte)`];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_CLIENT_HELLO_PARSE_RAW_SETUP_TAC THEN
  ASM_CASES_TAC `ch:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CLIENT_HELLO_PARSE_RAW_NULL_TAC; ALL_TAC] THEN
  S2N_CLIENT_HELLO_PARSE_RAW_PRESERVE_TAC THEN
  S2N_CLIENT_HELLO_PARSE_RAW_STAGE1_TAC THEN
  S2N_CLIENT_HELLO_PARSE_RAW_STAGE2_TAC THEN
  S2N_CLIENT_HELLO_PARSE_RAW_STAGE3_TAC THEN
  S2N_CLIENT_HELLO_PARSE_RAW_STAGE4_TAC THEN
  S2N_CLIENT_HELLO_PARSE_RAW_STAGE5_TAC);;
