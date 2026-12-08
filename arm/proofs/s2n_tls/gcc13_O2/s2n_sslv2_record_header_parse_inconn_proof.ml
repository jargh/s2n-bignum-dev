(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_sslv2_record_header_parse_inconn_spec.ml: the *)
(* proof of s2n_sslv2_record_header_parse_proof.ml (the error report for     *)
(* fewer than 5 bytes, then the calls of s2n_stuffer_read_uint16,            *)
(* s2n_stuffer_read_uint8, s2n_stuffer_read_bytes and s2n_stuffer_reread,    *)
(* with the tests of the top bit of the length and of the length against the *)
(* bytes left, and the computation of the fragment length and of the code of *)
(* the version) for the statement in which the byte cpv may lie in the       *)
(* connection: the helpers are copies with the prefix S2N_SSL2C_.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sslv2_record_header_parse_inconn_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SSLV2_RECORD_HEADER_PARSE_INCONN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_sslv2_record_header_parse"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The 5 header bytes in memory: the 16-bit word that                        *)
(* s2n_stuffer_read_uint16 reads (the byte reversal of v), the byte t and    *)
(* the 2 bytes that s2n_stuffer_read_bytes copies.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_SSL2C_VAL_BYTEREVERSE = prove
 (`!v:int16. val(word_bytereverse v) = val v DIV 256 + 256 * (val v MOD 256)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `word_bytereverse (v:int16) =
    word_join (word_subword v (0,8):byte) (word_subword v (8,8):byte)`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_JOIN; VAL_WORD_SUBWORD; DIMINDEX_8; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(v:int16) DIV 256 MOD 256 = val v DIV 256` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(v:int16) DIV 256 < 256 /\ val v MOD 256 < 256`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `a < 256 /\ b < 256 ==> 256 * b + a < 65536`] THEN
  ARITH_TAC);;

let S2N_SSL2C_TLS_U16 = prove
 (`!v:int16. tls_u16 v = [word(val v DIV 256); word(val v MOD 256)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[CONS_11] THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SSL2C_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_SSL2C_BYTES16 = prove
 (`!(a:int64) v s.
     read (memory :> bytelist(a,2)) s = tls_u16 v
     ==> read (memory :> bytes16 a) s = word_bytereverse v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_TLS_U16] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[S2N_SSL2C_READ_BYTES16] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[S2N_SSL2C_VAL_BYTEREVERSE; S2N_SSL2C_TLS_U16] THEN
  REWRITE_TAC[num_of_bytelist; VAL_WORD; DIMINDEX_8] THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(v:int16) DIV 256 < 256 /\ val v MOD 256 < 256`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_SSL2C_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_SSL2C_BYTES2 = prove
 (`!(a:int64) x y s.
     read (memory :> bytelist(a,2)) s = [x; y] <=>
     read (memory :> bytes(a,2)) s = val x + 256 * val y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC[LENGTH; num_of_bytelist] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]);;

let S2N_SSL2C_BYTELIST3 = prove
 (`!(a:int64) x y z s.
     read (memory :> bytelist(a,3)) s = [x; y; z] <=>
     read (memory :> bytes8 a) s = x /\
     read (memory :> bytelist(word_add a (word 1),2)) s = [y; z]`,
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; CONS_11; BYTES8_ELEMENT; READ_ELEMENT]);;

let S2N_SSL2C_SPLIT = prove
 (`!(a:int64) v t ma mi s.
     read (memory :> bytelist(a,5)) s = APPEND (tls_u16 v) [t; ma; mi]
     ==> read (memory :> bytes16 a) s = word_bytereverse v /\
         read (memory :> bytes8(word_add a (word 2))) s = t /\
         read (memory :> bytes(word_add a (word 3),2)) s =
         val ma + 256 * val mi`,
  REPEAT GEN_TAC THEN
  MP_TAC(CONV_RULE(DEPTH_CONV LENGTH_CONV)
   (ISPECL [`a:int64`; `tls_u16 v`; `[t:byte; ma; mi]`; `s:armstate`]
           S2N_SSL2C_BYTELIST_APPEND)) THEN
  REWRITE_TAC[LENGTH_TLS_U16; ARITH_RULE `2 + 3 = 5`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_SSL2C_BYTELIST3; S2N_SSL2C_BYTES2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_SSL2C_BYTES16 THEN ASM_REWRITE_TAC[]);;

let S2N_SSL2C_BYTES2_SPLIT = prove
 (`!(a:int64) x y s.
     read (memory :> bytes(a,2)) s = val x + 256 * val y
     ==> read (memory :> bytes8 a) s = x /\
         read (memory :> bytes8 (word_add a (word 1))) s = y`,
  REWRITE_TAC[GSYM S2N_SSL2C_BYTES2] THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`;
              READ_COMPONENT_COMPOSE; bytelist_clauses; CONS_11;
              BYTES8_ELEMENT; READ_ELEMENT] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Addresses that are not NULL: the stuffer header_in in the connection and *)
(* the 2 bytes of the version in the frame (the stack pointer is aligned).   *)
(* ------------------------------------------------------------------------- *)

let S2N_SSL2C_NONZERO = prove
 (`!(x:int64) k n. val x + n <= 2 EXP 64 /\ 0 < k /\ k < n
                   ==> ~(word_add x (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(x:int64) + k) MOD 2 EXP 64 = val x + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_SSL2C_LOCAL_NONZERO = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 64)) (word 56) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 64)) (word 56):int64 =
                         word_sub x (word 8)`; WORD_SUB_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `aligned 16 (word 8:int64)` THEN
  REWRITE_TAC[ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The branches and the values computed: HI after a CMP with 4; the top bit *)
(* of the length and the length without it (EOR); the fragment length; the  *)
(* code of the version (UBFIZ, ADD and the shift).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_SSL2C_HI4 = prove
 (`!a:int32.
     (&(val a) - &4:int = &(val(word_sub a (word 4))) /\
      ~(val(word_sub a (word 4)) = 0)) <=> 4 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 4:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_SSL2C_BIT15 = prove
 (`!v:int16. bit 15 v <=> 32768 <= val v`,
  GEN_TAC THEN REWRITE_TAC[BIT_VAL] THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_CASES_TAC `32768 <= val(v:int16)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(v:int16) DIV 32768 = 1` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(v:int16) - 32768` THEN
      ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `val(v:int16) DIV 32768 = 0` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV]]);;

let S2N_SSL2C_XOR_AND = prove
 (`!v:int16. bit 15 v
             ==> word_xor (word_zx v:int32) (word 32768) =
                 word_and (word_zx v) (word 32767)`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[BIT_WORD_XOR; BIT_WORD_AND; BIT_WORD_ZX; DIMINDEX_16;
              DIMINDEX_32; BIT_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[BIT_TRIVIAL; DIMINDEX_16; ARITH]);;

let S2N_SSL2C_XOR = prove
 (`!v:int16. bit 15 v
             ==> val(word_xor (word_zx v:int32) (word 32768)) = val v - 32768`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[S2N_SSL2C_XOR_AND] THEN
  REWRITE_TAC[MESON[ARITH_RULE `32767 = 2 EXP 15 - 1`]
   `word 32767:int32 = word(2 EXP 15 - 1)`] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_16; DIMINDEX_32; ARITH] THEN
  UNDISCH_TAC `bit 15 (v:int16)` THEN REWRITE_TAC[S2N_SSL2C_BIT15] THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC);;

let S2N_SSL2C_FRAGLEN = prove
 (`!v:int16 rc wc:int32.
     bit 15 v /\ val rc + 2 <= val wc /\
     val(word_add rc (word 2)) = val rc + 2 /\
     ~(val v - 32768 < val wc - (val rc + 2))
     ==> word_zx (word_sub (word_add (word_xor (word_zx v) (word 32768))
                                     (word_add rc (word 2))) wc):int16 =
         word (val v - 32768 - (val wc - (val rc + 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a b) c:int32 =
                         word_sub a (word_sub c b)`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SSL2C_XOR) THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_SSL2C_VERSION = prove
 (`!(ma:byte) (mi:byte).
     word_zx (word_add (word_zx mi:int32)
               (word_shl (word_add (word_shl (word_subword (word_zx ma:int32)
                                                           (0,6):int32) 2)
                                   (word_zx ma)) 1)):byte =
     word (10 * val ma + val mi)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [word_zx] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD_SUBWORD; VAL_WORD_ZX_GEN;
              DIMINDEX_8; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  MP_TAC(ISPEC `ma:byte` VAL_BOUND) THEN MP_TAC(ISPEC `mi:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`val(ma:byte)`,`x:num`) THEN SPEC_TAC(`val(mi:byte)`,`y:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REPEAT(W(fun (asl,w) ->
    let is_mod32 u = is_binary "MOD" u && rand u = `4294967296` in
    let t = find_term (fun t -> is_mod32 t &&
                         not(can (find_term is_mod32) (lhand t))) w in
    SUBGOAL_THEN (mk_eq(t,lhand t)) SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC])) THEN
  SUBGOAL_THEN
   `10 * x + y = (y + 2 * (4 * x MOD 64 + x)) + 256 * (2 * (x DIV 64))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`x:num`; `64`] DIVISION) THEN ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* The simulation: the calls keyed by their entry addresses (the case of a   *)
(* NULL data pointer of the blob is split after s2n_stuffer_read_uint16; the *)
(* 2 bytes of the version are split into bytes after s2n_stuffer_read_bytes, *)
(* and the address of the store of the version is normalised before          *)
(* s2n_stuffer_reread), and S2N_SSL2C_BRANCH_TAC at the branches on the      *)
(* data.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SSL2C_PC_VALUE (asl,w) =
  let st = rand w in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
     lhand(concl th) = mk_comb(`read PC:armstate->int64`,st)) asl)));;

let S2N_SSL2C_BRANCH_TAC =
  let rws = [WORD_ZX_ZX_32_64; S2N_SSL2C_HI4; BIT_WORD_ZX; DIMINDEX_16;
             DIMINDEX_32; DIMINDEX_64; ARITH; NOCARRY_WORD_SUB; NOT_LE] in
  let b15 = `bit 15 (v:int16)` in
  W(fun (asl,w as gl) ->
    let p,_ = dest_cond(S2N_SSL2C_PC_VALUE gl) in
    let mentions_const c = can (find_term (fun t ->
      match t with Const(n,_) -> n = c | _ -> false)) p in
    let has th = exists (fun (_,th') -> concl th' = th) asl in
    (if mentions_const "word_xor" then
       ASM_CASES_TAC
        `val(v:int16) - 32768 < val(wc:int32) - (val(rc:int32) + 2)`
     else if can (find_term ((=) `v:int16`)) p &&
             not(has b15) && not(has(mk_neg b15))
     then ASM_CASES_TAC b15 else ALL_TAC) THEN
    W(fun (asl,w) ->
      let extra =
        if exists (fun (_,th) -> concl th = b15) asl
        then [MP (SPEC `v:int16` S2N_SSL2C_XOR) (ASSUME b15)] else [] in
      S2N_PC_TAC (rws @ extra)) THEN
    W(fun gl' -> if is_cond(S2N_SSL2C_PC_VALUE gl')
                 then FAIL_TAC "S2N_SSL2C_BRANCH_TAC: unresolved"
                 else ALL_TAC));;

let S2N_SSLV2_RECORD_HEADER_PARSE_INCONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SSLV2_RECORD_HEADER_PARSE_INCONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SSLV2_RECORD_HEADER_PARSE_INCONN_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and r8 = sim S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and r16 = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rb = sim S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rr = sim S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  let r16call k =
    r16 [`word_add conn (word 1632):int64`; `fl:int64`; `bdata:int64`;
         `bsize:int32`; `rc:int32`; `wc:int32`; `word_bytereverse v:int16`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE]) THEN
    ASM_CASES_TAC `bdata:int64 = word 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC
  and r8call k =
    r8 [`word_add conn (word 1632):int64`; `rt:int64`; `bdata:int64`;
        `bsize:int32`; `word_add rc (word 2):int32`; `wc:int32`; `t:byte`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k
  and rbcall k =
    SUBGOAL_THEN (mk_eq(mk_comb(`read W2:armstate->int32`,state(k-1)),
                        `word 2:int32`)) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    rb [`word_add conn (word 1632):int64`; `read X1 s`; `word 2:int32`;
        `bdata:int64`; `bsize:int32`; `word_add rc (word 3):int32`;
        `wc:int32`; `val(ma:byte) + 256 * val(mi:byte)`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k THEN
    W(fun (asl,w) ->
      let l = `read (memory :> bytes(word_add (word_sub stackpointer
                                              (word 64)) (word 56),2))` in
      let thl = filter (fun (_,th) -> is_eq(concl th) &&
                  (match lhand(concl th) with
                     Comb(c,Var(_,_)) -> c = l | _ -> false)) asl in
      if thl = [] then ALL_TAC else
      STRIP_ASSUME_TAC(CONV_RULE
        (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (MATCH_MP S2N_SSL2C_BYTES2_SPLIT (snd(hd thl)))))
  and rrcall k =
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
    rr [`word_add conn (word 1632):int64`; `pc:num`; `read X30 s`;
        `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint8", r8call;
    layout "s2n_stuffer_read_uint16", r16call;
    layout "s2n_stuffer_read_bytes", rbcall;
    layout "s2n_stuffer_reread", rrcall]) in
  let rec go gl =
    (run THEN
     W(fun gl' ->
       let v = S2N_SSL2C_PC_VALUE gl' in
       if v = `returnaddress:int64` then ALL_TAC
       else if is_cond v then S2N_SSL2C_BRANCH_TAC THEN go
       else FAIL_TAC "stuck")) gl in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and finish =
    S2N_FINAL_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_SSL2C_VERSION] THEN
    ASM_SIMP_TAC[S2N_SSL2C_FRAGLEN] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `rt:int64`; `cpv:int64`; `fl:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `v:int16`;
    `t:byte`; `ma:byte`; `mi:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + 5` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Fewer than 5 bytes: the error report *)
    SUBGOAL_THEN `~(4 < val(wc:int32) - val(rc:int32))` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    init THEN go THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `4 < val(wc:int32) - val(rc:int32) /\
    val(word_add rc (word 2):int32) = val rc + 2 /\
    val(word_add rc (word 3):int32) = val rc + 3 /\
    val rc + 2 <= val wc /\ val rc + 3 <= val wc /\
    ~(val wc < val rc + 2) /\ ~(val wc < (val rc + 2) + 1) /\
    ~(val wc < (val rc + 3) + 2) /\ val(word 2:int32) = 2 /\
    val(word_sub wc (word_add rc (word 2)):int32) = val wc - (val rc + 2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32; VAL_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    SUBGOAL_THEN `(val(rc:int32) + 2) MOD 4294967296 = val rc + 2 /\
                  (val(rc:int32) + 3) MOD 4294967296 = val rc + 3`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_ADD; VAL_WORD;
                    DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1632):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SSL2C_NONZERO THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  init THEN
  ASSUME_TAC(UNDISCH(SPEC `stackpointer:int64` S2N_SSL2C_LOCAL_NONZERO)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SSL2C_SPLIT o
    check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `APPEND (tls_u16 v) [t:byte; ma; mi]`)) THEN
  SUBGOAL_THEN
   `!k. word_add (word_add bdata (word(val(rc:int32)))) (word k):int64 =
        word_add bdata (word(val rc + k))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
  go THEN finish);;
