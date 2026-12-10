(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_header_parse_vb_spec.ml: the proof of  *)
(* s2n_record_header_parse_proof.ml (the error report for fewer than 5       *)
(* bytes, then the calls of s2n_stuffer_read_uint8, of s2n_stuffer_read_     *)
(* uint16 twice and of s2n_stuffer_reread, with the tests of the content     *)
(* type, of the flag record_version_recorded and of the version, and their   *)
(* error reports), whose lemmas and tactics are copied with the prefix       *)
(* S2N_RHV_, with the clause about the two version bytes on every path: the  *)
(* branches of its condition are decided by the case facts that the          *)
(* simulation has made, and the bytes are those of the stores that the path  *)
(* has made (the recording of the version) or the initial ones.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_header_parse_vb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_header_parse"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The 5 header bytes in memory: the byte t and the 16-bit words that        *)
(* s2n_stuffer_read_uint16 reads (bytes16 reads little-endian, so they are   *)
(* the byte reversals of v and len).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_RHV_VAL_BYTEREVERSE = prove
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

let S2N_RHV_TLS_U16 = prove
 (`!v:int16. tls_u16 v = [word(val v DIV 256); word(val v MOD 256)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[CONS_11] THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RHV_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RHV_BYTES16 = prove
 (`!(a:int64) v s.
     read (memory :> bytelist(a,2)) s = tls_u16 v
     ==> read (memory :> bytes16 a) s = word_bytereverse v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_TLS_U16] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[S2N_RHV_READ_BYTES16] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[S2N_RHV_VAL_BYTEREVERSE; S2N_RHV_TLS_U16] THEN
  REWRITE_TAC[num_of_bytelist; VAL_WORD; DIMINDEX_8] THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(v:int16) DIV 256 < 256 /\ val v MOD 256 < 256`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_RHV_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_RHV_SPLIT = prove
 (`!(a:int64) t v len s.
     read (memory :> bytelist(a,5)) s =
     CONS t (APPEND (tls_u16 v) (tls_u16 len))
     ==> read (memory :> bytes8 a) s = t /\
         read (memory :> bytes16(word_add a (word 1))) s =
         word_bytereverse v /\
         read (memory :> bytes16(word_add a (word 3))) s =
         word_bytereverse len`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `5 = SUC 4`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; CONS_11; BYTES8_ELEMENT; READ_ELEMENT] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`word_add a (word 1):int64`; `tls_u16 v`; `tls_u16 len`;
                 `s:armstate`] S2N_RHV_BYTELIST_APPEND) THEN
  REWRITE_TAC[LENGTH_TLS_U16; ARITH_RULE `2 + 2 = 4`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC S2N_RHV_BYTES16 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The addresses of the stuffer header_in and of the outputs at h + 2 and    *)
(* h + 4 are not NULL.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RHV_NONZERO = prove
 (`!(x:int64) k n. val x + n <= 2 EXP 64 /\ 0 < k /\ k < n
                   ==> ~(word_add x (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(x:int64) + k) MOD 2 EXP 64 = val x + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The conditions of the branches: HI after a CMP with 4, 3 and 33 (from     *)
(* S2N_WORD_HI_LEMMA), the test of the content type, the version computed   *)
(* by the code (from the 16-bit v zero-extended to 32 bits), and zero        *)
(* extensions of bytes and their comparisons.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RHV_HI4 = prove
 (`!a:int32.
     (&(val a) - &4:int = &(val(word_sub a (word 4))) /\
      ~(val(word_sub a (word 4)) = 0)) <=> 4 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 4:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_RHV_HI3 = prove
 (`!a:int32.
     (&(val a) - &3:int = &(val(word_sub a (word 3))) /\
      ~(val(word_sub a (word 3)) = 0)) <=> 3 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 3:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_RHV_HI33 = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_RHV_VAL_ZX8 = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]);;

let S2N_RHV_TYPE = prove
 (`!t:byte. 3 < val(word_sub (word_zx t:int32) (word 20)) <=>
            ~(20 <= val t /\ val t <= 23)`,
  GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; S2N_RHV_VAL_ZX8; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `t:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_RHV_VERSION = prove
 (`!v:int16.
     word_and (word_add (word_zx v)
               (word_shl (word_add (word_ushr (word_zx v) 8)
                                   (word_shl (word_ushr (word_zx v) 8) 2)) 1))
              (word 255):int32 =
     word_zx (s2n_record_version_gcc13_O2 v)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; s2n_record_version_gcc13_O2] THEN
  REWRITE_TAC[MESON[ARITH_RULE `255 = 2 EXP 8 - 1`]
   `word 255:int32 = word(2 EXP 8 - 1)`] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; VAL_WORD_ZX_GEN; VAL_WORD;
              VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_8;
              DIMINDEX_16; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`val(v:int16)`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  REPEAT(W(fun (asl,w) ->
    let is_mod32 u = is_binary "MOD" u && rand u = `4294967296` in
    let t = find_term (fun t -> is_mod32 t &&
                         not(can (find_term is_mod32) (lhand t))) w in
    SUBGOAL_THEN (mk_eq(t,lhand t)) SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC])) THEN
  SUBGOAL_THEN `n + 2 * (n DIV 256 + 4 * n DIV 256) =
                256 * (n DIV 256) + (10 * n DIV 256 + n MOD 256)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `256`] DIVISION) THEN ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD]]);;

let S2N_RHV_ZX_EQ_0 = prove
 (`!x:byte. word_zx x:int32 = word 0 <=> x = word 0`,
  CONV_TAC WORD_BLAST);;

let S2N_RHV_ZX_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int32):byte = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_RHV_ZX_INJ = prove
 (`!a b:byte. word_zx a:int32 = word_zx b <=> a = b`,
  CONV_TAC WORD_BLAST);;

let S2N_RHV_SUB_EQ_0 = prove
 (`!x y:int32. val(word_sub x y) = 0 <=> x = y`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;

let S2N_RHV_ZX33 = WORD_REDUCE_CONV `word_zx (word 33:int32):byte`;;

(* The flags byte after the ORR of bit 0, stored back as a byte.             *)

let S2N_RHV_OR1 = prove
 (`!x:byte. word_zx(word_or (word_zx x:int32) (word 1)):byte =
            word_or x (word 1)`,
  CONV_TAC WORD_BLAST);;

let S2N_RHV_OR1_BIT = prove
 (`!x:byte. bit 0 x ==> word_or x (word 1) = x`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
  REWRITE_TAC[BIT_WORD_OR; BIT_WORD_1; DIMINDEX_8] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The simulation. S2N_RHV_BRANCH_TAC, at a branch on the data, makes the    *)
(* case splits on the fields its condition mentions (unless an earlier       *)
(* branch made them) and resolves the branch with S2N_PC_TAC; S2N_RHV_GO_TAC *)
(* runs S2N_RUN_TAC and resolves the branches up to the return.              *)
(* ------------------------------------------------------------------------- *)

let S2N_RHV_PC_VALUE (asl,w) =
  let st = rand w in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
     lhand(concl th) = mk_comb(`read PC:armstate->int64`,st)) asl)));;

let S2N_RHV_CASES_TAC tm =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = tm || concl th = mk_neg tm) asl
    then ALL_TAC else ASM_CASES_TAC tm);;

let S2N_RHV_BRANCH_TAC =
  let rws = [WORD_ZX_ZX_32_64; S2N_RHV_HI4; S2N_RHV_HI3; S2N_RHV_TYPE;
             S2N_RHV_ZX_EQ_0; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
             DIMINDEX_64; ARITH; S2N_RHV_VERSION; S2N_RHV_HI33;
             S2N_RHV_VAL_ZX8; NOT_LT; S2N_RHV_ZX_ZX8; S2N_RHV_SUB_EQ_0;
             S2N_RHV_ZX_INJ; WORD_ZX_0; VAL_EQ_0; VAL_WORD_0;
             WORD_SUB_EQ_0; S2N_RHV_ZX33] in
  let mentions v tm = can (find_term ((=) v)) tm in
  W(fun gl ->
    let p,_ = dest_cond(S2N_RHV_PC_VALUE gl) in
    (if mentions `fl:byte` p then S2N_RHV_CASES_TAC `bit 0 (fl:byte)`
     else ALL_TAC) THEN
    (if mentions `est:byte` p then S2N_RHV_CASES_TAC `est:byte = word 0`
     else ALL_TAC) THEN
    (if mentions `t:byte` p
     then S2N_RHV_CASES_TAC `20 <= val(t:byte) /\ val t <= 23`
     else ALL_TAC) THEN
    (if mentions `apv:byte` p then
       S2N_RHV_CASES_TAC `val(apv:byte) <= 33` THEN
       W(fun (asl,w) ->
         if exists (fun (_,th) -> concl th = `val(apv:byte) <= 33`) asl
         then S2N_RHV_CASES_TAC `s2n_record_version_gcc13_O2 v = apv`
         else S2N_RHV_CASES_TAC `s2n_record_version_gcc13_O2 v = word 33`)
     else ALL_TAC) THEN
    S2N_PC_TAC rws THEN
    W(fun gl' -> if is_cond(S2N_RHV_PC_VALUE gl')
                 then FAIL_TAC "S2N_RHV_BRANCH_TAC: unresolved"
                 else ALL_TAC));;

let S2N_RHV_GO_TAC run =
  let rec go gl =
    (run THEN
     W(fun gl' ->
       let v = S2N_RHV_PC_VALUE gl' in
       if v = `returnaddress:int64` then ALL_TAC
       else if is_cond v then S2N_RHV_BRANCH_TAC THEN go
       else FAIL_TAC "S2N_RHV_GO_TAC: stuck")) gl in
  go;;

let S2N_RHV_FINISH_TAC =
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_RHV_VERSION; S2N_RHV_ZX_ZX8;
              S2N_RHV_OR1] THEN
  ASM_SIMP_TAC[S2N_RHV_OR1_BIT] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

(* ------------------------------------------------------------------------- *)
(* The proof. The callees are called with the arguments of the call they    *)
(* are at (the two calls of s2n_stuffer_read_uint16 are told apart by x1),   *)
(* and the case of a NULL data pointer of the blob is split after the call   *)
(* of s2n_stuffer_read_uint8, which then fails.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and r8 = sim S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and r16 = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rr = sim S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let r8call k =
    r8 [`word_add conn (word 1632):int64`; `h:int64`; `bdata:int64`;
        `bsize:int32`; `rc:int32`; `wc:int32`; `t:byte`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k THEN
    ASM_CASES_TAC `bdata:int64 = word 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC
  and r16call k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let x1 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                 lhand(concl th) = mk_comb(`read X1:armstate->int64`,s))
                 asl))) in
      if x1 = `word_add h (word 2):int64` then
        r16 [`word_add conn (word 1632):int64`; `word_add h (word 2):int64`;
             `bdata:int64`; `bsize:int32`; `word_add rc (word 1):int32`;
             `wc:int32`; `word_bytereverse v:int16`; `pc:num`; `read X30 s`;
             `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
             `ea:int64`; `el:num`; `ev:num`] k
      else
        r16 [`word_add conn (word 1632):int64`; `word_add h (word 4):int64`;
             `bdata:int64`; `bsize:int32`; `word_add rc (word 3):int32`;
             `wc:int32`; `word_bytereverse len:int16`; `pc:num`;
             `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE])
  and rrcall k =
    rr [`word_add conn (word 1632):int64`; `pc:num`; `read X30 s`;
        `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k in
  let go = S2N_RHV_GO_TAC (S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint8", r8call;
    layout "s2n_stuffer_read_uint16", r16call;
    layout "s2n_stuffer_reread", rrcall]))
  and init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `h:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `t:byte`; `v:int16`;
    `len:int16`; `est:byte`; `apv:byte`; `fl:byte`; `lrv:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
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
    init THEN go THEN S2N_RHV_FINISH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `4 < val(wc:int32) - val(rc:int32) /\
    val(word_add rc (word 1):int32) = val rc + 1 /\
    val(word_add rc (word 3):int32) = val rc + 3 /\
    val rc + 1 <= val wc /\ val rc + 3 <= val wc /\
    ~(val wc < val rc + 1) /\ ~(val wc < (val rc + 1) + 2) /\
    ~(val wc < (val rc + 3) + 2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32; VAL_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1632):int64 = word 0) /\
                ~(word_add h (word 2):int64 = word 0) /\
                ~(word_add h (word 4):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_RHV_NONZERO THENL
     [EXISTS_TAC `4280`; EXISTS_TAC `6`; EXISTS_TAC `6`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  init THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_RHV_SPLIT o
    check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))`)) THEN
  SUBGOAL_THEN
   `!k. word_add (word_add bdata (word(val(rc:int32)))) (word k):int64 =
        word_add bdata (word(val rc + k))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
  go THEN S2N_RHV_FINISH_TAC);;
