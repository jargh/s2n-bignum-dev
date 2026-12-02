(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_write_hex_spec.ml: the paths of a     *)
(* NULL stuffer, a NULL blob and a full stuffer (the error reports of the    *)
(* callees), of an empty blob (no digits), and the loop over the bytes, by   *)
(* ENSURES_WHILE_UP_TAC from the entry (through the calls of the checks and  *)
(* of s2n_stuffer_reserve_space) to the first load of the loop (PC1) and the *)
(* comparison of the pointers (PC2), and from there through                  *)
(* s2n_stuffer_skip_write to the return. The invariant after i bytes gives   *)
(* the 2 * i digits of the first i bytes as a list in memory; each iteration *)
(* adds the two digits of the byte i, whose table entries come from the      *)
(* bytes of the image at the exact addresses of the two loads (TABLE_TAC).   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_hex_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITE_HEX_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_write_hex"];;

(* ------------------------------------------------------------------------- *)
(* Lists of bytes in memory: an element, the length, two bytes after a       *)
(* prefix; the prefixes of a list one element longer; the encoding of an     *)
(* append and its length.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SWH_BYTELIST_EL = prove
 (`!i (a:int64) n l s.
     read (memory :> bytelist(a,n)) s = l /\ i < n
     ==> read (memory :> bytes8(word_add a (word i))) s = EL i l`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[LT_SUC; LT_0; LT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT] THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EL; HD; WORD_ADD_0];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
    REWRITE_TAC[EL; TL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`word_add a (word 1):int64`; `n':num`;
      `read (bytelist (word_add a (word 1),n')) (read memory s)`;
      `s:armstate`]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD1] THEN
    REWRITE_TAC[ADD_SYM]]);;

let S2N_SWH_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SWH_BYTELIST_1 = prove
 (`!(x:int64) m. read (bytelist(x,SUC 0)) m = [m x]`,
  REWRITE_TAC[bytelist_clauses]);;

let S2N_SWH_BYTELIST_SNOC2 = prove
 (`!(a:int64) (p:byte list) c1 c2 s.
     read (memory :> bytelist(a,LENGTH p)) s = p /\
     read (memory :> bytes8(word_add a (word(LENGTH p)))) s = c1 /\
     read (memory :> bytes8(word_add a (word(LENGTH p + 1)))) s = c2
     ==> read (memory :> bytelist(a,LENGTH p + 2)) s = APPEND p [c1; c2]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`p:byte list`,`l1:byte list`; `[c1:byte; c2]`,`l2:byte list`;
               `a:int64`,`pc:int64`;
               `read memory (s:armstate)`,`s:int64->byte`]
    (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH_RULE `SUC(SUC 0) = 2`] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; CONS_11] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT;
                              READ_ELEMENT]) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_SWH_SUB_LIST_SNOC = prove
 (`!(l:A list) i. i < LENGTH l
       ==> SUB_LIST(0,SUC i) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; EL; HD; TL; APPEND; LT_SUC; LT_0] THEN
  ASM_SIMP_TAC[]);;

let S2N_SWH_HEX_APPEND = prove
 (`!l1 l2. s2n_hex_gcc13_O2 (APPEND l1 l2) =
           APPEND (s2n_hex_gcc13_O2 l1) (s2n_hex_gcc13_O2 l2)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; s2n_hex_gcc13_O2]);;

let S2N_SWH_HEX_LENGTH = prove
 (`!l. LENGTH(s2n_hex_gcc13_O2 l) = 2 * LENGTH l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; s2n_hex_gcc13_O2] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The table rodata_value_to_hex of the image: its 16 bytes as a numeral,    *)
(* and the digit of each nibble at word(pc + rodata_value_to_hex + j).       *)
(* ------------------------------------------------------------------------- *)

let S2N_SWH_TABLE_BYTES =
  let chunk = "rodata_value_to_hex" in
  let th1 = REWRITE_RULE
   [s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk; bytes_loaded;
    READ_BYTELIST_EQ_BYTES]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  CONV_RULE (RAND_CONV
   (DEPTH_CONV LENGTH_CONV THENC REWRITE_CONV[] THENC
    REWRITE_CONV[num_of_bytelist] THENC DEPTH_CONV WORD_NUM_RED_CONV THENC
    NUM_REDUCE_CONV)) th1;;

let S2N_SWH_TABLE = prove
 (`!pc s j. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
            j < 16
            ==> read (memory :> bytes8(word(pc + rodata_value_to_hex + j))) s =
                s2n_hex_digit_gcc13_O2 j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC S2N_SWH_TABLE_BYTES THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes8(word(pc + rodata_value_to_hex + j))) s =
    word(read (memory :> bytes(word(pc + rodata_value_to_hex),16)) s
         DIV 2 EXP (8 * j) MOD 2 EXP 8)`
  SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
    ASM_SIMP_TAC[ARITH_RULE `j < 16 ==> MIN (16 - j) 1 = 1`] THEN
    REWRITE_TAC[bytes8; asword; through; read; GSYM WORD_ADD; ADD_ASSOC] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REWRITE_TAC[read];
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `j < 16` THEN SPEC_TAC(`j:num`,`j:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    REWRITE_TAC[s2n_hex_digit_gcc13_O2] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Word facts: the size doubled as the code computes it, the zero extension  *)
(* of a 32-bit value, and the table of the image.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SWH_TWICE = prove
 (`!isize:int32. val isize < 2 EXP 31
     ==> word_zx(word_shl (word_zx isize:int64) 1):int32 =
         word(2 * val isize) /\
         val(word(2 * val isize):int32) = 2 * val isize`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_SHL; VAL_WORD;
                DIMINDEX_32; DIMINDEX_64; EXP_1] THEN
    SUBGOAL_THEN `val(isize:int32) MOD 2 EXP 64 = val isize` SUBST1_TAC
    THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(2 * val(isize:int32)) MOD 2 EXP 64 = 2 * val isize`
    SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC];
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC]);;

let S2N_SWH_ZX_EQ_0 = prove
 (`!x:int32. word_zx x:int64 = word 0 <=> val x = 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_SWH_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN SIMP_TAC[VAL_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The calls: the two checks, the reservation and the skip of the digits,    *)
(* with the size argument 2 * isize as the code computes it in W1.           *)
(* ------------------------------------------------------------------------- *)

let S2N_SWH_RUN_UNTIL_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if mem n stops then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_SWH_W1_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (vsubst [s,`s:armstate`]
                   `read W1 s = word(2 * val(isize:int32)):int32`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_SIMP_TAC[WORD_ZX_ZX_32_64; S2N_SWH_TWICE];
      ALL_TAC]);;

(* The reservation and the skip at the size word(2 * val isize), with its    *)
(* value 2 * val isize under the bound on isize                              *)

let S2N_SWH_SIZE_RULE th =
  let vs = fst(strip_forall(concl th)) in
  let nv = el 1 vs in
  let th1 = INST [`word(2 * val(isize:int32)):int32`,nv] (SPEC_ALL th) in
  let eq = CONJUNCT2(UNDISCH(SPEC `isize:int32` S2N_SWH_TWICE)) in
  let th2 = REWRITE_RULE[IMP_IMP]
             (DISCH `val(isize:int32) < 2 EXP 31` (REWRITE_RULE[eq] th1)) in
  GENL (hd vs :: `isize:int32` :: tl(tl vs)) th2;;

let S2N_SWH_RS_TH =
  S2N_SWH_SIZE_RULE
   S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_SWH_SW_TH =
  S2N_SWH_SIZE_RULE S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_SWH_RUN_TAC stops =
  let ex = S2N_STUFFER_WRITE_HEX_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let tail = [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
              `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  S2N_SWH_RUN_UNTIL_TAC (ex,
   [layout "s2n_stuffer_validate",
    (fun k -> S2N_SUBROUTINE_SIM_TAC
       (lth,ex,S2N_STUFFER_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       ([`stuffer:int64`] @ tail) k);
    layout "s2n_blob_validate",
    (fun k -> S2N_SUBROUTINE_SIM_TAC
       (lth,ex,S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       ([`inb:int64`] @ tail) k);
    layout "s2n_stuffer_reserve_space",
    (fun k -> S2N_SWH_W1_TAC THEN S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_SWH_RS_TH)
       ([`stuffer:int64`; `isize:int32`; `size:int32`; `wc:int32`;
         `fl:byte`] @ tail) k);
    layout "s2n_stuffer_skip_write",
    (fun k -> S2N_SWH_W1_TAC THEN S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_SWH_SW_TH)
       ([`stuffer:int64`; `isize:int32`; `size:int32`; `wc:int32`;
         `hwm:int32`; `fl:byte`] @ tail) k)],
   stops);;

(* A run that resolves the branch on the size of the blob                    *)

let s2n_swh_to_tac stops =
  S2N_SWH_RUN_TAC stops THEN
  W(fun (asl,w) ->
    if exists (fun (_,th) -> is_eq(concl th) &&
               is_cond(rand(concl th)) &&
               (match lhand(concl th) with
                  Comb(Comb(Const("read",_),Const("PC",_)),_) -> true
                | _ -> false)) asl
    then S2N_PC_TAC[S2N_SWH_ZX_EQ_0; S2N_SWH_VAL_ZX] THEN S2N_SWH_RUN_TAC stops
    else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop after i bytes, at the first load (PC1) and at   *)
(* the comparison of the pointers (PC2).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SWH_PC1 =
  mk_binop `(+):num->num->num` `pc:num`
   (mk_small_numeral(layout "s2n_stuffer_write_hex" + 0x70));;

let S2N_SWH_PC2 =
  mk_binop `(+):num->num->num` `pc:num`
   (mk_small_numeral(layout "s2n_stuffer_write_hex" + 0x94));;

let s2n_swh_inv = `\i s.
    read X0 s = word_add (word pc) (word rodata_value_to_hex) /\
    read X1 s =
    word_add (word_add bdata (word(val(wc:int32)))) (word(2 * i)) /\
    read X2 s = word_add idata (word i) /\
    read X4 s = word_add idata (word_zx(isize:int32)) /\
    read X19 s = stuffer /\ read X20 s = word 0 /\ read X21 s = inb /\
    read X22 s = word_zx isize /\
    read X23 s = word_shl (word_zx isize) 1 /\
    read SP s = word_sub stackpointer (word 64) /\
    read X29 s = word_sub stackpointer (word 64) /\
    read (memory :> bytes64 (word_sub stackpointer (word 64))) s =
    x29_init /\
    read (memory :> bytes64 (word_add (word_sub stackpointer (word 64))
                                      (word 8))) s = returnaddress /\
    read (memory :> bytes64 (word_add (word_sub stackpointer (word 64))
                                      (word 16))) s = x19_init /\
    read (memory :> bytes64 (word_add (word_sub stackpointer (word 64))
                                      (word 24))) s = x20_init /\
    read (memory :> bytes64 (word_add (word_sub stackpointer (word 64))
                                      (word 32))) s = x21_init /\
    read (memory :> bytes64 (word_add (word_sub stackpointer (word 64))
                                      (word 40))) s = x22_init /\
    read (memory :> bytes64 (word_add (word_sub stackpointer (word 64))
                                      (word 48))) s = x23_init /\
    read (memory :> bytes64 stuffer) s = bdata /\
    read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
    read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
    read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
    read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
    read (memory :> bytes64 inb) s = idata /\
    read (memory :> bytes32(word_add inb (word 8))) s = isize /\
    read (memory :> bytelist(idata,val isize)) s = ib /\
    read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
    read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
    word 0 /\
    read (memory :> bytes(ea,el)) s = ev /\
    read (memory :> bytelist(word_add bdata (word(val wc)),2 * i)) s =
    s2n_hex_gcc13_O2 (SUB_LIST(0,i) ib)`;;

(* ------------------------------------------------------------------------- *)
(* An iteration: the table entries at the addresses of the loads, the        *)
(* stored digits and the digits of the first i + 1 bytes.                    *)
(* ------------------------------------------------------------------------- *)

(* The value of a nibble of a byte and the table entry at the address of     *)
(* its load: the offset of the load, from the simulation of the step k + 1,  *)
(* is shown equal to the nibble by WORD_BLAST                                *)

let S2N_SWH_NIB_HI = prove
 (`!b:byte. word_zx(word_ushr b 4):int64 = word(val b DIV 16)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_USHR;
    VAL_WORD; DIMINDEX_8; DIMINDEX_64] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `val(b:byte) DIV 16 < 18446744073709551616` ASSUME_TAC THENL
   [UNDISCH_TAC `val(b:byte) < 2 EXP 8` THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]]);;

let S2N_SWH_NIB_LO = prove
 (`!b:byte. word_zx(word_and b (word 15)):int64 = word(val b MOD 16)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_8; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `15 = 2 EXP 4 - 1`; VAL_WORD_AND_MASK_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `val(b:byte) MOD 16 < 18446744073709551616` ASSUME_TAC THENL
   [MP_TAC(SPECL [`val(b:byte)`; `16`] MOD_LT_EQ) THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]]);;

let S2N_SWH_TABLE_TAC k =
  W(fun (asl,w) ->
    let sk = mk_var("s"^string_of_int k,`:armstate`)
    and sk' = mk_var("s"^string_of_int (k+1),`:armstate`) in
    let th = ARM_CONV (snd S2N_STUFFER_WRITE_HEX_GCC13_O2_EXEC) (map snd asl)
               (list_mk_comb(`arm`,[sk;sk'])) in
    let rd = find_term (fun t -> match t with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes8",_),_))),s) -> s = sk
      | _ -> false) (concl th) in
    let addr = rand(rand(rand(rator rd))) in
    let off = rand addr in
    let b = `EL i (ib:byte list)` in
    let hi = can (find_term (fun t -> match t with
        Comb(Comb(Const("word_ushr",_),_),_) -> true | _ -> false)) off in
    let nib = if hi then `word_zx(word_ushr (EL i (ib:byte list)) 4):int64`
              else `word_zx(word_and (EL i (ib:byte list)) (word 15)):int64` in
    let n = if hi then `val(EL i (ib:byte list)) DIV 16`
            else `val(EL i (ib:byte list)) MOD 16` in
    let eq1 = WORD_BLAST (mk_eq(off,nib)) in
    let eq2 = if hi then SPEC b S2N_SWH_NIB_HI else SPEC b S2N_SWH_NIB_LO in
    let nlt = prove(mk_binop `(<):num->num->bool` n `16`,
      if hi then MP_TAC(ISPEC b VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
                 ARITH_TAC
      else REWRITE_TAC[MOD_LT_EQ; ARITH_EQ]) in
    let aeq = prove(mk_eq(addr, mk_comb(`word:num->int64`,
                 mk_binop `(+):num->num->num` `pc + rodata_value_to_hex` n)),
      REWRITE_TAC[eq1; eq2; GSYM WORD_ADD; ADD_ASSOC]) in
    let lth = snd(find (fun (_,t) -> match concl t with
        Comb(Comb(Comb(Const("aligned_bytes_loaded",_),s),_),_) -> s = sk
      | _ -> false) asl) in
    let fth = MP (SPECL [`pc:num`; sk; n] S2N_SWH_TABLE) (CONJ lth nlt) in
    ASSUME_TAC(REWRITE_RULE[SYM aeq; ADD_ASSOC] fth));;

(* Chains of zero extensions of the stored digits                            *)

let S2N_SWH_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SWH_ZX_CONV =
  SIMP_CONV[S2N_SWH_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

(* The digits of the first i + 1 bytes, and the comparison of the pointers   *)
(* at the end of an iteration                                                *)

let S2N_SWH_HEX_SNOC = prove
 (`!l i. i < LENGTH l
         ==> s2n_hex_gcc13_O2 (SUB_LIST(0,i + 1) l) =
             APPEND (s2n_hex_gcc13_O2 (SUB_LIST(0,i) l))
              [s2n_hex_digit_gcc13_O2 (val (EL i l) DIV 16);
               s2n_hex_digit_gcc13_O2 (val (EL i l) MOD 16)]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD1] THEN
  ASM_SIMP_TAC[S2N_SWH_SUB_LIST_SNOC; S2N_SWH_HEX_APPEND; s2n_hex_gcc13_O2]);;

let S2N_SWH_CMP = prove
 (`!(idata:int64) (isize:int32) i.
     i <= val isize
     ==> (val(word_sub (word_add idata (word_zx isize))
                       (word_add idata (word i))) = 0 <=> i = val isize)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) x) (word_add a y) =
                         word_sub x y`] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; S2N_SWH_VAL_ZX; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `isize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY UNDISCH_TAC
     [`i <= val(isize:int32)`; `val(isize:int32) < 2 EXP 32`] THEN
    ARITH_TAC;
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The set-up, the paths that end at an error of a callee, and the path of   *)
(* the empty blob.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_swh_vars =
  [`stuffer:int64`; `inb:int64`; `bdata:int64`; `size:int32`; `wc:int32`;
   `hwm:int32`; `fl:byte`; `idata:int64`; `isize:int32`; `ib:byte list`;
   `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_swh_setup_tac =
  MAP_EVERY X_GEN_TAC s2n_swh_vars THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest);;

let s2n_swh_preserve_tac =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23`;;

let s2n_swh_error_path =
  s2n_swh_preserve_tac THEN ENSURES_INIT_TAC "s0" THEN
  S2N_SWH_RUN_TAC [] THEN S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);;

let s2n_swh_resolve t =
  W(fun (asl,w) ->
    let tth = TAC_PROOF((asl,t),ASM_REWRITE_TAC[]) in
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = t
      then STRIP_ASSUME_TAC(MP th tth) else NO_TAC)));;

(* The blob of no bytes: no iteration, the digits of []                      *)

let s2n_swh_empty_path =
  s2n_swh_preserve_tac THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SWH_LENGTH o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ib:byte list`)) THEN
  s2n_swh_to_tac [] THEN S2N_FINAL_TAC THEN
  SUBGOAL_THEN `ib:byte list = []` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_hex_gcc13_O2; MULT_CLAUSES; ADD_CLAUSES;
                  READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_HEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WRITE_HEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WRITE_HEX_GCC13_O2_EXEC in
  let pc1 = layout "s2n_stuffer_write_hex" + 0x70 in
  (* From the entry to the first load of the loop *)
  let entry_tac =
    ENSURES_INIT_TAC "s0" THEN s2n_swh_to_tac [pc1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES] THEN
    REWRITE_TAC[word_zx] THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; s2n_hex_gcc13_O2; READ_COMPONENT_COMPOSE;
                bytelist_clauses] THEN
    S2N_MONOTONE_MAYCHANGE_TAC
  (* An iteration: the two digits of the byte i after the first 2 * i *)
  and body_tac =
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `ib:byte list` then
        ASSUME_TAC(MATCH_MP S2N_SWH_BYTELIST_EL
          (CONJ th (ASSUME `i < val(isize:int32)`)))
      else NO_TAC) THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_SWH_TABLE_TAC 3 THEN
    ARM_STEPS_TAC ex (4--7) THEN S2N_SWH_TABLE_TAC 7 THEN
    ARM_STEPS_TAC ex (8--9) THEN
    RULE_ASSUM_TAC(fun th ->
      if free_in `s2n_hex_digit_gcc13_O2` (concl th) then
        CONV_RULE(RAND_CONV S2N_SWH_ZX_CONV) th else th) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SWH_LENGTH o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ib:byte list`)) THEN
    SUBGOAL_THEN
     `LENGTH(s2n_hex_gcc13_O2 (SUB_LIST(0,i) (ib:byte list))) = 2 * i`
    ASSUME_TAC THENL
     [REWRITE_TAC[S2N_SWH_HEX_LENGTH; LENGTH_SUB_LIST; SUB_0] THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i < val(isize:int32)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(fun th ->
      if free_in `s2n_hex_digit_gcc13_O2` (concl th) then
        REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th else th) THEN
    MP_TAC(ISPECL [`word_add bdata (word(val(wc:int32))):int64`;
                   `s2n_hex_gcc13_O2 (SUB_LIST(0,i) (ib:byte list))`;
                   `s2n_hex_digit_gcc13_O2 (val (EL i (ib:byte list)) DIV 16)`;
                   `s2n_hex_digit_gcc13_O2 (val (EL i (ib:byte list)) MOD 16)`;
                   `s9:armstate`] S2N_SWH_BYTELIST_SNOC2) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `i < LENGTH(ib:byte list)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[S2N_SWH_HEX_SNOC; ARITH_RULE `2 * (i + 1) = 2 * i + 2`] THEN
    CONJ_TAC THENL
     [REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
      ABBREV_TAC `n = val(isize:int32)` THEN S2N_MONOTONE_MAYCHANGE_TAC]
  (* Back to the first load while i < isize *)
  and back_tac =
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    SUBGOAL_THEN `i <= val(isize:int32)` ASSUME_TAC THENL
     [UNDISCH_TAC `i < val(isize:int32)` THEN ARITH_TAC; ALL_TAC] THEN
    S2N_PC_TAC[MATCH_MP S2N_SWH_CMP (ASSUME `i <= val(isize:int32)`)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
  (* The exit after the last byte: the skip of the digits and the return *)
  and exit_tac =
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    S2N_PC_TAC[MATCH_MP S2N_SWH_CMP (SPEC `val(isize:int32)` LE_REFL)] THEN
    S2N_SWH_RUN_TAC [] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SWH_LENGTH o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ib:byte list`)) THEN
    SUBGOAL_THEN `SUB_LIST(0,val(isize:int32)) (ib:byte list) = ib`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `LENGTH(ib:byte list)`
        then REWRITE_TAC[GSYM th; SUB_LIST_LENGTH] else NO_TAC);
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `SUB_LIST(0,val(isize:int32)) (ib:byte list) = ib`]) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  s2n_swh_setup_tac THEN
  (* A NULL stuffer, a NULL blob, a full stuffer *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_swh_error_path; ALL_TAC] THEN
  s2n_swh_resolve `~(stuffer:int64 = word 0)` THEN
  ASM_CASES_TAC `inb:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_swh_error_path; ALL_TAC] THEN
  s2n_swh_resolve `~(stuffer:int64 = word 0) /\ ~(inb:int64 = word 0)` THEN
  ASM_CASES_TAC `val(size:int32) < val(wc:int32) + 2 * val(isize:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [s2n_swh_resolve
     `val(size:int32) < val(wc:int32) + 2 * val(isize:int32)` THEN
    s2n_swh_error_path;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) + 2 * val(isize:int32) <= val(size:int32)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
  s2n_swh_resolve
   `val(wc:int32) + 2 * val(isize:int32) <= val(size:int32)` THEN
  (* An empty blob, and the loop *)
  ASM_CASES_TAC `val(isize:int32) = 0` THENL [s2n_swh_empty_path; ALL_TAC] THEN
  s2n_swh_preserve_tac THEN
  ENSURES_WHILE_UP_TAC `val(isize:int32)` S2N_SWH_PC1 S2N_SWH_PC2 s2n_swh_inv
  THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; entry_tac; body_tac; back_tac; exit_tac]);;
