(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_process_spec.ml: the NULL tests,    *)
(* the call of s2n_extension_supported_iana_value_to_id (through a corollary *)
(* of its theorem with the table of the ids, as in                           *)
(* s2n_extension_list_parse_proof.ml), the entry of the id, the test of its  *)
(* processed flag and data pointer, the call of s2n_extension_is_missing     *)
(* (for an extension not received) or the test of the type of the entry and  *)
(* the calls of s2n_stuffer_init, s2n_stuffer_skip_write and                 *)
(* s2n_extension_recv, and the setting of the processed flag. The results of *)
(* the two callees with callbacks are conditional, so the conditions are    *)
(* split before their calls. The stack pointer is offset by the size of the  *)
(* whole stack region, so that the addresses in the frame and in the frames  *)
(* of the callees are all of the form stackpointer + k.                      *)
(*                                                                           *)
(* The statement allows the table inside the connection (it requires the     *)
(* entry disjoint from the bitmaps of the extensions, not from the whole     *)
(* connection): the processed byte, which the code loads again after the     *)
(* call of s2n_extension_recv or s2n_extension_is_missing, is kept over the  *)
(* call because it is disjoint from the bitmaps and from the region of the   *)
(* callbacks, which are all that the callees write in the connection.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSION_PROCESS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_process"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The internal ids of the extension types (as in                            *)
(* s2n_extension_list_parse_proof.ml): the supported types are distinct, so  *)
(* that the id of a supported type is its unique index, and the theorem of   *)
(* s2n_extension_supported_iana_value_to_id for the table of the ids, with   *)
(* the error of an unsupported type.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_INDEX = prove
 (`!(t:int16) l.
     (s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l) /\
     (MEM t l ==> EL (s2n_extension_index_gcc13_O2 t l) l = t) /\
     (~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l) /\
     (!k. PAIRWISE (\x y. ~(x = y)) l /\ k < LENGTH l /\ EL k l = t
          ==> s2n_extension_index_gcc13_O2 t l = k)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; CONJUNCT1 LT] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `t:int16 = h` THEN ASM_REWRITE_TAC[LT_0; EL; HD; LT_SUC] THEN
  REWRITE_TAC[TL; SUC_INJ] THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; PAIRWISE; LT_SUC; NOT_SUC] THEN
  ASM_MESON_TAC[ALL_MEM; MEM_EL]);;

let S2N_EXTENSION_PROCESS_SUPPORTED_DISTINCT = prove
 (`PAIRWISE (\x y. ~(x = y)) s2n_supported_extensions_gcc13_O2`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_EXTENSION_PROCESS_LENGTH_SUPPORTED = prove
 (`LENGTH s2n_supported_extensions_gcc13_O2 = 21`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let S2N_EXTENSION_PROCESS_ID = prove
 (`(!t. s2n_extension_id_gcc13_O2 t < 21 <=>
        MEM t s2n_supported_extensions_gcc13_O2) /\
   (!t. s2n_extension_id_gcc13_O2 t <= 21) /\
   (!t. MEM t s2n_supported_extensions_gcc13_O2
        ==> EL (s2n_extension_id_gcc13_O2 t)
               s2n_supported_extensions_gcc13_O2 = t) /\
   (!t. ~MEM t s2n_supported_extensions_gcc13_O2
        ==> s2n_extension_id_gcc13_O2 t = 21) /\
   (!k t. k < 21 /\ EL k s2n_supported_extensions_gcc13_O2 = t
          ==> s2n_extension_id_gcc13_O2 t = k) /\
   (!t t'. MEM t s2n_supported_extensions_gcc13_O2
           ==> (s2n_extension_id_gcc13_O2 t' = s2n_extension_id_gcc13_O2 t <=>
                t' = t))`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(GEN `t:int16` (SPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_EXTENSION_PROCESS_INDEX)) THEN
  REWRITE_TAC[S2N_EXTENSION_PROCESS_LENGTH_SUPPORTED;
              S2N_EXTENSION_PROCESS_SUPPORTED_DISTINCT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!t. s2n_extension_index_gcc13_O2 t
                     s2n_supported_extensions_gcc13_O2 <= 21`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_CASES_TAC `MEM (t:int16) s2n_supported_extensions_gcc13_O2` THEN
    ASM_MESON_TAC[LT_IMP_LE; LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(DISCH_TAC) THEN TRY(EQ_TAC) THEN ASM_MESON_TAC[LT_REFL]);;

let S2N_EXTENSION_PROCESS_BYTE_NE21 = prove
 (`!n. n < 21 ==> ~(word n:byte = word 21)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n < 21` THEN ARITH_TAC;
    UNDISCH_TAC `n < 21` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let S2N_EXTENSION_PROCESS_IANA = prove
 (`!iana out pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(out = word 0) /\
     ALL (nonoverlapping (out,1))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_extension_supported_iana_value_to_id) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read (W0 :> bottom_16) s = iana /\ read X1 s = out /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes8 out) s =
               word(s2n_extension_id_gcc13_O2 iana) /\
               (if MEM iana s2n_supported_extensions_gcc13_O2
                then read X0 s = word 0
                else read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_UNRECOGNIZED_EXTENSION))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           MAYCHANGE [memory :> bytes(out,1);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`iana:int16`; `out:int64`;
                `\i. word(s2n_extension_id_gcc13_O2(word i)):byte`;
                `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:armstate` THEN
  REWRITE_TAC[WORD_VAL] THEN
  MP_TAC S2N_EXTENSION_PROCESS_ID THEN
  MATCH_MP_TAC(TAUT `(p ==> q ==> r) ==> p ==> q ==> r`) THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_EXTENSION_PROCESS_BYTE_NE21) THEN
    ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[WORD_VAL] `n = val(w:byte) ==> w = word n`) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Words, bytes and addresses: the id byte through the registers, the entry  *)
(* of the id (UBFIZ and the shifted ADD), the byte of the frame for the id   *)
(* and the stuffer in the frame (not NULL as the stack is aligned), the      *)
(* entry (not NULL as the table does not wrap), the processed flag set by   *)
(* the ORR, the comparison of the types, and the 24 bytes of a blob copied.  *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_EXTENSION_PROCESS_ZX_CONV =
  SIMP_CONV[S2N_EXTENSION_PROCESS_ZX_GEN; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_EXTENSION_PROCESS_BYTE_ZX = prove
 (`!n. n < 256 ==> word_zx(word_zx(word n:byte):int32):int64 = word n`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_EXTENSION_PROCESS_ENTRY = prove
 (`!n. n < 21
       ==> word_shl (word_subword (word n:int64) (0,8):int64) 5 =
           word(32 * n) /\
           word_shl (word n:int64) 5 = word(32 * n)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_EXTENSION_PROCESS_ADDR = prove
 (`!(p:int64) n k. word_add (word_add p (word n)) (word k) =
                   word_add p (word(n + k))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_EXTENSION_PROCESS_SP_NONZERO = prove
 (`!sp:int64.
     aligned 16 (word_add sp (word 416))
     ==> ~(word_add sp (word 375) = word 0) /\
         ~(word_add sp (word 376) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (sp:int64) (word k) = word 0 <=>
                         sp = word_neg(word k)`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_EXTENSION_PROCESS_ENTRY_NONZERO = prove
 (`!(parsed:int64) id.
     ~(parsed = word 0) /\ val parsed + 704 <= 2 EXP 64 /\ id < 21
     ==> ~(word_add parsed (word(32 * id)) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(32 * id) MOD 2 EXP 64 = 32 * id` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(parsed:int64) + 32 * id) MOD 2 EXP 64 =
                val parsed + 32 * id` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(parsed:int64 = word 0)` THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC);;

let S2N_EXTENSION_PROCESS_SETBYTE = prove
 (`!b:byte.
     word_zx (word_zx (word_zx (word_or
       (word_zx (word_zx (word_zx b:int32):int64):int32)
       (word 1)):int64):int32):byte =
     word_or b (word 1)`,
  CONV_TAC WORD_BLAST);;

let S2N_EXTENSION_PROCESS_SET_BIT0 = prove
 (`!b:byte. bit 0 b ==> word_or b (word 1) = b`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; BIT_WORD_1; DIMINDEX_8] THEN
  ASM_MESON_TAC[]);;

let S2N_EXTENSION_PROCESS_TYPE_EQ = prove
 (`!x y:int16.
     val(word_sub (word_zx x) (word_zx y):int32) = 0 <=> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\w:int32. word_zx w:int16`) THEN
  REWRITE_TAC[] THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_16; DIMINDEX_32; ARITH; WORD_ZX_TRIVIAL]);;

let S2N_EXTENSION_PROCESS_READ_SUB = prove
 (`!(a:int64) n k m s.
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_EXTENSION_PROCESS_READ_BYTESN = prove
 (`(!(a:int64) s.
      read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s))`,
  REWRITE_TAC[bytes64; bytes32; READ_COMPONENT_COMPOSE;
              asword; through; read]);;

let S2N_EXTENSION_PROCESS_COPY24 = prove
 (`!(a:int64) b s.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_EXTENSION_PROCESS_READ_BYTESN] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  SIMP_TAC[S2N_EXTENSION_PROCESS_READ_SUB; ARITH_RULE `0 + 8 <= 24`;
           ARITH_RULE `8 + 4 <= 24`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_EXTENSION_PROCESS_MAX0 = prove
 (`!n. MAX 0 n = n`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

(* The contracts of the callbacks hold for a NULL connection (they assume    *)
(* that it is not NULL), whatever its bytes                                  *)

let S2N_EXTENSION_PROCESS_RECV_CONTRACT_NULL = prove
 (`!f n pc tga mmf msf tlsb ea el ev cc wa wl cw d b cw' err.
     s2n_extension_recv_recv_contract_gcc13_O2 f n pc tga mmf msf tlsb ea el ev
      (word 0) cc wa wl cw d b cw' err`,
  REWRITE_TAC[s2n_extension_recv_recv_contract_gcc13_O2]);;

let S2N_EXTENSION_PROCESS_IF_MISSING_CONTRACT_NULL = prove
 (`!f n pc tga mmf msf tlsb ea el ev cc wa wl cw b cw' err.
     s2n_extension_is_missing_if_missing_contract_gcc13_O2 f n pc tga mmf msf
      tlsb ea el ev (word 0) cc wa wl cw b cw' err`,
  REWRITE_TAC[s2n_extension_is_missing_if_missing_contract_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers: steps relative to the current state, the conversion   *)
(* of the condition of the PC of the current state, the calls of the image   *)
(* functions (with extra theorems for their preconditions), 32-bit and       *)
(* 16-bit register arguments, and the end of a path.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_STATE_NUM (asl,w) =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_EXTENSION_PROCESS_STATE_NUM";;

let S2N_EXTENSION_PROCESS_STEPS_TAC n =
  W(fun g -> let k = S2N_EXTENSION_PROCESS_STATE_NUM g in
             ARM_STEPS_TAC S2N_EXTENSION_PROCESS_GCC13_O2_EXEC
              ((k + 1)--(k + n)));;

let S2N_EXTENSION_PROCESS_NEXT_TAC f =
  W(fun g -> f (S2N_EXTENSION_PROCESS_STATE_NUM g + 1));;

let S2N_EXTENSION_PROCESS_PC_CONV_TAC conv =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(CONV_RULE(RAND_CONV conv) th)
      else failwith "PC"));;

let S2N_EXTENSION_PROCESS_PC_BIT_TAC =
  S2N_EXTENSION_PROCESS_PC_CONV_TAC
   (REWRITE_CONV[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
                 DIMINDEX_64; ARITH]);;

let S2N_EXTENSION_PROCESS_SIM_TAC subth extra =
  let lenth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC
  and execth = S2N_EXTENSION_PROCESS_GCC13_O2_EXEC in
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 ->
    S2N_EXTENSION_PROCESS_NEXT_TAC(fun n ->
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
             FAIL_TAC "S2N_EXTENSION_PROCESS_SIM_TAC: side condition"));
           ALL_TAC]) gl
       else ALL_TAC gl) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC extra THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_EXTENSION_PROCESS_SIM_TAC: precondition not discharged")));;

let S2N_EXTENSION_PROCESS_WREG_TAC reg v =
  W(fun (asl,w) ->
    SUBGOAL_THEN
     (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                         [reg; rand w]), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
      ALL_TAC]);;

let S2N_EXTENSION_PROCESS_W16_TAC =
  W(fun (asl,w) ->
    SUBGOAL_THEN (subst [rand w,`s:armstate`]
                   `read (W0 :> bottom_16) s = iana`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
      ALL_TAC]);;

let S2N_EXTENSION_PROCESS_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_EXTENSION_PROCESS_FRAME_TAC =
  S2N_EXTENSION_PROCESS_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_EXTENSION_PROCESS_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[S2N_EXTENSION_PROCESS_SETBYTE] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_PROCESS_SET_BIT0] THEN
  S2N_EXTENSION_PROCESS_FRAME_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN CONV_TAC WORD_RULE;;

let S2N_EXTENSION_PROCESS_CS =
  S2N_CALCULATE_STACKTRACE_TAC S2N_EXTENSION_PROCESS_GCC13_O2_EXEC;;

let S2N_EXTENSION_PROCESS_RUN_TAC =
  S2N_RUN_TAC (S2N_EXTENSION_PROCESS_GCC13_O2_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_EXTENSION_PROCESS_CS [`pc:num`; `read X30 s`] k)]);;

let S2N_EXTENSION_PROCESS_ENTRY_TAC =
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_PROCESS_ENTRY th])
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The preservation of the callee-saved registers for a frame with           *)
(* conditionals (as in s2n_extension_send_proof.ml), and the NULL tests.     *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_FRAME_SIDE_TAC =
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  SPEC_TAC(`s':armstate`,`s':armstate`) THEN
  SPEC_TAC(`s:armstate`,`s:armstate`) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV
   COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN
  REFL_TAC;;

let S2N_EXTENSION_PROCESS_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [S2N_EXTENSION_PROCESS_FRAME_SIDE_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC] THEN
    W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))))];;

let S2N_EXTENSION_PROCESS_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [S2N_EXTENSION_PROCESS_FRAME_SIDE_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC]];;

let S2N_EXTENSION_PROCESS_PRESERVE_TAC =
  S2N_EXTENSION_PROCESS_EXISTING_PRESERVED_TAC `SP` THEN
  S2N_EXTENSION_PROCESS_EXISTING_PRESERVED_TAC `X30` THEN
  S2N_EXTENSION_PROCESS_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_EXTENSION_PROCESS_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_EXTENSION_PROCESS_PRESERVED_TAC "x20_init" `X20` THEN
  S2N_EXTENSION_PROCESS_PRESERVED_TAC "x21_init" `X21` THEN
  S2N_EXTENSION_PROCESS_PRESERVED_TAC "x22_init" `X22` THEN
  S2N_EXTENSION_PROCESS_PRESERVED_TAC "x23_init" `X23` THEN
  S2N_EXTENSION_PROCESS_PRESERVED_TAC "x24_init" `X24`;;

(* Rewrite the assumptions with a case fact tm (or its negation) and split   *)
(* the conjunctions that result                                              *)

let S2N_EXTENSION_PROCESS_CASE_TAC tm =
  let th = ASSUME tm in
  let rth = if is_neg tm then EQF_INTRO th else EQT_INTRO th in
  RULE_ASSUM_TAC(fun th' ->
    if concl th' = concl th then th' else REWRITE_RULE[rth] th') THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)));;

let S2N_EXTENSION_PROCESS_NULL_CASE_TAC p =
  ASM_CASES_TAC (mk_eq(p,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_EXTENSION_PROCESS_RUN_TAC THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
    S2N_EXTENSION_PROCESS_CASE_TAC(mk_neg(mk_eq(p,`word 0:int64`))) THEN
    SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`)))
     ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC]];;

(* After a call: the test of its result and, on success, the setting of the *)
(* processed flag at 0x44944 (with the address of the entry normalized)     *)

let S2N_EXTENSION_PROCESS_AFTER_CALL_TAC =
  S2N_EXTENSION_PROCESS_STEPS_TAC 1 THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    if exists (fun (_,th) -> concl th = mk_eq(pct,`word(pc + 0x44944):int64`))
              asl
    then S2N_EXTENSION_PROCESS_STEPS_TAC 1 THEN S2N_EXTENSION_PROCESS_ENTRY_TAC
    else ALL_TAC) THEN
  S2N_EXTENSION_PROCESS_RUN_TAC THEN S2N_EXTENSION_PROCESS_FINISH_TAC;;

(* The cases of the response flag, of the bit of the request sent (for a    *)
(* response), of the minimum version and of the result b of the callback,   *)
(* before the call of s2n_extension_recv or s2n_extension_is_missing         *)

let S2N_EXTENSION_PROCESS_CASES_TAC b call =
  let rest = ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THENL
              [call; ASM_CASES_TAC b THEN call] in
  ASM_CASES_TAC `bit 0 (resp:byte)` THENL
   [ASM_CASES_TAC `ODD(snt DIV 2 EXP id)` THENL [rest; call]; rest];;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_extension_is_missing for an entry with a NULL data        *)
(* pointer, by the cases of its result, and the end (the processed flag set  *)
(* on success).                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_IS_MISSING_CALL_TAC null =
  let conn_args =
    if null then
     [`read (memory :> bytes(conn,s2n_connection_size)) s`;
      `read (memory :> bytes8(word_add conn (word 163))) s`;
      `read (memory :> bytes(word_add conn (word 80),3)) s`;
      `wa:int64`; `wl:num`; `read (memory :> bytes(wa,wl)) s`]
    else [`cc:num`; `av:byte`; `snt:num`; `wa:int64`; `wl:num`; `cw:num`] in
  S2N_EXTENSION_PROCESS_SIM_TAC
   S2N_EXTENSION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [S2N_EXTENSION_PROCESS_IF_MISSING_CONTRACT_NULL]
   ([`ext:int64`; `conn:int64`; `iana:int16`; `resp:byte`; `minv:int16`;
     `mfn:int64`] @ conn_args @
    [`mb:bool`; `mw':num`; `merr:num`; `pc:num`; `read X30 s`;
     `read SP s`; `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
     `ea:int64`; `el:num`; `ev:num`]) THEN
  S2N_EXTENSION_PROCESS_AFTER_CALL_TAC;;

let S2N_EXTENSION_PROCESS_IF_CONN_NULL_TAC t1 t2 =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `conn:int64 = word 0`) asl
    then t1 else t2);;

let S2N_EXTENSION_PROCESS_MISSING_TAC =
  S2N_PC_TAC[VAL_EQ_0] THEN S2N_EXTENSION_PROCESS_STEPS_TAC 3 THEN
  ASM_CASES_TAC `mfn:int64 = word 0` THENL
   [S2N_EXTENSION_PROCESS_IS_MISSING_CALL_TAC true; ALL_TAC] THEN
  S2N_EXTENSION_PROCESS_CASE_TAC `~(mfn:int64 = word 0)` THEN
  S2N_EXTENSION_PROCESS_IF_CONN_NULL_TAC
   (S2N_EXTENSION_PROCESS_IS_MISSING_CALL_TAC true)
   (S2N_EXTENSION_PROCESS_CASES_TAC `mb:bool`
     (S2N_EXTENSION_PROCESS_IS_MISSING_CALL_TAC false));;

(* ------------------------------------------------------------------------- *)
(* The stuffer over the data of the entry: its zeros, s2n_stuffer_init with  *)
(* the blob of the entry (whose data pointer and size the stuffer then has), *)
(* s2n_stuffer_skip_write of the size, and the call of s2n_extension_recv,   *)
(* by the cases of its result.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_RECV_CALL_TAC null =
  let conn_args =
    if null then
     [`read (memory :> bytes(conn,s2n_connection_size)) s`;
      `read (memory :> bytes8(word_add conn (word 163))) s`;
      `read (memory :> bytes(word_add conn (word 80),3)) s`;
      `read (memory :> bytes(word_add conn (word 83),3)) s`;
      `read (memory :> bytes(word_add conn (word 86),3)) s`;
      `wa:int64`; `wl:num`; `read (memory :> bytes(wa,wl)) s`]
    else [`cc:num`; `av:byte`; `snt:num`; `rcv:num`; `rsp:num`;
          `wa:int64`; `wl:num`; `cw:num`] in
  S2N_EXTENSION_PROCESS_SIM_TAC
   S2N_EXTENSION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [S2N_EXTENSION_PROCESS_RECV_CONTRACT_NULL; VAL_WORD_0; LE_0; LE_REFL;
    WORD_ADD_0; SUB_0]
   ([`ext:int64`; `conn:int64`; `word_add stackpointer (word 376):int64`;
     `iana:int16`; `resp:byte`; `minv:int16`; `recvf:int64`] @ conn_args @
    [`d:byte list`; `b:bool`; `cw':num`; `err:num`;
     `pdata:int64`; `psize:int32`; `word 0:int32`; `psize:int32`;
     `psize:int32`;
     `read (memory :> bytes8(word_add stackpointer (word 412))) s`;
     `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
     `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]) THEN
  S2N_EXTENSION_PROCESS_AFTER_CALL_TAC;;

(* Facts a = read c s from the copy of the blob, chained with c's value     *)

let S2N_EXTENSION_PROCESS_CHAIN_TAC =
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

let S2N_EXTENSION_PROCESS_STUFFER_TAC =
  S2N_PC_TAC[] THEN S2N_EXTENSION_PROCESS_STEPS_TAC 7 THEN
  S2N_EXTENSION_PROCESS_SIM_TAC
   S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT []
   [`word_add stackpointer (word 376):int64`;
    `word_add parsed (word(32 * id)):int64`;
    `read (memory :> bytes(word_add parsed (word(32 * id)),24)) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[S2N_EXTENSION_PROCESS_ADDR] THENC
              DEPTH_CONV NUM_ADD_CONV) o
    MATCH_MP S2N_EXTENSION_PROCESS_COPY24 o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    can (find_term ((=) `24`)) (rand(concl th)))) THEN
  S2N_EXTENSION_PROCESS_CHAIN_TAC THEN
  S2N_EXTENSION_PROCESS_STEPS_TAC 4 THEN
  S2N_EXTENSION_PROCESS_WREG_TAC `W1` `psize:int32` THEN
  S2N_EXTENSION_PROCESS_SIM_TAC
   S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [VAL_WORD_0; LE_0; ADD_CLAUSES; LT_REFL]
   [`word_add stackpointer (word 376):int64`; `psize:int32`;
    `psize:int32`; `word 0:int32`; `word 0:int32`;
    `read (memory :> bytes8(word_add stackpointer (word 412))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0; VAL_WORD_0; ADD_CLAUSES;
                              S2N_EXTENSION_PROCESS_MAX0; WORD_VAL]) THEN
  S2N_EXTENSION_PROCESS_STEPS_TAC 5 THEN
  ASM_CASES_TAC `recvf:int64 = word 0` THENL
   [S2N_EXTENSION_PROCESS_RECV_CALL_TAC true; ALL_TAC] THEN
  S2N_EXTENSION_PROCESS_CASE_TAC `~(recvf:int64 = word 0)` THEN
  S2N_EXTENSION_PROCESS_IF_CONN_NULL_TAC
   (S2N_EXTENSION_PROCESS_RECV_CALL_TAC true)
   (S2N_EXTENSION_PROCESS_CASES_TAC `b:bool`
     (S2N_EXTENSION_PROCESS_RECV_CALL_TAC false));;

(* ------------------------------------------------------------------------- *)
(* The paths through the entry of a supported id, for the cases of conn and  *)
(* of the data pointer: the call of                                          *)
(* s2n_extension_supported_iana_value_to_id, the id from the frame, the      *)
(* processed flag, the data pointer and the type.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_ENTRY_PATH_TAC =
  S2N_EXTENSION_PROCESS_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_EXTENSION_PROCESS_GCC13_O2_EXEC (1--14) THEN
  S2N_EXTENSION_PROCESS_W16_TAC THEN
  S2N_EXTENSION_PROCESS_SIM_TAC S2N_EXTENSION_PROCESS_IANA []
   [`iana:int16`; `word_add stackpointer (word 375):int64`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  S2N_EXTENSION_PROCESS_STEPS_TAC 2 THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_PROCESS_BYTE_ZX
      (MP (ARITH_RULE `id < 21 ==> id < 256`) th)])
    else NO_TAC) THEN
  S2N_EXTENSION_PROCESS_STEPS_TAC 2 THEN S2N_EXTENSION_PROCESS_ENTRY_TAC THEN
  S2N_EXTENSION_PROCESS_STEPS_TAC 2 THEN
  S2N_EXTENSION_PROCESS_PC_BIT_TAC THEN
  ASM_CASES_TAC `bit 0 (pproc:byte)` THENL
   [(* Processed already: the flag is set again *)
    S2N_PC_TAC[] THEN S2N_EXTENSION_PROCESS_STEPS_TAC 1 THEN
    S2N_EXTENSION_PROCESS_ENTRY_TAC THEN
    S2N_EXTENSION_PROCESS_RUN_TAC THEN S2N_EXTENSION_PROCESS_FINISH_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC[] THEN S2N_EXTENSION_PROCESS_STEPS_TAC 2 THEN
  S2N_EXTENSION_PROCESS_ENTRY_TAC THEN S2N_EXTENSION_PROCESS_STEPS_TAC 2 THEN
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `pdata:int64 = word 0`) asl
    then S2N_EXTENSION_PROCESS_MISSING_TAC else ALL_TAC) THEN
  S2N_PC_TAC[VAL_EQ_0] THEN S2N_EXTENSION_PROCESS_STEPS_TAC 4 THEN
  S2N_EXTENSION_PROCESS_PC_CONV_TAC
   (S2N_EXTENSION_PROCESS_ZX_CONV THENC
    REWRITE_CONV[S2N_EXTENSION_PROCESS_TYPE_EQ]) THEN
  ASM_CASES_TAC `ptype:int16 = iana` THENL
   [S2N_EXTENSION_PROCESS_STUFFER_TAC;
    S2N_PC_TAC[] THEN S2N_EXTENSION_PROCESS_RUN_TAC THEN
    S2N_EXTENSION_PROCESS_FINISH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof: the NULL tests of parsed and ext, the type not supported, and  *)
(* the paths through the entry of the id.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `parsed:int64`;
    `iana:int16`; `resp:byte`; `minv:int16`; `recvf:int64`; `mfn:int64`;
    `cc:num`; `av:byte`; `snt:num`; `rcv:num`; `rsp:num`; `wa:int64`;
    `wl:num`; `cw:num`; `pdata:int64`; `psize:int32`; `ptype:int16`;
    `pproc:byte`; `d:byte list`; `b:bool`; `cw':num`; `err:num`;
    `mb:bool`; `mw':num`; `merr:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 416 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let rcc,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN ASSUME_TAC rcc THEN
    ASSUME_TAC mcc THEN STRIP_ASSUME_TAC rest) THEN
  S2N_EXTENSION_PROCESS_NULL_CASE_TAC `parsed:int64` THEN
  S2N_EXTENSION_PROCESS_NULL_CASE_TAC `ext:int64` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_EXTENSION_PROCESS_SP_NONZERO o
    check (fun th -> can (find_term ((=) `aligned:num->int64->bool`))
                         (concl th) &&
                     free_in `stackpointer:int64` (concl th))) THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* The type is not supported: the error of the id                       *)
    S2N_EXTENSION_PROCESS_CASE_TAC
     `~MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
    S2N_EXTENSION_PROCESS_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN ARM_STEPS_TAC
     S2N_EXTENSION_PROCESS_GCC13_O2_EXEC (1--14) THEN
    S2N_EXTENSION_PROCESS_W16_TAC THEN
    S2N_EXTENSION_PROCESS_SIM_TAC S2N_EXTENSION_PROCESS_IANA []
     [`iana:int16`; `word_add stackpointer (word 375):int64`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] THEN
    S2N_EXTENSION_PROCESS_RUN_TAC THEN S2N_EXTENSION_PROCESS_FINISH_TAC] THEN
  S2N_EXTENSION_PROCESS_CASE_TAC
   `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_EXTENSION_PROCESS_ID]; ALL_TAC] THEN
  ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
  REWRITE_TAC[S2N_EXTENSION_PROCESS_ADDR] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_EXTENSION_PROCESS_ADDR]) THEN
  MP_TAC(SPECL [`parsed:int64`; `id:num`]
    S2N_EXTENSION_PROCESS_ENTRY_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* The cases of conn and of the data pointer, which the nonoverlapping     *)
  (* facts about them need during the simulation                             *)
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [S2N_EXTENSION_PROCESS_CASE_TAC `conn:int64 = word 0`;
    S2N_EXTENSION_PROCESS_CASE_TAC `~(conn:int64 = word 0)`] THEN
  (ASM_CASES_TAC `pdata:int64 = word 0` THENL
    [S2N_EXTENSION_PROCESS_CASE_TAC `pdata:int64 = word 0`;
     S2N_EXTENSION_PROCESS_CASE_TAC `~(pdata:int64 = word 0)`]) THEN
  S2N_EXTENSION_PROCESS_ENTRY_PATH_TAC);;
