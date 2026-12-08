(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of s2n_extension_process_gen_spec.ml: s2n_extension_process(ext,    *)
(* conn, parsed) with the generalized contract of the recv callbacks.        *)
(*                                                                           *)
(* The structure is that of s2n_extension_process_proof.ml (the helpers are  *)
(* copies of those of that file with the prefix S2N_EPG_): the id of the     *)
(* type is computed by s2n_extension_supported_iana_value_to_id and the      *)
(* entry of its id is read; an entry already processed has its flag set      *)
(* again; for an entry that was not received the callback if_missing of the  *)
(* type is called (by s2n_extension_is_missing, with the generalized         *)
(* contract of its callback: the theorem of                                  *)
(* s2n_extension_is_missing_gen_proof.ml) unless the type is skipped; for    *)
(* one that was received the type of the entry is compared, a stuffer is     *)
(* made over its data in the frame (s2n_stuffer_init with the blob of the    *)
(* entry, then s2n_stuffer_skip_write of its size) and s2n_extension_recv is *)
(* called with the generalized contract of the callback (the theorem of      *)
(* s2n_extension_recv_gen_proof.ml, whose window of 65536 bytes of stack is  *)
(* inside the frame of this theorem).                                        *)
(*                                                                           *)
(* The paths join in the tail of the function, from 0x44944 (the processed   *)
(* flag of the entry set), which is a lemma, S2N_EPG_TAIL, used at the end   *)
(* of each of them, with the bytes of the connection that the path leaves,   *)
(* and with the allocator, the blocks of the caller and AWS-LC's region as   *)
(* the callback left them (the lemma has them as parameters). The heap is    *)
(* tracked by the allocator tactics of s2n_extension_recv_gen_helpers.ml     *)
(* (the frames of the calls have the owned regions of the allocator).        *)
(*                                                                           *)
(* The theorem proved first, S2N_EPG_MAIN, has the region (conn + wo,wl)     *)
(* that the callback of a missing extension may write in its frame; the      *)
(* region lies inside one of the three pieces of the connection that the     *)
(* frame of the statement has, which depends on wo, and the statement is     *)
(* derived from S2N_EPG_MAIN with that case analysis at the end.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the ids of the extension types, the table of the             *)
(* image, the registers and addresses, and the tactics of the                *)
(* narrow proof (copies, with the prefix S2N_EPG_).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_process"; "plt_tls_get_addr"];;

let S2N_EPG_INDEX = prove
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

let S2N_EPG_SUPPORTED_DISTINCT = prove
 (`PAIRWISE (\x y. ~(x = y)) s2n_supported_extensions_gcc13_O2`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_EPG_LENGTH_SUPPORTED = prove
 (`LENGTH s2n_supported_extensions_gcc13_O2 = 21`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let S2N_EPG_ID = prove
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
    S2N_EPG_INDEX)) THEN
  REWRITE_TAC[S2N_EPG_LENGTH_SUPPORTED;
              S2N_EPG_SUPPORTED_DISTINCT] THEN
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

let S2N_EPG_BYTE_NE21 = prove
 (`!n. n < 21 ==> ~(word n:byte = word 21)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n < 21` THEN ARITH_TAC;
    UNDISCH_TAC `n < 21` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let S2N_EPG_IANA = prove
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
  MP_TAC S2N_EPG_ID THEN
  MATCH_MP_TAC(TAUT `(p ==> q ==> r) ==> p ==> q ==> r`) THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_EPG_BYTE_NE21) THEN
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

let S2N_EPG_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_EPG_ZX_CONV =
  SIMP_CONV[S2N_EPG_ZX_GEN; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_EPG_BYTE_ZX = prove
 (`!n. n < 256 ==> word_zx(word_zx(word n:byte):int32):int64 = word n`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_EPG_ENTRY = prove
 (`!n. n < 21
       ==> word_shl (word_subword (word n:int64) (0,8):int64) 5 =
           word(32 * n) /\
           word_shl (word n:int64) 5 = word(32 * n)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_EPG_ADDR = prove
 (`!(p:int64) n k. word_add (word_add p (word n)) (word k) =
                   word_add p (word(n + k))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_EPG_ENTRY_NONZERO = prove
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

let S2N_EPG_SETBYTE = prove
 (`!b:byte.
     word_zx (word_zx (word_zx (word_or
       (word_zx (word_zx (word_zx b:int32):int64):int32)
       (word 1)):int64):int32):byte =
     word_or b (word 1)`,
  CONV_TAC WORD_BLAST);;

let S2N_EPG_SET_BIT0 = prove
 (`!b:byte. bit 0 b ==> word_or b (word 1) = b`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_OR; BIT_WORD_1; DIMINDEX_8] THEN
  ASM_MESON_TAC[]);;

let S2N_EPG_TYPE_EQ = prove
 (`!x y:int16.
     val(word_sub (word_zx x) (word_zx y):int32) = 0 <=> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\w:int32. word_zx w:int16`) THEN
  REWRITE_TAC[] THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_16; DIMINDEX_32; ARITH; WORD_ZX_TRIVIAL]);;

let S2N_EPG_READ_SUB = prove
 (`!(a:int64) n k m s.
     k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_EPG_READ_BYTESN = prove
 (`(!(a:int64) s.
      read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s.
      read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s))`,
  REWRITE_TAC[bytes64; bytes32; READ_COMPONENT_COMPOSE;
              asword; through; read]);;

let S2N_EPG_COPY24 = prove
 (`!(a:int64) b s.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_EPG_READ_BYTESN] THEN
  ONCE_REWRITE_TAC[MESON[WORD_ADD_0]
   `bytes(p:int64,8) = bytes(word_add p (word 0),8)`] THEN
  SIMP_TAC[S2N_EPG_READ_SUB; ARITH_RULE `0 + 8 <= 24`;
           ARITH_RULE `8 + 4 <= 24`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_EPG_MAX0 = prove
 (`!n. MAX 0 n = n`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

let S2N_EPG_STATE_NUM (asl,w) =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_EPG_STATE_NUM";;

let S2N_EPG_STEPS_TAC n =
  W(fun g -> let k = S2N_EPG_STATE_NUM g in
             ARM_STEPS_TAC S2N_EPG_EXEC
              ((k + 1)--(k + n)));;

let S2N_EPG_NEXT_TAC f =
  W(fun g -> f (S2N_EPG_STATE_NUM g + 1));;

let S2N_EPG_PC_CONV_TAC conv =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(CONV_RULE(RAND_CONV conv) th)
      else failwith "PC"));;

let S2N_EPG_PC_BIT_TAC =
  S2N_EPG_PC_CONV_TAC
   (REWRITE_CONV[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
                 DIMINDEX_64; ARITH]);;

let S2N_EPG_SIM_TAC subth extra =
  let lenth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC
  and execth = S2N_EPG_EXEC in
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 ->
    S2N_EPG_NEXT_TAC(fun n ->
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
             FAIL_TAC "S2N_EPG_SIM_TAC: side condition"));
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
            "S2N_EPG_SIM_TAC: precondition not discharged")));;

let S2N_EPG_WREG_TAC reg v =
  W(fun (asl,w) ->
    SUBGOAL_THEN
     (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                         [reg; rand w]), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
      ALL_TAC]);;

let S2N_EPG_W16_TAC =
  W(fun (asl,w) ->
    SUBGOAL_THEN (subst [rand w,`s:armstate`]
                   `read (W0 :> bottom_16) s = iana`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
      ALL_TAC]);;

let S2N_EPG_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_EPG_CS =
  S2N_CALCULATE_STACKTRACE_TAC S2N_EPG_EXEC;;

let S2N_EPG_RUN_TAC =
  S2N_RUN_TAC (S2N_EPG_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_EPG_CS [`pc:num`; `read X30 s`] k)]);;

let S2N_EPG_ENTRY_TAC =
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EPG_ENTRY th])
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The setup of the statement, the registers saved by the                    *)
(* function, and the path of a supported type through the                    *)
(* entry of its id up to the processed flag.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_NONZERO = prove
 (`!(a:int64). nonoverlapping (a,1) (word 0:int64,1) ==> ~(a = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo; VAL_WORD_0] THEN
  REWRITE_TAC[NOT_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[CONG_REFL; ARITH]);;
let S2N_EPG_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `parsed:int64`;
    `ins:bool`; `iana:int16`; `resp:byte`; `minv:int16`; `recvf:int64`;
    `mfn:int64`; `cc:num`; `av:byte`; `snt:num`; `rcv:num`; `rsp:num`;
    `wo:num`; `wl:num`; `pdata:int64`; `psize:int32`; `ptype:int16`;
    `pproc:byte`; `d:byte list`; `R:num->num->num->bool`;
      `E:num->num->num->bool`;
    `mb:bool`;
    `mw':num`; `merr:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `mka:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 65696 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  MAP_EVERY (fun p ->
    SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
    THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC])
   [`parsed:int64`; `ext:int64`; `conn:int64`; `recvf:int64`; `mfn:int64`] THEN
  MAP_EVERY (fun k ->
    SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
      `~(word_add (stackpointer:int64) (word k) = word 0)`) ASSUME_TAC
    THENL [MATCH_MP_TAC S2N_EPG_NONZERO THEN NONOVERLAPPING_TAC; ALL_TAC])
   [65655; 65656] THEN
  SUBGOAL_THEN `112 <= val(word_add stackpointer (word 65696):int64)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      concl th = `65696 <= val(word_add stackpointer (word 65696):int64)`))
        THEN
    ARITH_TAC;
    ALL_TAC];;

let S2N_EPG_APRESERVE_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ALLOC_PRESERVED_TAC "x24_init" `X24`;;

let S2N_EPG_SUP_SETUP_TAC =
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT1 S2N_EPG_ID] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
     THEN
  ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
  REWRITE_TAC[S2N_EPG_ADDR] THEN RULE_ASSUM_TAC(REWRITE_RULE[S2N_EPG_ADDR])
    THEN
  MP_TAC(SPECL [`parsed:int64`; `id:num`] S2N_EPG_ENTRY_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_EPG_ENTRY_STEPS_TAC =
  S2N_EPG_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ERGA_SNAP0_TAC THEN
  ARM_STEPS_TAC S2N_EPG_EXEC (1--14) THEN
  S2N_EPG_W16_TAC THEN
  S2N_EPG_SIM_TAC S2N_EPG_IANA []
   [`iana:int16`; `word_add stackpointer (word 65655):int64`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  S2N_EPG_STEPS_TAC 2 THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EPG_BYTE_ZX
      (MP (ARITH_RULE `id < 21 ==> id < 256`) th)])
    else NO_TAC) THEN
  S2N_EPG_STEPS_TAC 2 THEN S2N_EPG_ENTRY_TAC THEN
  S2N_EPG_STEPS_TAC 2 THEN
  S2N_EPG_PC_BIT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The goal of the end of a path: the heap and AWS-LC region                 *)
(* the callbacks left (the ghost variables of the contract).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_GHOST_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(hd(conjuncts w))) in
    let hths = filter (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl in
    (match hths with
       (_,hth)::_ ->
         let hv = rand(rator(concl hth)) in
         SUBGOAL_THEN (subst [s,`s:armstate`]
           `?h'. (heap_repr:H->armstate->bool) h' (s:armstate) /\
                 (!b. MEM b (blocks:(int64#num)list) ==>
                      MEM b ((live:H->(int64#num)list) h'))`)
         ASSUME_TAC THENL
          [EXISTS_TAC hv THEN ASM_REWRITE_TAC[] THEN
           TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN REWRITE_TAC[];
           ALL_TAC]
     | [] -> ALL_TAC)) THEN
  TRY S2N_ERGA_GHOST_M_TAC THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The tail of the function, from 0x44944: the processed flag of             *)
(* the entry of the id is set (a byte store in the table, which              *)
(* is in the connection if ins), and the function returns 0.                 *)
(* The bytes of the connection c0, the allocator and the                     *)
(* region of AWS-LC are parameters.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_TAIL_STMT =
 `!conn parsed ins id c0 pproc h blocks cont mka pc stackpointer ka kl
   regions align (heap_repr:H->armstate->bool) live alloc free
   ra x19 x20 x21 x22 x23 x24 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 112 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     id < 21 /\ val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (if ins then parsed = word_add conn
                    (word s2n_connection__client_hello__extensions)
      else nonoverlapping (parsed,s2n_parsed_extensions_list_size)
            (conn,s2n_connection_size)) /\
     ALL (nonoverlapping (word_add parsed (word(32 * id)),32))
      [word_sub stackpointer (word 112),112; ka,kl; word pc,libs2n_size] /\
     ALL (nonoverlapping (word_add parsed (word(32 * id)),32)) regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
      [word pc,libs2n_size; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112)) regions
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x44944) /\
               read SP s = word_sub stackpointer (word 112) /\
               read X19 s = parsed /\ read X20 s = word id /\
               read (memory :> bytes64(word_sub stackpointer (word 112))) s =
               x29 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 112)) (word 8))) s = ra /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 112)) (word 16))) s =
               x19 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 112)) (word 24))) s =
               x20 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 112)) (word 32))) s =
               x21 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 112)) (word 40))) s =
               x22 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 112)) (word 48))) s =
               x23 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 112)) (word 56))) s =
               x24 /\
               read (memory :> bytes(conn,s2n_connection_size)) s = c0 /\
               read (memory :> bytes8
                      (word_add (word_add parsed (word(32 * id))) (word 28)))
                    s = pproc /\
               read (memory :> bytes(ka,kl)) s = mka /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = ra /\ read SP s = stackpointer /\
               read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
               read X22 s = x22 /\ read X23 s = x23 /\ read X24 s = x24 /\
               read X29 s = x29 /\ read X30 s = ra /\ read X0 s = word 0 /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               read (memory :> bytes(ka,kl)) s = mka /\
               read (memory :> bytes8
                      (word_add (word_add parsed (word(32 * id))) (word 28)))
                    s = word_or pproc (word 1) /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               (if ins
                then s2n_elp_put_gcc13_O2 c0
                      (s2n_connection__client_hello__extensions +
                       32 * id + 28) 1 (val(word_or pproc (word 1)))
                else c0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_add (word_add parsed
                                        (word(32 * id))) (word 28),1)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EPG_TAIL_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`conn:int64`; `parsed:int64`; `ins:bool`; `id:num`;
    `c0:num`; `pproc:byte`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `mka:num`; `pc:num`; `stackpointer:int64`;
    `ka:int64`; `kl:num`; `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ra:int64`; `x19:int64`;
    `x20:int64`; `x21:int64`; `x22:int64`; `x23:int64`; `x24:int64`;
    `x29:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

(* the byte of the store, as the number of its 8 bits *)
let S2N_EPG_BYTE_NUM = prove
 (`!(w:byte) x. word x = w /\ x < 256 ==> x = val w`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* The 10 instructions of the tail: the address of the entry (step 1), the  *)
(* load of the processed flag (6), its set (7), the store (8), the return   *)
let S2N_EPG_TAIL_STEPS_TAC =
  REWRITE_TAC[S2N_EPG_ADDR] THEN RULE_ASSUM_TAC(REWRITE_RULE[S2N_EPG_ADDR])
    THEN
  ENSURES_INIT_TAC "s0" THEN S2N_ERGA_SNAP0_TAC THEN
  ARM_STEPS_TAC S2N_EPG_EXEC [1] THEN S2N_EPG_ENTRY_TAC THEN
  ARM_STEPS_TAC S2N_EPG_EXEC (2--7);;

let S2N_EPG_BYTE1 = prove
 (`!(a:int64) s (w:byte).
     read (memory :> bytes8 a) s = w
     ==> read (memory :> bytes(a,1)) s = val w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `1`;
                 `read (memory :> bytes(a:int64,1)) (s:armstate)`;
                 `s:armstate`] S2N_ERGA_READ_BOUND) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_EPG_BYTE_NUM THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_EPG_TAIL_INS_END_TAC =
  REWRITE_TAC[S2N_EPG_SETBYTE] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word ((2808 + 32 * id) + 28)),1))
         s10 = val(word_or pproc (word 1):byte)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_EPG_BYTE1 THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = `read (memory :> bytes8
            (word_add conn (word ((2808 + 32 * id) + 28)))) s10`
      then MP_TAC th THEN REWRITE_TAC[S2N_EPG_SETBYTE] THEN
           DISCH_THEN ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `c0:num`; `(2808 + 32 * id) + 28`;
                 `1`; `val(word_or pproc (word 1):byte)`; `s10:armstate`]
                S2N_ERGA_SPLICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `id < 21` THEN ARITH_TAC;
      MP_TAC(ISPEC `word_or pproc (word 1):byte` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC];;

let S2N_EPG_TAIL_INS_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `parsed = word_add conn (word 2808):int64`)) THEN
  REWRITE_TAC[S2N_EPG_ADDR] THEN RULE_ASSUM_TAC(REWRITE_RULE[S2N_EPG_ADDR])
    THEN
  REWRITE_TAC[ADD_ASSOC] THEN RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
  SUBGOAL_THEN `c0 < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `c0:num`; `s7:armstate`]
                  S2N_ERGA_READ_BOUND) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(conn,(2808 + 32 * id) + 28)) s7 =
    s2n_elp_bytes_gcc13_O2 c0 0 ((2808 + 32 * id) + 28)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `c0:num`; `0`;
                   `(2808 + 32 * id) + 28`; `s7:armstate`]
                  S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[];
                                    UNDISCH_TAC `id < 21` THEN ARITH_TAC];
                    REWRITE_TAC[WORD_ADD_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word (((2808 + 32 * id) + 28) + 1)),
                          4280 - (((2808 + 32 * id) + 28) + 1))) s7 =
    s2n_elp_bytes_gcc13_O2 c0 (((2808 + 32 * id) + 28) + 1)
                              (4280 - (((2808 + 32 * id) + 28) + 1))`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `c0:num`;
                   `((2808 + 32 * id) + 28) + 1`;
                   `4280 - (((2808 + 32 * id) + 28) + 1)`; `s7:armstate`]
                  S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC[];
                                    UNDISCH_TAC `id < 21` THEN ARITH_TAC];
                    DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `read (memory :> bytes(conn:int64,4280)) s7 = c0`)) THEN
  ARM_STEPS_TAC S2N_EPG_EXEC (8--10) THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN S2N_EPG_GHOST_POST_TAC;;

let S2N_EPG_TAIL_NINS_TAC =
  ARM_STEPS_TAC S2N_EPG_EXEC (8--10) THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN S2N_EPG_GHOST_POST_TAC
    THEN
  REWRITE_TAC[S2N_EPG_SETBYTE] THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE) THEN TRY(FIRST_ASSUM ACCEPT_TAC);;

let S2N_EPG_TAIL = prove
 (S2N_EPG_TAIL_STMT,
  S2N_EPG_TAIL_SETUP_TAC THEN S2N_EPG_TAIL_STEPS_TAC THEN
  ASM_CASES_TAC `ins:bool` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    S2N_EPG_TAIL_INS_TAC THEN S2N_EPG_TAIL_INS_END_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN S2N_EPG_TAIL_NINS_TAC]);;

let S2N_EPG_TAIL_CALL c0 =
  S2N_EPG_NEXT_TAC(fun n ->
    S2N_ERGA_SUB_TAC (S2N_EPG_EXEC, S2N_EPG_TAIL)
     [`conn:int64`; `parsed:int64`; `ins:bool`; `id:num`; c0; `pproc:byte`;
      `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`; `mka:num`;
      `pc:num`; `word_add stackpointer (word 65696):int64`; `ka:int64`;
      `kl:num`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `returnaddress:int64`;
      `x19_init:int64`; `x20_init:int64`; `x21_init:int64`; `x22_init:int64`;
      `x23_init:int64`; `x24_init:int64`; `x29_init:int64`] n);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection with the flag set again, and the              *)
(* end of the path of an entry processed already.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_DIVMOD3 = prove
 (`!c a b. ~(a = 0) /\ ~(b = 0)
           ==> c MOD a + a * ((c DIV a) MOD b) + (a * b) * (c DIV (a * b)) =
             c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `a:num`] DIVISION) THEN
  MP_TAC(SPECL [`c DIV a`; `b:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`c DIV a DIV b`,`d:num`; `(c DIV a) MOD b`,`r:num`;
    `c DIV a`,`q:num`; `c MOD a`,`e:num`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING);;

let S2N_EPG_PUT_SAME = prove
 (`!c k l. s2n_elp_put_gcc13_O2 c k l (s2n_elp_bytes_gcc13_O2 c k l) = c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
  MP_TAC(SPECL [`c:num`; `2 EXP (8 * k)`; `2 EXP (8 * l)`]
               S2N_EPG_DIVMOD3) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN DISCH_THEN ACCEPT_TAC);;

(* The processed flag already set: the bytes of the connection with the     *)
(* flag set again are those of the connection                                *)

let S2N_EPG_FLAG_SAME = prove
 (`!ins iana pproc c (parsed:int64) (conn:int64) s.
     bit 0 pproc /\ val conn + 4280 <= 2 EXP 64 /\
     s2n_extension_id_gcc13_O2 iana < 21 /\
     read (memory :> bytes(conn,4280)) s = c /\
     (ins ==> parsed = word_add conn (word 2808) /\
              read (memory :> bytes8
                     (word_add parsed
                       (word(32 * s2n_extension_id_gcc13_O2 iana + 28)))) s =
              pproc)
     ==> s2n_epg_flag_gcc13_O2 ins iana pproc c = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN
  ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
  SUBGOAL_THEN `word_or pproc (word 1):byte = pproc` SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `bit 0 (pproc:byte)`
                          then ACCEPT_TAC(MATCH_MP S2N_EPG_SET_BIT0 th)
                          else NO_TAC);
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `parsed = word_add conn (word 2808):int64`)) THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add conn
                  (word (2808 + (32 * id + 28))),1)) s = val(pproc:byte)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_EPG_BYTE1 THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `pproc:byte`
      then MP_TAC th THEN REWRITE_TAC[S2N_EPG_ADDR] THEN
           DISCH_THEN ACCEPT_TAC else NO_TAC);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `c:num`; `2808 + (32 * id + 28)`;
                 `1`; `s:armstate`] S2N_ERGA_READ_BYTES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[S2N_EPG_PUT_SAME]);;

let S2N_EPG_TAIL_END_TAC =
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN S2N_EPG_GHOST_POST_TAC;;

(* The path of an entry processed already: its bytes of the connection are *)
(* those of cc (the flag is set again), and the tail lemma ends it         *)

let S2N_EPG_PROC_PATH_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(ISPECL [`ins:bool`; `iana:int16`; `pproc:byte`; `cc:num`;
                   `parsed:int64`; `conn:int64`; s] S2N_EPG_FLAG_SAME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        if is_cond(concl th)
        then ACCEPT_TAC(REWRITE_RULE[ASSUME `ins:bool`] th) else NO_TAC);
      DISCH_TAC]) THEN
  S2N_EPG_TAIL_CALL `cc:num` THEN S2N_EPG_TAIL_END_TAC THEN
  DISJ1_TAC THEN
  EXISTS_TAC `s2n_epg_flag_gcc13_O2 ins iana pproc cc` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_epg_ok_gcc13_O2] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The region of the callback of a missing extension: separation             *)
(* from the rest of the connection, the facts before the call                *)
(* and the bytes of the connection after it.                                 *)
(* ------------------------------------------------------------------------- *)

(* The facts about the connection before the call of is_missing: the region  *)
(* of the callback and the pieces around it (and the bound of the bytes)     *)

let S2N_EPG_REGION_FACTS_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let inst k m =
      MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; k; m; s]
                    S2N_ERGA_READ_BYTES) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                        UNDISCH_TAC `wo + wl <= 4280` THEN ARITH_TAC];
        ALL_TAC] in
    inst `wo:num` `wl:num` THEN DISCH_TAC THEN
    inst `0` `wo:num` THEN REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC THEN
    inst `wo + wl` `4280 - (wo + wl)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `cc < 2 EXP (8 * 4280)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; s] S2N_ERGA_READ_BOUND)
       THEN
      ASM_REWRITE_TAC[]; ALL_TAC]);;

(* After a successful if_missing callback: the bytes of the connection *)

let S2N_EPG_REGION_SPLICE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(ISPECL [`conn:int64`; `4280`; `cc:num`; `wo:num`; `wl:num`;
                   `mw':num`; s] S2N_ERGA_SPLICE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `wo + wl <= 4280` THEN ARITH_TAC;
        MP_TAC(ISPECL [`word_add conn (word wo):int64`; `wl:num`; `mw':num`;
                       s] S2N_ERGA_READ_BOUND) THEN
        FIRST_ASSUM(fun th ->
          if is_eq(concl th) && rand(concl th) = `mw':num` then
            DISCH_THEN(fun bth -> ACCEPT_TAC(MP bth th)) else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_TAC]);;

let S2N_EPG_MISSING_CONTRACT_TAC =
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `pdata:int64 = word 0` &&
       can (find_term (fun t -> match t with
         Const("s2n_extension_is_missing_if_missing_gcontract_gcc13_O2",_) ->
           true | _ -> false)) (concl th)
    then ASSUME_TAC(MP th (ASSUME `pdata:int64 = word 0`)) else NO_TAC);;

let S2N_EPG_MISSING_CALL_TAC =
  S2N_EPG_SIM_TAC
   S2N_EXTENSION_IS_MISSING_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT []
   [`ext:int64`; `conn:int64`; `iana:int16`; `resp:byte`; `minv:int16`;
    `mfn:int64`; `cc:num`; `av:byte`; `snt:num`;
    `word_add conn (word wo):int64`; `wl:num`;
    `s2n_elp_bytes_gcc13_O2 cc wo wl`; `mb:bool`; `mw':num`; `merr:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `xa:int64`; `xl:num`; `xv:num`; `dv:num`];;

(* Resolve the conditional of the result of the callback by the case p on mb *)

let S2N_EPG_MB_RESOLVE_TAC p =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) when c = `~mb` ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ASSUME p] th))
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The region (conn + wo,wl) that the callback of a missing extension may   *)
(* write is inside the connection, and outside the bitmaps and the table of  *)
(* the parsed extensions: it is disjoint from what the connection is.        *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_WR_CONTAINED = prove
 (`!(conn:int64) wo wl.
     wo + wl <= 4280
     ==> contained (word_add conn (word wo),wl) (conn,4280)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `wo:num`; `0`; `wl:num`; `4280`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_EPG_WR_SUB = prove
 (`!(conn:int64) wo wl (x:int64#num).
     wo + wl <= 4280 /\ nonoverlapping x (conn,4280)
     ==> nonoverlapping (word_add conn (word wo),wl) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_EPG_WR_CONTAINED THEN ASM_REWRITE_TAC[]);;

let S2N_EPG_WR_NONOV = prove
 (`!(conn:int64) wo wl (e:int64) k.
     wo + wl <= 4280 /\ (wo + wl <= 80 \/ 89 <= wo) /\
     (wo + wl <= 2808 \/ 3512 <= wo) /\
     nonoverlapping (e,k) (conn,80) /\
     nonoverlapping (e,k) (word_add conn (word 83),2725) /\
     nonoverlapping (e,k) (word_add conn (word 3512),768)
     ==> nonoverlapping (e,k) (word_add conn (word wo),wl)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  ASM_CASES_TAC `wo + wl <= 80` THENL
   [EXISTS_TAC `(conn:int64,80)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`conn:int64`; `wo:num`; `0`; `wl:num`; `80`]
      S2N_ERGA_CONTAINED_ADD) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `wo + wl <= 2808` THENL
   [EXISTS_TAC `(word_add conn (word 83):int64,2725)` THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_ERGA_CONTAINED_ADD THEN ASM_ARITH_TAC;
    EXISTS_TAC `(word_add conn (word 3512):int64,768)` THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_ERGA_CONTAINED_ADD THEN ASM_ARITH_TAC]);;

(* The facts about the region of the callback before the call: its           *)
(* separation from everything that the connection is separate from, and      *)
(* from the entry of the table.                                              *)

let S2N_EPG_WR_FACTS_TAC =
  W(fun (asl,w) ->
    let conn_reg = `conn:int64,4280` in
    let hth = ASSUME `wo + wl <= 4280` in
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),x),y) ->
          if y = conn_reg && x <> conn_reg
          then MATCH_MP S2N_EPG_WR_SUB (CONJ hth th)
          else if x = conn_reg && y <> conn_reg
          then MATCH_MP S2N_EPG_WR_SUB
                 (CONJ hth (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) th))
          else failwith "no"
      | _ -> failwith "no") asl in
    let facts = facts @
      map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) facts in
    MAP_EVERY ASSUME_TAC facts);;

let S2N_EPG_WR_PREP_TAC =
  S2N_EPG_WR_FACTS_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (parsed:int64) (word(32 * id)),32)
                   (word_add (conn:int64) (word wo),wl)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_EPG_WR_NONOV THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (conn:int64) (word wo),wl)
                   (word_add (parsed:int64) (word(32 * id)),32)` ASSUME_TAC
                     THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_add (conn:int64) (word wo),wl))
        (regions:(int64#num)list)` ASSUME_TAC THENL
   [S2N_ERGA_ALLC_TAC `conn:int64` `4280` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_EPG_WR_CONTAINED THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `wo:num`; `wl:num`]
                S2N_ERGA_PIECES_NONOV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* ------------------------------------------------------------------------- *)
(* The stuffer in the frame and the window of the call of                    *)
(* s2n_extension_recv: separation facts, the call tactic with                *)
(* the allocator, and the tails after the call.                              *)
(* ------------------------------------------------------------------------- *)

(* Facts a = read c s from the copy of the blob, chained with c's value     *)

let S2N_EPG_CHAIN_TAC =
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

let S2N_EPG_COPY_TAC =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[S2N_EPG_ADDR] THENC DEPTH_CONV NUM_ADD_CONV) o
    MATCH_MP S2N_EPG_COPY24 o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    can (find_term ((=) `24`)) (rand(concl th)))) THEN
  S2N_EPG_CHAIN_TAC;;

(* ------------------------------------------------------------------------- *)
(* The stuffer in the frame and the window of the recv call: their           *)
(* separation from what the frame (stackpointer,65696) is separate from.     *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_STK_SUB = prove
 (`!(sp:int64) k n (x:int64#num).
     k + n <= 65696 /\ nonoverlapping x (sp,65696)
     ==> nonoverlapping (word_add sp (word k),n) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(sp:int64,65696)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`sp:int64`; `k:num`; `0`; `n:num`; `65696`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_EPG_STK_SUB0 = prove
 (`!(sp:int64) n (x:int64#num).
     n <= 65696 /\ nonoverlapping x (sp,65696)
     ==> nonoverlapping (sp,n) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sp:int64`; `0`; `n:num`; `x:int64#num`] S2N_EPG_STK_SUB) THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES]; REWRITE_TAC[]]);;

let S2N_EPG_SP_BOUND = prove
 (`!(sp:int64).
     65696 <= val(word_add sp (word 65696))
     ==> 65584 <= val(word_add sp (word 65584)) /\
         val sp + 65696 <= 2 EXP 64`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`sp:int64`; `word 65696:int64`] VAL_WORD_ADD_CASES) THEN
  MP_TAC(ISPECL [`sp:int64`; `word 65584:int64`] VAL_WORD_ADD_CASES) THEN
  MP_TAC(SPEC `sp:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ARITH_TAC);;

(* Facts for a region (conn + wo,wl) of the connection and for the stuffer   *)
(* and the window of the recv call, from the facts about the frame           *)

let S2N_EPG_STK_FACTS_TAC =
  W(fun (asl,w) ->
    let stk = `stackpointer:int64,65696` in
    let stuffer_nov x = MATCH_MP S2N_EPG_STK_SUB
      (CONJ (ARITH_RULE `65656 + 40 <= 65696`) x) in
    let win_nov x = MATCH_MP S2N_EPG_STK_SUB0
      (CONJ (ARITH_RULE `65584 <= 65696`) x) in
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),x),y) ->
          let th' =
            if y = stk && x <> stk then th
            else if x = stk && y <> stk
            then CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) th
            else failwith "no" in
          [stuffer_nov th'; win_nov th']
      | _ -> failwith "no") asl in
    let facts = List.concat facts in
    let facts = facts @
      map (CONV_RULE(REWR_CONV NONOVERLAPPING_SYM)) facts in
    MAP_EVERY ASSUME_TAC facts);;

let S2N_EPG_STK_CONT = prove
 (`!(sp:int64) k n. k + n <= 65696
     ==> contained (word_add sp (word k),n) (sp,65696)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sp:int64`; `k:num`; `0`; `n:num`; `65696`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_EPG_STK_CONT0 = prove
 (`!(sp:int64) n. n <= 65696 ==> contained (sp,n) (sp,65696)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sp:int64`; `0`; `n:num`] S2N_EPG_STK_CONT) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

(* The two regions against the regions of the allocator                      *)

let S2N_EPG_STK_REGIONS_TAC =
  SUBGOAL_THEN
   `ALL (nonoverlapping (word_add (stackpointer:int64) (word 65656),40))
        (regions:(int64#num)list)` ASSUME_TAC THENL
   [S2N_ERGA_ALLC_TAC `stackpointer:int64` `65696` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_EPG_STK_CONT THEN CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (stackpointer:int64,65584))
        (regions:(int64#num)list)` ASSUME_TAC THENL
   [S2N_ERGA_ALLC_TAC `stackpointer:int64` `65696` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_EPG_STK_CONT0 THEN CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (stackpointer:int64,65584)
                   (word_add stackpointer (word 65656),40)` ASSUME_TAC THENL
   [MP_TAC(SPEC `stackpointer:int64` S2N_EPG_SP_BOUND) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC];;

let S2N_EPG_SP_FACTS_TAC =
  MP_TAC(SPEC `stackpointer:int64` S2N_EPG_SP_BOUND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* S2N_ERGA_SUB_TAC with extra rewrites for the callee's instance            *)

let S2N_EPG_SUB_TAC extra (execth,subth) =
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
    S2N_ERGA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @ extra @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ERGA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ERGA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_ERGA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ERGA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_EPG_RECV_CALL =
  let extra = [VAL_WORD_0; WORD_ADD_0; SUB_0; LE_0; LE_REFL] in
  S2N_EPG_NEXT_TAC(fun n ->
    S2N_EPG_SUB_TAC extra (S2N_EPG_EXEC,
      S2N_EXTENSION_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`ext:int64`; `conn:int64`; `word_add stackpointer (word 65656):int64`;
      `iana:int16`; `resp:byte`; `minv:int16`; `recvf:int64`; `cc:num`;
      `av:byte`; `snt:num`; `rcv:num`; `rsp:num`; `d:byte list`;
      `R:num->num->num->bool`; `E:num->num->num->bool`; `pdata:int64`;
        `psize:int32`;
      `word 0:int32`; `psize:int32`; `psize:int32`;
      `read (memory :> bytes8(word_add stackpointer (word 65692))) s`;
      `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`; `mka:num`;
      `pc:num`; `read X30 s`; `word_add stackpointer (word 65584):int64`;
      `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
      `ka:int64`; `kl:num`; `ko:num->K`; `regions:(int64#num)list`;
      `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`] n);;

let S2N_EPG_RECV_CONTRACT_TAC =
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(pdata:int64 = word 0)` &&
       can (find_term (fun t -> match t with
         Const("s2n_extension_recv_recv_gcontract_gcc13_O2",_) -> true
       | _ -> false)) (concl th)
    then ASSUME_TAC(MP th (ASSUME `~(pdata:int64 = word 0)`)) else NO_TAC);;

(* The tail of the function after a call that changed the heap and AWS-LC's  *)
(* region: h' and m' name what the call left                                 *)

let S2N_EPG_TAIL_CALL2 hh mm c0 =
  S2N_EPG_NEXT_TAC(fun n ->
    S2N_ERGA_SUB_TAC (S2N_EPG_EXEC, S2N_EPG_TAIL)
     [`conn:int64`; `parsed:int64`; `ins:bool`; `id:num`; c0; `pproc:byte`;
      hh; `blocks:(int64#num)list`; `cont:int64#num->num`; mm;
      `pc:num`; `word_add stackpointer (word 65696):int64`; `ka:int64`;
      `kl:num`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `returnaddress:int64`;
      `x19_init:int64`; `x20_init:int64`; `x21_init:int64`; `x22_init:int64`;
      `x23_init:int64`; `x24_init:int64`; `x29_init:int64`] n);;

(* The connection's bytes at the current state, as the argument of the tail  *)

let S2N_EPG_TAIL_CALL3 hh mm =
  W(fun (asl,w) ->
    let s = rand w in
    let pat = mk_comb(`read (memory :> bytes(conn:int64,4280)):
                         armstate->num`,s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pat) asl) in
    S2N_EPG_TAIL_CALL2 hh mm (rand(concl th)));;

(* ------------------------------------------------------------------------- *)
(* The paths of an entry that was not received (the data pointer is NULL):   *)
(* the if_missing callback is called unless the type is skipped.             *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_PATH_SKIP_TAC =
  S2N_EPG_MISSING_CALL_TAC THEN S2N_EPG_STEPS_TAC 1 THEN
  S2N_EPG_TAIL_CALL `cc:num` THEN S2N_EPG_TAIL_END_TAC THEN
  DISJ1_TAC THEN
  EXISTS_TAC `s2n_epg_flag_gcc13_O2 ins iana pproc cc` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_epg_ok_gcc13_O2] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN ASM_REWRITE_TAC[]];;

let S2N_EPG_PATH_CALLBACK_TAC =
  S2N_EPG_WR_PREP_TAC THEN S2N_EPG_MISSING_CALL_TAC THEN
  ASM_CASES_TAC `mb:bool` THENL
   [S2N_EPG_MB_RESOLVE_TAC `mb:bool` THEN S2N_EPG_STEPS_TAC 1 THEN
    S2N_EPG_REGION_SPLICE_TAC THEN
    S2N_EPG_TAIL_CALL `s2n_elp_put_gcc13_O2 cc wo wl mw'` THEN
    S2N_EPG_TAIL_END_TAC THEN
    DISJ1_TAC THEN
    EXISTS_TAC `s2n_epg_flag_gcc13_O2 ins iana pproc
                 (s2n_elp_put_gcc13_O2 cc wo wl mw')` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_epg_ok_gcc13_O2] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN ASM_REWRITE_TAC[]];
    S2N_EPG_MB_RESOLVE_TAC `~mb` THEN S2N_EPG_STEPS_TAC 1 THEN
    S2N_EPG_RUN_TAC THEN S2N_EPG_TAIL_END_TAC THEN
    DISJ2_TAC THEN EXISTS_TAC `merr:num` THEN
    REWRITE_TAC[s2n_epg_err_gcc13_O2] THEN ASM_REWRITE_TAC[]];;

let S2N_EPG_PATH_MISSING_TAC =
  S2N_PC_TAC[] THEN S2N_EPG_STEPS_TAC 2 THEN S2N_EPG_ENTRY_TAC THEN
  S2N_EPG_STEPS_TAC 2 THEN S2N_EPG_STEPS_TAC 3 THEN
  S2N_EPG_REGION_FACTS_TAC THEN S2N_EPG_MISSING_CONTRACT_TAC THEN
  ASM_CASES_TAC `bit 0 (resp:byte) /\ ~ODD(snt DIV 2 EXP id) \/
                 val(av:byte) < val(minv:int16)` THENL
   [S2N_EPG_PATH_SKIP_TAC; S2N_EPG_PATH_CALLBACK_TAC];;

let S2N_EPG_PATH_PROC_TAC =
  S2N_PC_TAC[] THEN S2N_EPG_PROC_PATH_TAC;;

(* The path of an unsupported type: the error report of the lookup of its id *)

let S2N_EPG_PATH_UNSUP_TAC =
  S2N_EPG_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ERGA_SNAP0_TAC THEN
  ARM_STEPS_TAC S2N_EPG_EXEC (1--14) THEN S2N_EPG_W16_TAC THEN
  S2N_EPG_SIM_TAC S2N_EPG_IANA []
   [`iana:int16`; `word_add stackpointer (word 65655):int64`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  S2N_EPG_RUN_TAC THEN S2N_EPG_TAIL_END_TAC THEN
  DISJ2_TAC THEN EXISTS_TAC `S2N_ERR_UNRECOGNIZED_EXTENSION:num` THEN
  REWRITE_TAC[s2n_epg_err_gcc13_O2] THEN ASM_REWRITE_TAC[];;

(* The statement with the region that the callback of a missing extension   *)
(* may write in the frame (the region is inside the pieces of the frame of   *)
(* the theorem, but not a union of them: see the end of the file)            *)

let S2N_EPG_MAIN_STMT =
  let vs,body = strip_forall
    S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let extra = `memory :> bytes(word_add (conn:int64) (word wo),wl)` in
  let tlsb_r = `memory :> bytes(tlsb:int64,libs2n_tls_size)` in
  let rec tx tm =
    match tm with
      Comb(Comb(Const("CONS",_),h),t) when h = tlsb_r ->
        mk_comb(mk_comb(rator(rator tm),h),mk_comb(mk_comb(rator(rator
          tm),extra),t))
    | Comb(f,x) -> mk_comb(tx f,tx x)
    | Abs(v,b) -> mk_abs(v,tx b)
    | _ -> tm in
  list_mk_forall(vs,tx body);;

(* ------------------------------------------------------------------------- *)
(* The paths of an entry that was received (the data pointer is not NULL):   *)
(* the type check, the stuffer over the data in the frame (s2n_stuffer_init  *)
(* with the blob of the entry, then s2n_stuffer_skip_write of its size), and *)
(* the call of s2n_extension_recv with the generalized contract, by the      *)
(* cases of the response without a request, of the minimum version, and of   *)
(* the result of the callback.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_PATH_A_TAC =
  S2N_EPG_RECV_CALL THEN S2N_EPG_STEPS_TAC 1 THEN S2N_EPG_RUN_TAC THEN
  S2N_EPG_TAIL_END_TAC THEN DISJ2_TAC THEN
  EXISTS_TAC `S2N_ERR_UNSUPPORTED_EXTENSION:num` THEN
  REWRITE_TAC[s2n_epg_err_gcc13_O2] THEN ASM_REWRITE_TAC[];;

let S2N_EPG_PATH_B_TAC =
  S2N_EPG_RECV_CALL THEN S2N_EPG_STEPS_TAC 1 THEN
  S2N_EPG_TAIL_CALL2 `h':H` `m':num` `cc:num` THEN S2N_EPG_TAIL_END_TAC THEN
  DISJ1_TAC THEN EXISTS_TAC `s2n_epg_flag_gcc13_O2 ins iana pproc cc` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_epg_ok_gcc13_O2] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN ASM_REWRITE_TAC[]];;

let S2N_EPG_PATH_C_TAC =
  S2N_EPG_RECV_CALL THENL
   [S2N_EPG_STEPS_TAC 1 THEN S2N_EPG_TAIL_CALL3 `h':H` `m':num` THEN
    S2N_EPG_TAIL_END_TAC THEN DISJ1_TAC THEN
    EXISTS_TAC `s2n_epg_flag_gcc13_O2 ins iana pproc
      (s2n_elp_put_gcc13_O2 c' (s2n_epg_bitmap_offset_gcc13_O2 resp) 3
        (s2n_extension_send_mark_gcc13_O2
          (if bit 0 resp then rsp else rcv) id))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_epg_ok_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `c':num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[s2n_epg_flag_gcc13_O2; s2n_epg_bitmap_offset_gcc13_O2] THEN
      ASM_REWRITE_TAC[]];
    S2N_EPG_STEPS_TAC 1 THEN S2N_EPG_RUN_TAC THEN S2N_EPG_TAIL_END_TAC THEN
    DISJ2_TAC THEN EXISTS_TAC `e:num` THEN
    REWRITE_TAC[s2n_epg_err_gcc13_O2] THEN ASM_REWRITE_TAC[]];;

let S2N_EPG_PATH_RECV_TAC =
  S2N_EPG_STEPS_TAC 7 THEN
  S2N_EPG_SIM_TAC S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT []
   [`word_add stackpointer (word 65656):int64`;
    `word_add parsed (word(32 * id)):int64`;
    `read (memory :> bytes(word_add parsed (word(32 * id)),24)) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  S2N_EPG_COPY_TAC THEN
  S2N_EPG_STEPS_TAC 4 THEN S2N_EPG_WREG_TAC `W1` `psize:int32` THEN
  S2N_EPG_SIM_TAC S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [VAL_WORD_0; LE_0; ADD_CLAUSES; LT_REFL]
   [`word_add stackpointer (word 65656):int64`; `psize:int32`;
    `psize:int32`; `word 0:int32`; `word 0:int32`;
    `read (memory :> bytes8(word_add stackpointer (word 65692))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0; VAL_WORD_0; ADD_CLAUSES;
                              S2N_EPG_MAX0; WORD_VAL]) THEN
  S2N_EPG_STEPS_TAC 5 THEN
  S2N_EPG_STK_FACTS_TAC THEN S2N_EPG_STK_REGIONS_TAC THEN
  S2N_EPG_SP_FACTS_TAC THEN S2N_EPG_RECV_CONTRACT_TAC THEN
  ASM_CASES_TAC `bit 0 (resp:byte) /\ ~ODD(snt DIV 2 EXP id)` THENL
   [S2N_EPG_PATH_A_TAC;
    ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THENL
     [S2N_EPG_PATH_B_TAC; S2N_EPG_PATH_C_TAC]];;

let S2N_EPG_PATH_P1_TAC =
  ASM_CASES_TAC `bit 0 (pproc:byte)` THENL
   [S2N_EPG_PATH_PROC_TAC;
    S2N_PC_TAC[] THEN S2N_EPG_STEPS_TAC 2 THEN S2N_EPG_ENTRY_TAC THEN
    S2N_EPG_STEPS_TAC 2 THEN S2N_PC_TAC[VAL_EQ_0] THEN
    S2N_EPG_STEPS_TAC 4 THEN
    S2N_EPG_PC_CONV_TAC
     (S2N_EPG_ZX_CONV THENC REWRITE_CONV[S2N_EPG_TYPE_EQ]) THEN
    ASM_CASES_TAC `ptype:int16 = iana` THENL
     [S2N_PC_TAC[] THEN S2N_EPG_PATH_RECV_TAC;
      S2N_PC_TAC[] THEN S2N_EPG_RUN_TAC THEN S2N_EPG_TAIL_END_TAC THEN
      DISJ2_TAC THEN EXISTS_TAC `S2N_ERR_INVALID_PARSED_EXTENSIONS:num` THEN
      REWRITE_TAC[s2n_epg_err_gcc13_O2] THEN ASM_REWRITE_TAC[]]];;

let S2N_EPG_PATH_P0_TAC =
  ASM_CASES_TAC `bit 0 (pproc:byte)` THENL
   [S2N_EPG_PATH_PROC_TAC; S2N_EPG_PATH_MISSING_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof: the setup, the type not supported, and the paths through the   *)
(* entry of the id for the cases of the data pointer.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_MAIN = prove
 (S2N_EPG_MAIN_STMT,
  S2N_EPG_SETUP_TAC THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THENL
   [S2N_EPG_SUP_SETUP_TAC THEN
    ASM_CASES_TAC `pdata:int64 = word 0` THENL
     [S2N_EPG_ENTRY_STEPS_TAC THEN S2N_EPG_PATH_P0_TAC;
      S2N_EPG_ENTRY_STEPS_TAC THEN S2N_EPG_PATH_P1_TAC];
    S2N_EPG_PATH_UNSUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem proved is that of the statement with the region (conn +
   wo,wl) *)
(* that the callback of a missing extension may write in the frame; the      *)
(* statement of the theorem has only the pieces of the connection that the   *)
(* callbacks may write, and the region lies inside one of them.              *)
(* ------------------------------------------------------------------------- *)

let S2N_EPG_WR_PIECES = prove
 (`!(conn:int64) wo wl.
     wo + wl <= 4280 /\ (wo + wl <= 80 \/ 89 <= wo) /\
     (wo + wl <= 2808 \/ 3512 <= wo)
     ==> contained (word_add conn (word wo),wl) (conn,80) \/
         contained (word_add conn (word wo),wl)
                   (word_add conn (word 83),2725) \/
         contained (word_add conn (word wo),wl)
                   (word_add conn (word 3512),768)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `wo + wl <= 80` THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`conn:int64`; `wo:num`; `0`; `wl:num`; `80`]
      S2N_ERGA_CONTAINED_ADD) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `wo + wl <= 2808` THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN
    MATCH_MP_TAC S2N_ERGA_CONTAINED_ADD THEN ASM_ARITH_TAC;
    DISJ2_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC S2N_ERGA_CONTAINED_ADD THEN ASM_ARITH_TAC]);;

let S2N_EPG_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ALLOC_CONTAINED_TAC ORELSE
     S2N_ERGA_CONTAINED_TAC ORELSE S2N_ERGA_CONTAINED_ADD_TAC) in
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

let S2N_EPG_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_EPG_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EPG_FRAME_SUBSUMED_TAC =
  W(fun (asl,w) ->
    S2N_EPG_ALLOC_SUBSUMED_TAC (S2N_ERGA_FRAME_IDEMPOT_RULE (rand w)));;

let S2N_EPG_FRAMES =
  let get stmt =
    let _,body = strip_forall stmt in
    let _,concl = dest_imp body in
    last (snd(strip_comb concl)) in
  (get S2N_EPG_MAIN_STMT,
   get S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT);;

let S2N_EPG_FRAME_LEMMA_STMT =
  mk_imp(`wo + wl <= 4280 /\ (wo + wl <= 80 \/ 89 <= wo) /\
          (wo + wl <= 2808 \/ 3512 <= wo)`,
         list_mk_icomb "subsumed" [fst S2N_EPG_FRAMES; snd S2N_EPG_FRAMES]);;

let S2N_EPG_FRAME_LEMMA = prove
 (S2N_EPG_FRAME_LEMMA_STMT,
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP (SPEC_ALL S2N_EPG_WR_PIECES) th) THEN ASSUME_TAC th) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  S2N_EPG_FRAME_SUBSUMED_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem: the frame without the region of the callback of a missing    *)
(* extension, which lies inside the pieces of the connection that the frame  *)
(* has.                                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hth ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS hth) THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (fst S2N_EPG_FRAMES) THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_EPG_FRAME_LEMMA THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ACCEPT_TAC(MP (SPEC_ALL S2N_EPG_MAIN) hth)]));;
