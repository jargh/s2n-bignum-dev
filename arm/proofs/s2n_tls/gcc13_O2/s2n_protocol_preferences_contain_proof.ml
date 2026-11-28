(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_protocol_preferences_contain_spec.ml. The     *)
(* loop over the names is proved by the lemma S2N_PPC_LOOP, from the loop    *)
(* head (the label loop1, where at least one byte is left) to the return,    *)
(* by induction on the bound k of the decoder s2n_ppc_contains_gcc13_O2,     *)
(* for any read cursor rc and remaining bytes l: an iteration reads a name   *)
(* q with s2n_protocol_preferences_read (an error, or the name and the rest  *)
(* r), compares its size with that of p and then the bytes with memcmp, and  *)
(* either returns (found, an error, or r empty) or comes back to the head    *)
(* with r, where the induction hypothesis is used as a big step. The cases   *)
(* are split before the simulation, by the decoder of ProtocolName, the      *)
(* sizes, q = p and r = []. The success of s2n_protocol_preferences_read and *)
(* the contract of memcmp are used through corollaries whose postconditions  *)
(* have no quantifier (S2N_PPC_READ_OK, S2N_PPC_MEMCMP). The main proof has  *)
(* the three error reports for NULL pointers, the stuffer made of the list   *)
(* (s2n_stuffer_init, s2n_stuffer_skip_write), the empty list, and the loop. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_protocol_preferences_contain_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_protocol_preferences_contain"; "plt_tls_get_addr"; "plt_memcmp"];;

let S2N_PPC_EXEC = S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Lists: their length and suffixes in memory, the first index at which two  *)
(* lists of the same length differ, and the decoder of ProtocolName.         *)
(* ------------------------------------------------------------------------- *)

let S2N_PPC_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_PPC_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_PPC_BYTELIST_SUFFIX = prove
 (`!(a:int64) n x r s.
     read (memory :> bytelist(a,n)) s = APPEND x r
     ==> read (memory :> bytelist(word_add a (word(LENGTH x)),LENGTH r)) s =
         r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_PPC_BYTELIST_LENGTH) THEN
  REWRITE_TAC[LENGTH_APPEND] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_PPC_BYTELIST_APPEND]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_PPC_FIRST_DIFF = prove
 (`!x y:A list.
     LENGTH x = LENGTH y /\ ~(x = y)
     ==> ?k. k < LENGTH x /\ (!i. i < k ==> EL i x = EL i y) /\
             ~(EL k x = EL k y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. k < LENGTH(x:A list) /\ ~(EL k x = EL k y)` MP_TAC THENL
   [ASM_MESON_TAC[LIST_EQ]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_MESON_TAC[LT_TRANS]);;

let S2N_PPC_SOME = prove
 (`!x:(A#B)option. ~(x = NONE) ==> ?a b. x = SOME(a,b)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_PPC_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_PPC_GET_NAME = prove
 (`!l q r. s2n_ppr_tls_get_protocol_name l = SOME(q,r)
           ==> 1 <= LENGTH q /\ LENGTH q <= 255 /\
               l = APPEND (CONS (word(LENGTH q)) q) r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes]
    S2N_PPR_TLS_DECODES_GET_PROTOCOL_NAME] THEN
  REWRITE_TAC[s2n_ppr_tls_protocol_name_wf; tls_bounded;
              s2n_ppr_tls_protocol_name; tls_vector] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tls_uint; num_CONV `1`; bytelist_of_num; REVERSE; APPEND] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_PPC_CONTAINS_NIL = prove
 (`!k p. s2n_ppc_contains_gcc13_O2 k [] p = SOME(F,[])`,
  INDUCT_TAC THEN REWRITE_TAC[s2n_ppc_contains_gcc13_O2]);;

let S2N_PPC_CONTAINS_CONS = prove
 (`!k l p. ~(l = [])
           ==> s2n_ppc_contains_gcc13_O2 (SUC k) l p =
               tls_bind (s2n_ppr_tls_get_protocol_name l)
                (\q r. if q = p then SOME(T,r)
                       else s2n_ppc_contains_gcc13_O2 k r p)`,
  SIMP_TAC[s2n_ppc_contains_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* Words: pointers into a range that does not contain 0, the comparison of   *)
(* the cursors (rc = wc - n against wc), and of the sizes of the names.      *)
(* ------------------------------------------------------------------------- *)

let S2N_PPC_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_PPC_CMP_REST = prove
 (`!(csize:int32) n.
     n <= val csize
     ==> (val(word_sub csize (word(val csize - n))) = 0 <=> n = 0) /\
         val(word(val csize - n):int32) = val csize - n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `csize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(val(csize:int32) - n):int32) = val csize - n`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_PPC_SIZE_NE = prove
 (`!n (x:int32). n <= 255 /\ ~(n = val x) ==> ~(word n = x)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(n = val(x:int32))` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The contract of memcmp for two byte lists of the 32-bit length n (in X2   *)
(* zero-extended): the low half of the result is 0 exactly if they are       *)
(* equal, the result being a ghost r of X0.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PPC_MEMCMP = prove
 (`!f ea el ev.
     s2n_cipher_suite_from_iana_memcmp_contract f ea el ev
     ==> !p q (n:int32) x y returnaddress.
           ensures arm
            (\s. read PC s = f /\
                 read X30 s = returnaddress /\
                 C_ARGUMENTS [p; q; word_zx n] s /\
                 read (memory :> bytes(ea,el)) s = ev /\
                 read (memory :> bytelist(p,val n)) s = x /\
                 read (memory :> bytelist(q,val n)) s = y)
            (\s. read PC s = returnaddress /\
                 ?r. read X0 s = r /\ (val(word_zx r:int32) = 0 <=> x = y))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X30])`,
  REWRITE_TAC[s2n_cipher_suite_from_iana_memcmp_contract] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_zx(n:int32):int64) = val n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `n:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(x:byte list) = val(n:int32) /\
                 LENGTH(y:byte list) = val n` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`p:int64`; `q:int64`; `word_zx(n:int32):int64`; `x:byte list`;
      `y:byte list`; `returnaddress:int64`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
    X_GEN_TAC `s:armstate` THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `read X0 s` THEN REWRITE_TAC[VAL_EQ_0] THEN
    EQ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`x:byte list`; `y:byte list`] S2N_PPC_FIRST_DIFF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    ASM_MESON_TAC[S2N_PPC_BYTELIST_LENGTH]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_protocol_preferences_read when a name is read, with    *)
(* the postcondition for that name q and rest r (no quantifier) and the      *)
(* frame for non-NULL pointers.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PPC_READ_OK = prove
 (`!stuffer blob bdata bsize rc wc fl l q r pc returnaddress stackpointer
    tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(blob = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
       ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (blob,24))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
       ea,el; stuffer,40; bdata,val bsize] /\
     s2n_ppr_tls_get_protocol_name l = SOME(q,r)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_protocol_preferences_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = blob /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add stuffer (word 24))) s =
               word(val wc - LENGTH r) /\
               read (memory :> bytes8(word_add stuffer (word 36))) s =
               word_or fl (word 4) /\
               read (memory :> bytes64 blob) s =
               word_add bdata (word(val rc + 1)) /\
               read (memory :> bytes32(word_add blob (word 8))) s =
               word(LENGTH q) /\
               read (memory :> bytelist(word_add bdata (word(val rc + 1)),
                                        LENGTH q)) s = q)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128)] ,,
           MAYCHANGE [memory :> bytes(blob,24);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`stuffer:int64`; `blob:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `fl:byte`; `l:byte list`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[option_DISTINCT; S2N_PPC_UNWIND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tactics: the obviously true facts (as S2N_PPR_PURE_TAC), the simulation   *)
(* (S2N_RUN_TAC with s2n_protocol_preferences_read, or its corollary when a  *)
(* name is read, and memcmp through the PLT with the arguments mcargs, after *)
(* the zero extensions of the length in X2 are removed), the big step to the *)
(* next state, and the results in W0.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_PPC_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_PPC_RUN_TAC readok mcargs =
  let ex = S2N_PPC_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and rd = sim S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rk = sim S2N_PPC_READ_OK in
  let rd_args =
   [`word_add stk (word 200):int64`; `word_add stk (word 176):int64`;
    `cdata:int64`; `csize:int32`; `rc:int32`; `csize:int32`; `fl:byte`;
    `l:byte list`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and rk_args =
   [`word_add stk (word 200):int64`; `word_add stk (word 176):int64`;
    `cdata:int64`; `csize:int32`; `rc:int32`; `csize:int32`; `fl:byte`;
    `l:byte list`; `q:byte list`; `r:byte list`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_protocol_preferences_read",
    (fun k -> if readok then rk rk_args k else rd rd_args k);
    layout "plt_memcmp",
    (fun k -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; WORD_VAL]) THEN
              S2N_PLT_TAC ex (k - 1) THEN
              S2N_CALL_TAC "memcmp" ex mcargs (k + 4))]);;

let S2N_PPC_NEXT_STATE (asl,w) =
  let w' = if is_imp w then rand w else w in
  match rand w' with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      "s"^string_of_int(int_of_string(String.sub sn 1 (String.length sn - 1))
                        + 1)
  | _ -> failwith "S2N_PPC_NEXT_STATE";;

let S2N_PPC_BIGSTEP_TAC =
  W(fun g -> ARM_BIGSTEP_TAC S2N_PPC_EXEC (S2N_PPC_NEXT_STATE g));;

let S2N_PPC_W0_TAC =
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN TRY(CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The loop, from its head (loop1) in the frame at word_add stk (word 128),  *)
(* with the stuffer of the list at stk + 200 (its read cursor rc, the bytes  *)
(* l left, not empty) and the blob of a name at stk + 176, to the return.    *)
(* ------------------------------------------------------------------------- *)

let S2N_PPC_LOOP_STMT =
 `!pc protocol contains cdata csize pdata psize p stk tga mmf mcf tlsb ea el
   ev x29v x30v x19v x20v x21v x22v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 (word_add stk (word 128)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     ~(cdata = word 0) /\ val cdata + val csize < 2 EXP 64 /\
     ALL (nonoverlapping (stk,240))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (contains,1))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          stk,240; tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (protocol,24))
         [stk,240; tlsb,libs2n_tls_size; contains,1] /\
     ALL (nonoverlapping (cdata,val csize))
         [stk,240; tlsb,libs2n_tls_size; contains,1] /\
     ALL (nonoverlapping (pdata,val psize))
         [stk,240; tlsb,libs2n_tls_size; contains,1]
     ==> !k rc fl l.
           ~(l = []) /\ LENGTH l <= k /\ val rc <= val csize
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s =
                     word(pc + s2n_protocol_preferences_contain_loop1) /\
                     read SP s = word_add stk (word 128) /\
                     read X19 s = protocol /\
                     read X20 s = word_add stk (word 200) /\
                     read X21 s = contains /\
                     read X22 s = word_add stk (word 176) /\
                     read (memory :> bytes64(word_add stk (word 200))) s =
                     cdata /\
                     read (memory :> bytes32(word_add stk (word 208))) s =
                     csize /\
                     read (memory :> bytes32(word_add stk (word 224))) s =
                     rc /\
                     read (memory :> bytes32(word_add stk (word 228))) s =
                     csize /\
                     read (memory :> bytes8(word_add stk (word 236))) s =
                     fl /\
                     read (memory :> bytelist(word_add cdata (word(val rc)),
                                              val csize - val rc)) s = l /\
                     read (memory :> bytes64 protocol) s = pdata /\
                     read (memory :> bytes32(word_add protocol (word 8))) s =
                     psize /\
                     read (memory :> bytelist(pdata,val psize)) s = p /\
                     read (memory :> bytes8 contains) s = word 0 /\
                     read (memory :> bytes64(word_add stk (word 128))) s =
                     x29v /\
                     read (memory :> bytes64(word_add stk (word 136))) s =
                     x30v /\
                     read (memory :> bytes64(word_add stk (word 144))) s =
                     x19v /\
                     read (memory :> bytes64(word_add stk (word 152))) s =
                     x20v /\
                     read (memory :> bytes64(word_add stk (word 160))) s =
                     x21v /\
                     read (memory :> bytes64(word_add stk (word 168))) s =
                     x22v /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes64(word(pc + got_memcmp))) s =
                     mcf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = x30v /\
                     read SP s = word_add stk (word 240) /\
                     read X19 s = x19v /\ read X20 s = x20v /\
                     read X21 s = x21v /\ read X22 s = x22v /\
                     read X29 s = x29v /\ read X30 s = x30v /\
                     (if s2n_ppc_contains_gcc13_O2 k l p = NONE then
                        read X0 s = word 0xffffffff /\
                        (read (memory :> bytes32(word_add tlsb
                                (word tls_s2n_errno))) s =
                         word S2N_ERR_SAFETY \/
                         read (memory :> bytes32(word_add tlsb
                                (word tls_s2n_errno))) s =
                         word S2N_ERR_NULL) /\
                        read (memory :> bytes8 contains) s = word 0
                      else
                        read W0 s = word 0 /\
                        !b r. s2n_ppc_contains_gcc13_O2 k l p = SOME(b,r)
                              ==> read (memory :> bytes8 contains) s =
                                  (if b then word 1 else word 0)))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
                 MAYCHANGE [memory :> bytes(stk,240);
                            memory :> bytes(contains,1);
                            memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* The bytes r after the name read, at s0, from those of l                   *)

let S2N_PPC_REST_TAC =
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add cdata
       (word(val(csize:int32) - LENGTH(r:byte list))),LENGTH r)) s0 = r`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `word_add cdata (word(val(csize:int32) - LENGTH(r:byte list))):int64 =
      word_add (word_add cdata (word(val(rc:int32))))
       (word(LENGTH(CONS (word(LENGTH(q:byte list)):byte) q)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[LENGTH; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `val(rc:int32) + 1 + LENGTH(q:byte list) =
         val(csize:int32) - LENGTH(r:byte list)`)) THEN
      ARITH_TAC;
      MATCH_MP_TAC S2N_PPC_BYTELIST_SUFFIX THEN
      EXISTS_TAC `val(csize:int32) - val(rc:int32)` THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) &&
                               lhs(concl th) = `l:byte list`
                            then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

(* The induction hypothesis at the head, for the rest r and the new cursor   *)

let S2N_PPC_IH_TAC =
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`word(val(csize:int32) - LENGTH(r:byte list)):int32`;
    `word_or fl (word 4):byte`; `r:byte list`] o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
         (concl th))) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(r:byte list) <= val(csize:int32)` then
      let th1 = CONJUNCT2(MATCH_MP S2N_PPC_CMP_REST th)
      and th2 = MP (ARITH_RULE `LENGTH(r:byte list) <= val(csize:int32)
                    ==> val csize - (val csize - LENGTH r) = LENGTH r`) th in
      REWRITE_TAC[th1; th2]
    else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  S2N_PPC_BIGSTEP_TAC THEN S2N_FINAL_TAC;;

let S2N_PPC_LOOP = prove
 (S2N_PPC_LOOP_STMT,
  let mc_eq = [`read X0 s`; `read X1 s`; `psize:int32`; `q:byte list`;
               `q:byte list`; `read X30 s`]
  and mc_ne = [`read X0 s`; `read X1 s`; `psize:int32`; `q:byte list`;
               `p:byte list`; `read X30 s`]
  and size_eq_tac =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_VAL; WORD_SUB_REFL; VAL_WORD_0]
  and size_ne_tac = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]
  and end_tac =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; LENGTH; SUB_0; WORD_VAL; WORD_SUB_REFL;
               VAL_WORD_0]
  and more_tac =
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH(r:byte list) <= val(csize:int32)` then
        S2N_PC_TAC[WORD_ZX_ZX_32_64; MATCH_MP S2N_PPC_CMP_REST th;
                   LENGTH_EQ_NIL]
      else NO_TAC)
  and start = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and nil_tac =
    ASM_REWRITE_TAC[S2N_PPC_CONTAINS_NIL; option_DISTINCT; S2N_PPC_UNWIND] in
  (* After the name: the end of the list or the next iteration *)
  let next_tac size_tac mcargs =
    ASM_CASES_TAC `r:byte list = []` THENL
     [nil_tac THEN start THEN S2N_PPC_RUN_TAC true [] THEN size_tac THEN
      S2N_PPC_RUN_TAC true mcargs THEN end_tac THEN
      S2N_PPC_RUN_TAC true [] THEN S2N_FINAL_TAC THEN S2N_PPC_W0_TAC;
      ENSURES_INIT_TAC "s0" THEN S2N_PPC_REST_TAC THEN
      S2N_PCREL_MEMORY_TAC THEN S2N_PPC_RUN_TAC true [] THEN size_tac THEN
      S2N_PPC_RUN_TAC true mcargs THEN more_tac THEN S2N_PPC_IH_TAC] in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN LABEL_TAC "memcmp" (MATCH_MP S2N_PPC_MEMCMP mcc) THEN
    STRIP_ASSUME_TAC rest) THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stk:int64`; `240`; mk_small_numeral k] S2N_PPC_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC)
   [176; 200] THEN
  SUBGOAL_THEN `val(csize:int32) <= val csize` ASSUME_TAC THENL
   [REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`rc:int32`; `fl:byte`; `l:byte list`] THEN
  STRIP_TAC THEN
  S2N_PPC_PURE_TAC `LENGTH(l:byte list) = val(csize:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_PPC_BYTELIST_LENGTH)) THEN
  S2N_PPC_PURE_TAC `LENGTH(p:byte list) = val(psize:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_PPC_BYTELIST_LENGTH)) THEN
  ASM_SIMP_TAC[S2N_PPC_CONTAINS_CONS] THEN
  ASM_CASES_TAC `s2n_ppr_tls_get_protocol_name l = NONE` THEN
  ASM_REWRITE_TAC[tls_bind] THENL
   [(* A name that cannot be read: the error of the read *)
    start THEN S2N_PPC_RUN_TAC false [] THEN S2N_FINAL_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* The name q and the rest r *)
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:byte list` (X_CHOOSE_TAC `r:byte list`) o
    MATCH_MP S2N_PPC_SOME) THEN
  ASM_REWRITE_TAC[tls_bind] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_PPC_GET_NAME) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(l:byte list) = 1 + LENGTH(q:byte list) +
                LENGTH(r:byte list)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if lhs(concl th) = `l:byte list`
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else NO_TAC) THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH(r:byte list) <= k /\
    val(rc:int32) + 1 + LENGTH(q:byte list) = val(csize:int32) - LENGTH r /\
    LENGTH r <= val csize /\ LENGTH r < 2 EXP 32` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `csize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `q:byte list = p` THENL
   [(* The name is p: true is stored at contains *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `q:byte list = p`)) THEN
    REWRITE_TAC[option_DISTINCT; S2N_PPC_UNWIND] THEN
    start THEN S2N_PPC_RUN_TAC true [] THEN size_eq_tac THEN
    S2N_PPC_RUN_TAC true mc_eq THEN S2N_FINAL_TAC THEN S2N_PPC_W0_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(q:byte list) = val(psize:int32)` THENL
   [(* The same size: memcmp tells them apart *)
    next_tac size_eq_tac mc_ne;
    (* Different sizes *)
    SUBGOAL_THEN `~(word(LENGTH(q:byte list)) = psize:int32)` ASSUME_TAC
    THENL [MATCH_MP_TAC S2N_PPC_SIZE_NE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    next_tac size_ne_tac []]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the blob of the list copied into the stuffer (its fields  *)
(* from the 24 bytes), the 32-bit size in W1, the run with the callees, and  *)
(* the hypotheses of S2N_PPC_LOOP at the head.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PPC_BLOB_FIELDS = prove
 (`!(a:int64) (b:int64) s.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `!c:int64. read (bytes(c,8)) (read memory s) =
                            read (memory :> bytes(c,24)) s MOD 2 EXP (8 * 8)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[bytes32; asword; through; read; READ_COMPONENT_COMPOSE] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!c:int64. read (bytes(word_add c (word 8),4)) (read memory s) =
                (read (memory :> bytes(c,24)) s DIV 2 EXP (8 * 8)) MOD
                2 EXP (8 * 4)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV;
                               READ_BYTES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]]]);;

let S2N_PPC_FOLD_CONV tm =
  match tm with
    Comb(Comb(Const("word_add",_),
              Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),a))),
         Comb(Const("word",_),b)) when is_numeral a && is_numeral b ->
      (REWR_CONV(GSYM WORD_ADD_ASSOC) THENC
       RAND_CONV(REWR_CONV(GSYM WORD_ADD) THENC RAND_CONV NUM_ADD_CONV)) tm
  | _ -> failwith "S2N_PPC_FOLD_CONV";;

let S2N_PPC_MAIN_RUN_TAC =
  let ex = S2N_PPC_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and si = sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sw = sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let si_args =
   [`word_add stackpointer (word 200):int64`; `prefs:int64`; `pblob:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
  and sw_args =
   [`word_add stackpointer (word 200):int64`; `csize:int32`; `csize:int32`;
    `word 0:int32`; `word 0:int32`;
    `read (memory :> bytes8 (word_add stackpointer (word 236))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] in
  let cur_state (asl,w) = rand w in
  let pblob_tac =
    W(fun g ->
      ABBREV_TAC (mk_eq(`pblob:num`,
        subst [cur_state g,`s:armstate`]
         `read (memory :> bytes(prefs:int64,24)) s`)))
  and fields_tac =
    W(fun g ->
      MP_TAC(SPECL [`word_add stackpointer (word 200):int64`; `prefs:int64`;
                    cur_state g] S2N_PPC_BLOB_FIELDS) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV S2N_PPC_FOLD_CONV) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC)
  and w1_tac =
    W(fun g ->
      SUBGOAL_THEN (subst [cur_state g,`s:armstate`]
                     `read W1 s = (csize:int32)`) ASSUME_TAC
      THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
        ALL_TAC])
  and wc_tac =
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0; VAL_WORD_0; ADD_CLAUSES;
      ARITH_RULE `MAX 0 n = n`; WORD_VAL]) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_init",
    (fun k -> pblob_tac THEN si si_args k THEN fields_tac);
    layout "s2n_stuffer_skip_write",
    (fun k -> w1_tac THEN sw sw_args k THEN wc_tac)]);;

let S2N_PPC_PRESERVED_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22`;;

(* The facts ~(val p = 0) for the pointers p not NULL, for the CBZs.         *)

let S2N_PPC_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_PPC_MAIN_RUN_TAC
  and preserved = S2N_PPC_PRESERVED_TAC
  and start = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and vals = S2N_PPC_VALS_TAC in
  let error_tac =
    STRIP_TAC THEN vals THEN preserved THEN start THEN run THEN S2N_FINAL_TAC
  and forget_length_tac =
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `LENGTH(cl:byte list) = val(csize:int32)`)) in
  MAP_EVERY X_GEN_TAC [`prefs:int64`; `protocol:int64`; `contains:int64`;
    `cdata:int64`; `csize:int32`; `cl:byte list`; `pdata:int64`;
    `psize:int32`; `p:byte list`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 240 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `mcf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC mcc THEN MP_TAC rest) THEN
  ASM_CASES_TAC `contains:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL contains *) error_tac; ALL_TAC] THEN
  ASM_CASES_TAC `prefs:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL protocol_preferences *) error_tac; ALL_TAC] THEN
  ASM_CASES_TAC `protocol:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL protocol *) error_tac; ALL_TAC] THEN
  STRIP_TAC THEN vals THEN preserved THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; `240`; mk_small_numeral k]
      S2N_PPC_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC)
   [176; 200] THEN
  S2N_PPC_PURE_TAC `LENGTH(cl:byte list) = val(csize:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_PPC_BYTELIST_LENGTH)) THEN
  SUBGOAL_THEN `val(word 0:int32) <= val(csize:int32) /\
                ~(val csize < val(word 0:int32) + val csize)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `csize:int32 = word 0` THENL
   [(* An empty list: false *)
    SUBGOAL_THEN `cl:byte list = []` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; VAL_WORD_0]; ALL_TAC] THEN
    REWRITE_TAC[LENGTH; S2N_PPC_CONTAINS_NIL; option_DISTINCT;
                S2N_PPC_UNWIND] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `LENGTH([]:byte list) = val(csize:int32)`)) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `csize:int32 = word 0` then
        start THEN run THEN
        S2N_PC_TAC[th; WORD_ZX_ZX_32_64; WORD_SUB_REFL; VAL_WORD_0] THEN
        run THEN S2N_FINAL_TAC THEN S2N_PPC_W0_TAC
      else NO_TAC);
    ALL_TAC] THEN
  (* A non-empty list: the loop *)
  SUBGOAL_THEN `~(cdata:int64 = word 0) /\ ~(cl:byte list = [])`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; VAL_EQ_0]];
    ALL_TAC] THEN
  forget_length_tac THEN
  start THEN run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; VAL_EQ_0] THEN
  MP_TAC(SPECL [`pc:num`; `protocol:int64`; `contains:int64`; `cdata:int64`;
    `csize:int32`; `pdata:int64`; `psize:int32`; `p:byte list`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `mcf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `x29_init:int64`;
    `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
    `x21_init:int64`; `x22_init:int64`] S2N_PPC_LOOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      if is_comb w && is_comb(rator w) &&
         rator(rator w) = `aligned:num->int64->bool`
      then ALIGNED_WORD_TAC else NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = rand(rand w) in
    DISCH_THEN(MP_TAC o SPECL [`LENGTH(cl:byte list)`; `word 0:int32`;
      subst [s,`s:armstate`]
       `read (memory :> bytes8 (word_add stackpointer (word 236))) s`;
      `cl:byte list`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL; VAL_WORD_0; LE_0]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_0; WORD_ADD_0; SUB_0;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_PPC_BIGSTEP_TAC THEN S2N_FINAL_TAC);;
