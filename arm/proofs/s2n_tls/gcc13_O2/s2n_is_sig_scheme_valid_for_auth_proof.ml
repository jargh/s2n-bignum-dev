(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_is_sig_scheme_valid_for_auth_spec.ml. The     *)
(* paths are split first by the NULL pointers, the key type t of the         *)
(* algorithm (so that the calls of s2n_signature_algorithm_get_pkey_type,    *)
(* s2n_get_compatible_cert_chain_and_key and                                 *)
(* s2n_get_auth_method_for_cert_type have known results) and the pointers    *)
(* whose fields are read (the certificate, its chain and first certificate,  *)
(* the key exchange), before the simulation, since the facts about their     *)
(* fields are conditional. The other conditions (the version, the private    *)
(* key, the key type and curve of the certificate, the mode, the ephemeral   *)
(* flag and the method) are split during the simulation when a branch needs  *)
(* them (S2N_VFA_DRIVE_TAC), so that the paths share their prefixes. The     *)
(* checks after the key (from 0x4da10, by the mode, the key exchange and the *)
(* method) are the lemma S2N_VFA_MODE, proved once for each key type and     *)
(* used as a big step. The outputs of the callees on the stack are not NULL  *)
(* by the alignment of the stack pointer (S2N_VFA_STACK_NONZERO).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_sig_scheme_valid_for_auth_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_is_sig_scheme_valid_for_auth"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: an address in an aligned stack frame that is not NULL, the key    *)
(* types, zero extensions, and the condition HI after CMP with #33.          *)
(* ------------------------------------------------------------------------- *)

let S2N_VFA_STACK_NONZERO = prove
 (`!sp:int64 a b.
     aligned 16 sp /\ b <= a /\ a < 2 EXP 64 /\ ~((a - b) MOD 16 = 0)
     ==> ~(word_add (word_sub sp (word a)) (word b) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word_sub sp (word a)) (word b):int64 =
                word_sub sp (word(a - b))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[WORD_SUB_EQ_0] THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (sp:int64)` THEN ASM_REWRITE_TAC[aligned] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(a - b) MOD 2 EXP 64 = a - b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DIVIDES_MOD; ARITH_EQ]);;

let S2N_VFA_PKEY_TYPE_LE = prove
 (`!alg. s2n_sig_alg_pkey_type_gcc13_O2 alg <= 4`,
  GEN_TAC THEN REWRITE_TAC[s2n_sig_alg_pkey_type_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_VFA_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_VFA_ZX_CLAUSES = prove
 (`(!b:byte. word_zx(word_zx b:int64):int32 = word_zx b) /\
   (!h:int16. word_zx(word_zx h:int64):int32 = word_zx h) /\
   (!b:byte. val(word_zx b:int32) = val b) /\
   (!b:byte. bit 0 (word_zx b:int32) <=> bit 0 b)`,
  REPEAT CONJ_TAC THEN GEN_TAC THENL
   [MATCH_MP_TAC S2N_VFA_ZX_ZX;
    MATCH_MP_TAC S2N_VFA_ZX_ZX;
    MATCH_MP_TAC VAL_WORD_ZX;
    REWRITE_TAC[BIT_WORD_ZX]] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  ARITH_TAC);;

let S2N_VFA_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The theorems of the callees for a known key type t: that of               *)
(* s2n_get_compatible_cert_chain_and_key for the index t (as S2N_VFA_GCCK of *)
(* s2n_is_cipher_suite_valid_for_auth_proof.ml), and that of                 *)
(* s2n_get_auth_method_for_cert_type for the type word t, with the cases     *)
(* decided.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_VFA_GCCK i =
  let it = mk_small_numeral i in
  let th = SPECL [`conn:int64`; mk_comb(`word:num->int32`,it)]
    S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV
    (mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,it))) in
  let eqs = map (fun k -> NUM_REDUCE_CONV
    (mk_binop `(+):num->num->num` (mk_small_numeral k)
       (mk_binop `( * ):num->num->num` `8` it))) [1440;1472;24] in
  let lth = NUM_REDUCE_CONV (mk_binop `(<):num->num->bool` it `4`) in
  REWRITE_RULE(vth::lth::eqs) th;;

let S2N_VFA_GAM i =
  let th = SPEC (mk_comb(`word:num->int32`,mk_small_numeral i))
    S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let rec under_forall c tm =
    if is_forall tm then BINDER_CONV (under_forall c) tm else c tm in
  CONV_RULE(under_forall(RAND_CONV
    (DEPTH_CONV WORD_NUM_RED_CONV THENC REWRITE_CONV[]))) th;;

(* ------------------------------------------------------------------------- *)
(* The simulation of a path: S2N_RUN_TAC with the calls; at a branch that it *)
(* cannot resolve, the first condition in the list whose key variable occurs *)
(* in the branch's condition is split and the path goes on in both cases.    *)
(* ------------------------------------------------------------------------- *)

let S2N_VFA_DRIVE_TAC (run,branch,leaf) =
  let pcread = `read PC:armstate->int64` in
  let rec drive conds gl =
    (run THEN
     W(fun (asl,w) ->
       let s = rand w in
       let pct = mk_comb(pcread,s) in
       let pcv =
         try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                   lhand(concl th) = pct) asl)))
         with Failure _ -> failwith "S2N_VFA_DRIVE_TAC: no PC" in
       if not(is_cond pcv) then leaf else
       let c,_ = dest_cond pcv in
       let fvs = frees c in
       let rec pick l =
         match l with
           [] -> failwith "S2N_VFA_DRIVE_TAC: no condition for the branch"
         | (t,k)::rest -> if mem k fvs then t else pick rest in
       let t = pick conds in
       let conds' = filter (fun (t',_) -> t' <> t) conds in
       ASM_CASES_TAC t THEN branch THEN drive conds')) gl in
  drive;;

(* For each assumption ~(p = word 0) about a pointer, the fact ~(val p = 0), *)
(* with which the simulation resolves CBZ and CBNZ.                          *)

let S2N_VFA_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The calls: the value of a register at the state before step k, the fact   *)
(* read Wn s = w from the value of Xn, the out pointer (a stack address,     *)
(* not NULL), and the calls of the four callees (the last two for a known    *)
(* key type i).                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_VFA_EXEC = S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_EXEC;;

let S2N_VFA_REGVAL k r asl =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let l = mk_comb(r,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                        lhand(concl th) = l) asl)));;

let S2N_VFA_WFACT_TAC k wreg w =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(wreg,s),w)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV THEN
    NO_TAC;
    ALL_TAC];;

let S2N_VFA_NONZERO_TAC e =
  SUBGOAL_THEN (mk_neg(mk_eq(e,`word 0:int64`))) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_VFA_STACK_NONZERO THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
    ALL_TAC];;

let S2N_VFA_SUB th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_VFA_EXEC, th);;

let S2N_VFA_GPT_CALL k =
  W(fun (asl,w) ->
    let e = S2N_VFA_REGVAL k `read X1:armstate->int64` asl in
    S2N_VFA_WFACT_TAC k `read W0:armstate->int32` `alg:int32` THEN
    S2N_VFA_NONZERO_TAC e THEN
    S2N_VFA_SUB
      S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`alg:int32`; e; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);;

let S2N_VFA_GCCK_CALL i k =
  let it = mk_small_numeral i in
  S2N_VFA_WFACT_TAC k `read W1:armstate->int32`
    (mk_comb(`word:num->int32`,it)) THEN
  S2N_VFA_SUB (S2N_VFA_GCCK i)
   [`ex:byte`; `wc:byte`; mk_comb(`em:num->int64`,it);
    mk_comb(`wm:num->int64`,it); `config:int64`;
    mk_comb(`dc:num->int64`,it); `pc:num`; `read X30 s`] k;;

let S2N_VFA_GAM_CALL i k =
  W(fun (asl,w) ->
    let e = S2N_VFA_REGVAL k `read X1:armstate->int64` asl in
    S2N_VFA_WFACT_TAC k `read W0:armstate->int32`
      (mk_comb(`word:num->int32`,mk_small_numeral i)) THEN
    S2N_VFA_SUB (S2N_VFA_GAM i)
     [e; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k);;

let S2N_VFA_CS_CALL k =
  S2N_CALCULATE_STACKTRACE_TAC S2N_VFA_EXEC [`pc:num`; `read X30 s`] k;;

let S2N_VFA_RUN_TAC subs =
  S2N_RUN_TAC (S2N_VFA_EXEC,
   [layout "s2n_calculate_stacktrace", S2N_VFA_CS_CALL;
    layout "s2n_signature_algorithm_get_pkey_type", S2N_VFA_GPT_CALL] @
   subs);;

let S2N_VFA_BRANCH_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_VFA_ZX_CLAUSES; S2N_VFA_HI33] THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0];;

let S2N_VFA_LEAF_TAC =
  S2N_FINAL_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) THEN NO_TAC;;

let S2N_VFA_SPLIT_TAC t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;

(* The setup of a theorem whose hypotheses start with the alignment of pc,   *)
(* the size of the image, the alignment of the stack and the contract        *)

let S2N_VFA_SETUP_TAC =
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest);;

(* ------------------------------------------------------------------------- *)
(* The checks after the key, from 0x4da10 (where the result of the first     *)
(* call of s2n_signature_algorithm_get_pkey_type, 0, is in w21) to the       *)
(* return, for the key type t, with the saved registers in the frame at      *)
(* stackpointer - 80.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_VFA_MODE_STMT =
 `!conn scheme cs mode auth kex eph alg t pc stackpointer tga tlsb ea el ev
   ra x19 x20 x21 x22 x23 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     t < 4 /\ s2n_sig_alg_pkey_type_gcc13_O2 alg = t /\
     ALL (nonoverlapping (word_sub stackpointer (word 96),96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          scheme,s2n_signature_scheme_size; cs,s2n_cipher_suite_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(kex = word 0)
      ==> nonoverlapping (kex,1) (word_sub stackpointer (word 96),96))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x4da10) /\
               read SP s = word_sub stackpointer (word 80) /\
               read X19 s = conn /\ read X20 s = scheme /\
               read X21 s = word 0 /\ read X22 s = cs /\
               read X23 s =
               word_add (word_sub stackpointer (word 80)) (word 76) /\
               read (memory :> bytes64(word_sub stackpointer (word 80))) s =
               x29 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 80)) (word 8))) s = ra /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 80)) (word 16))) s = x19 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 80)) (word 24))) s = x20 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 80)) (word 32))) s = x21 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 80)) (word 40))) s = x22 /\
               read (memory :> bytes64(word_add
                 (word_sub stackpointer (word 80)) (word 48))) s = x23 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add scheme
                      (word s2n_signature_scheme__sig_alg))) s = alg /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__key_exchange_alg))) s = kex /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__auth_method))) s = auth /\
               (~(kex = word 0) ==> read (memory :> bytes8 kex) s = eph) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = ra /\ read SP s = stackpointer /\
               read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
               read X22 s = x22 /\ read X23 s = x23 /\ read X29 s = x29 /\
               read X30 s = ra /\
               (if s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0
                then read X0 s = word 0
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_VFA_MODE = prove
 (S2N_VFA_MODE_STMT,
  let conds i =
    [`mode:int32 = word 0`,`mode:int32`;
     `bit 0 (eph:byte)`,`eph:byte`;
     `auth:int32 = word 2`,`auth:int32`;
     mk_eq(`auth:int32`,mk_comb(`word:num->int32`,
       if i = 1 then `1` else `0`)),`auth:int32`] in
  let typed i =
    let it = mk_small_numeral i in
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> concl th = mk_eq(`t:num`,it))) THEN
    SUBGOAL_THEN (mk_binop `(<):num->num->bool`
                    `s2n_sig_alg_pkey_type_gcc13_O2 alg` `4`)
     ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[s2n_sig_auth_mode_error_gcc13_O2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    S2N_VFA_SPLIT_TAC `kex:int64 = word 0` THEN REPEAT DISCH_TAC THEN
    S2N_VFA_VALS_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_VFA_DRIVE_TAC
     (S2N_VFA_RUN_TAC [layout "s2n_get_auth_method_for_cert_type",
                       S2N_VFA_GAM_CALL i],
      S2N_VFA_BRANCH_TAC, S2N_VFA_LEAF_TAC) (conds i) in
  REPEAT GEN_TAC THEN S2N_VFA_SETUP_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `t = 0 \/ t = 1 \/ t = 2 \/ t = 3` MP_TAC THENL
   [UNDISCH_TAC `t < 4` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL [typed 0; typed 1; typed 2; typed 3]);;

(* ------------------------------------------------------------------------- *)
(* The proof. At 0x4da10 the lemma S2N_VFA_MODE is the big step to the end.  *)
(* ------------------------------------------------------------------------- *)

let S2N_VFA_MODE_CALL i k =
  let it = mk_small_numeral i in
  W(fun (asl,w) ->
  (* With the case kex = word 0, the goal has word 0 for kex               *)
  let kexarg =
    if exists (fun (_,th) -> concl th = `kex:int64 = word 0`) asl
    then `word 0:int64` else `kex:int64` in
  MP_TAC(SPECL [`conn:int64`; `scheme:int64`; `cs:int64`; `mode:int32`;
    `auth:int32`; kexarg; `eph:byte`; `alg:int32`; it; `pc:num`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
    `x21_init:int64`; `x22_init:int64`; `x23_init:int64`;
    `x29_init:int64`] S2N_VFA_MODE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_VFA_EXEC ("s"^string_of_int k);;

let S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run i = S2N_VFA_RUN_TAC
   [layout "s2n_get_compatible_cert_chain_and_key", S2N_VFA_GCCK_CALL i;
    0x4da10, S2N_VFA_MODE_CALL i] in
  let start =
    REPEAT STRIP_TAC THEN S2N_VFA_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  (* The facts about the other key types are removed                      *)
  let others i =
    let apps = List.concat (map (fun j ->
      let jt = mk_small_numeral j in
      map (fun (f,ty) -> mk_comb(mk_var(f,mk_fun_ty `:num` ty),jt))
       ["em",`:int64`; "wm",`:int64`; "dc",`:int64`; "pk",`:int64`;
        "ch",`:int64`; "hd",`:int64`; "hpt",`:int32`; "hnid",`:int32`])
      (filter (fun j -> j <> i) [0;1;2;3])) in
    REPEAT(FIRST_X_ASSUM(fun th ->
      if exists (fun a -> free_in a (concl th)) apps then ALL_TAC
      else NO_TAC)) in
  let path i conds =
    start THEN others i THEN
    S2N_VFA_DRIVE_TAC (run i,S2N_VFA_BRANCH_TAC,S2N_VFA_LEAF_TAC) conds in
  (* The conditions split during the simulation, with their key variables  *)
  let conds i =
    let it = mk_small_numeral i in
    let var n ty = mk_var(n^string_of_int i,ty) in
    [`33 < val(v:byte)`,`v:byte`;
     mk_eq(var "pk" `:int64`,`word 0:int64`),var "pk" `:int64`;
     mk_eq(var "hpt" `:int32`,mk_comb(`word:num->int32`,it)),
     var "hpt" `:int32`;
     mk_eq(var "hnid" `:int32`,
           if i = 1 then `cnid:int32` else `word_zx(lnid:int16):int32`),
     var "hnid" `:int32`] in
  (* A key type i < 4: the certificate and its fields as variables, the     *)
  (* splits on the pointers before the simulation, and the paths           *)
  let typed i =
    let it = mk_small_numeral i in
    let var n ty = mk_var(n^string_of_int i,ty) in
    let app f ty = mk_comb(mk_var(f,mk_fun_ty `:num` ty),it) in
    SUBGOAL_THEN (mk_binop `(<):num->num->bool`
                    `s2n_sig_alg_pkey_type_gcc13_O2 alg` `4`)
     ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[s2n_sig_auth_error_gcc13_O2] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    ABBREV_TAC (mk_eq(var "c" `:int64`,
      list_mk_comb(`s2n_compatible_cert_gcc13_O2`,
       [`ex:byte`; `wc:byte`; app "em" `:int64`; app "wm" `:int64`;
        app "dc" `:int64`]))) THEN
    ABBREV_TAC (mk_eq(var "pk" `:int64`,app "pk" `:int64`)) THEN
    ABBREV_TAC (mk_eq(var "ch" `:int64`,app "ch" `:int64`)) THEN
    ABBREV_TAC (mk_eq(var "hd" `:int64`,app "hd" `:int64`)) THEN
    ABBREV_TAC (mk_eq(var "hpt" `:int32`,app "hpt" `:int32`)) THEN
    ABBREV_TAC (mk_eq(var "hnid" `:int32`,app "hnid" `:int32`)) THEN
    let kexsplit =
      S2N_VFA_SPLIT_TAC `kex:int64 = word 0` THEN path i (conds i) in
    S2N_VFA_SPLIT_TAC (mk_eq(var "c" `:int64`,`word 0:int64`)) THENL
     [path i [];
      if i = 1 || i = 3 then
        S2N_VFA_SPLIT_TAC (mk_eq(var "ch" `:int64`,`word 0:int64`)) THENL
         [kexsplit;
          S2N_VFA_SPLIT_TAC (mk_eq(var "hd" `:int64`,`word 0:int64`)) THEN
          kexsplit]
      else kexsplit] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `scheme:int64`; `secure:int64`;
    `cs:int64`; `v:byte`; `mode:int32`; `auth:int32`; `kex:int64`;
    `eph:byte`; `alg:int32`; `lnid:int16`; `curve:int64`; `cnid:int32`;
    `ex:byte`; `wc:byte`; `em:num->int64`; `wm:num->int64`; `config:int64`;
    `dc:num->int64`; `pk:num->int64`; `ch:num->int64`; `hd:num->int64`;
    `hpt:num->int32`; `hnid:num->int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  S2N_VFA_SETUP_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  S2N_VFA_SPLIT_TAC `conn:int64 = word 0` THENL [path 0 []; ALL_TAC] THEN
  S2N_VFA_SPLIT_TAC `secure:int64 = word 0` THENL [path 0 []; ALL_TAC] THEN
  S2N_VFA_SPLIT_TAC `scheme:int64 = word 0` THENL [path 0 []; ALL_TAC] THEN
  S2N_VFA_SPLIT_TAC `cs:int64 = word 0` THENL [path 0 []; ALL_TAC] THEN
  MP_TAC(SPEC `alg:int32` S2N_VFA_PKEY_TYPE_LE) THEN
  REWRITE_TAC[ARITH_RULE
   `n <= 4 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4`] THEN
  STRIP_TAC THENL
   [typed 0; typed 1; typed 2; typed 3;
    REWRITE_TAC[s2n_sig_auth_error_gcc13_O2] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `~(s2n_sig_alg_pkey_type_gcc13_O2 alg < 4)` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    path 0 []]);;
