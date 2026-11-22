(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of make_cookie_spec.ml, as for AArch64. After the    *)
(* zeroing of the state on the stack (REP STOSQ) and the time, the secret is *)
(* either kept or (if expired) replaced by the bytes that get_random_bytes   *)
(* gives (named sk), under down_write; then under down_read the stores of    *)
(* blake2s_init_key for the 32-byte secret give the state of the keyed hash  *)
(* with the padded key block buffered, the address for the protocol and the  *)
(* port are hashed with blake2s_update and blake2s_final, and BLAKE2S_STREAM *)
(* gives the MAC: six paths, for the two secrets and the three kinds of      *)
(* protocol. On x86 the test of the expiry is a JLE, the protocol is         *)
(* compared as 16 bits, and the 64-bit stores of the state come split into   *)
(* their 32-bit halves already.                                              *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/make_cookie_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_MAKE_COOKIE_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "make_cookie";
    layout_range "plt_down_write"; layout_range "plt_up_write";
    layout_range "plt_down_read"; layout_range "plt_up_read";
    layout_range "plt_ktime_get_coarse_with_offset";
    layout_range "plt_get_random_bytes"];;

let MC_EXEC = WIREGUARD_MAKE_COOKIE_GCC13_O2_EXEC;;

let MC_UPDATE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,MC_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let MC_FINAL_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,MC_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The arguments for the contracts of the calls with one and two arguments.  *)

let mc_call1 =
  [`read RDI s`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let mc_call2 =
  [`read RDI s`; `read RSI s`; `read RSP s`;
   `read (memory :> bytes64 (read RSP s)) s`];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the test of the protocol (a 16-bit field, zero-extended, compared *)
(* as 16 bits), the addresses in the headers, and the condition of the       *)
(* expiry (JLE).                                                             *)
(* ------------------------------------------------------------------------- *)

let MC_PROTO16 = prove
 (`!p:int16. word(val(word_zx(word_zx p:int32):int64) MOD 65536):int16 = p`,
  GEN_TAC THEN
  SUBGOAL_THEN `!y:int64. word(val y MOD 65536):int16 = word_zx y`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD; DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL];
    BITBLAST_TAC]);;

let MC_ZX16 = prove
 (`!x:int16. word_zx(word_zx x:int32):int64 = word(val x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_16;
                           DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x < 65536 ==> x < 4294967296`;
           ARITH_RULE `x < 65536 ==> x < 18446744073709551616`]);;

let MC_HDR_ADDR = prove
 (`!(h:int64) (x:int16) k.
     word_add (word_add (word_zx(word_zx x:int32):int64) h) (word k) =
     word_add h (word(val x + k)) /\
     word_add (word_zx(word_zx x:int32):int64) h = word_add h (word(val x))`,
  REWRITE_TAC[MC_ZX16; WORD_ADD] THEN CONV_TAC WORD_RULE);;

let MC_JLE_FLAGS = prove
 (`!x y:int64.
     (~(ival(word_sub x y) < &0 <=> ~(ival x - ival y = ival(word_sub x y))) \/
      val(word_sub x y) = 0) <=>
     ~(ival y < ival x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WG_IVAL_GT_FLAGS] THEN CONV_TAC TAUT);;

let mc_fresh =
  `ival(now:int64) < ival(word_add (word 120000000000) bd:int64)`;;

(* ------------------------------------------------------------------------- *)
(* The state of the keyed hash (at stackpointer + 4104) for the secret sk:   *)
(* its words, from the stores in state s, and blake2s_state_at, and its      *)
(* facts again in a later state, before the first blake2s_update (where the  *)
(* facts of the stores of the constant words are still there, so that        *)
(* BLAKE2S_STATE_COLLECT_TAC would leave them as goals).                     *)
(* ------------------------------------------------------------------------- *)

let mc_st = `word_add stackpointer (word 4104):int64`;;

let mc_pk sk = mk_binop `APPEND:byte list->byte list->byte list` sk
                 `REPLICATE 32 (word 0):byte list`;;

let mc_state_at d s =
  list_mk_comb(`blake2s_state_at`,[mc_st; `blake2s_h0 32 16`; d; `16`; s]);;

let MC_STATE_TAC sk s =
  let pk = mc_pk sk in
  let rd a n = list_mk_comb(`read:(x86state,num)component->x86state->num`,
    [mk_comb(mk_comb(`(:>):(x86state,int64->byte)component->
                           (int64->byte,num)component->
                           (x86state,num)component`,`memory`),
             mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                     mk_pair(a,mk_small_numeral n))); s]) in
  SUBGOAL_THEN (mk_eq(rd `word_add stackpointer (word 4152):int64` 32,
                      mk_comb(`num_of_bytelist`,sk))) ASSUME_TAC THENL
   [WG_BYTES32_OF_WORDS_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(rd `word_add stackpointer (word 4184):int64` 32,`0`))
  ASSUME_TAC THENL [WG_ZERO_BYTES_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(rd `word_add stackpointer (word 4152):int64` 64,
                      mk_comb(`num_of_bytelist`,pk))) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add stackpointer (word 4152):int64`; sk;
                   `REPLICATE 32 (word 0):byte list`; `32`; s]
                  WG_READ_BYTES_APPEND) THEN
    ASM_REWRITE_TAC[NUM_OF_BYTELIST_REPLICATE_0; GSYM WORD_ADD_ASSOC;
                    GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:byte list->num`,pk),`64`))
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mc_state_at pk s) ASSUME_TAC THENL
   [REWRITE_TAC[blake2s_state_at; blake2s_chain; blake2s_nblocks;
                blake2s_buflen] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[blake2s_compress_blocks; SUB_LIST_REFL; LE_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[blake2s_h0; blake2s_iv] THEN
    CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  BLAKE2S_STATE_EXPAND_TAC s;;

let MC_COLLECT_PK_TAC sk s =
  SUBGOAL_THEN (mc_state_at (mc_pk sk) s) ASSUME_TAC THENL
   [REWRITE_TAC[blake2s_state_at] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN
    REWRITE_TAC[blake2s_chain; blake2s_nblocks; blake2s_buflen] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[blake2s_compress_blocks; SUB_LIST_REFL; LE_REFL] THEN
    REWRITE_TAC[blake2s_h0; blake2s_iv] THEN
    CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The hashing, from the data d (the padded key, perhaps with the address)   *)
(* at step p (the code for the port; coll gives the state before the first   *)
(* blake2s_update there), to the return; the MAC from BLAKE2S_STREAM; and    *)
(* the address (a, of k bytes) for a protocol, from step n.                  *)
(* ------------------------------------------------------------------------- *)

let mc_update_args d m =
  [`read RDI s`; `read RSI s`; `read RDX s`; `blake2s_h0 32 16`; d; m; `16`;
   `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`; `read RSP s`;
   `read (memory :> bytes64 (read RSP s)) s`];;

let mc_final_args d =
  [`read RDI s`; `read RSI s`; `blake2s_h0 32 16`; d; `16`;
   `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
   `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`;
   `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let MC_PORT_TAC coll p sk d =
  let sv i = mk_var("s"^string_of_int i,`:x86state`) in
  let d2 = mk_binop `APPEND:byte list->byte list->byte list` d
                    `port:byte list` in
  WG_STEPS_TAC MC_EXEC (p--(p+4)) THEN
  WG_REG_REWRITE_TAC `RSI` [MC_HDR_ADDR] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 2:int64)`) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
     (mk_binop `(+):num->num->num` (mk_comb(`LENGTH:byte list->num`,d)) `2`)
     `2 EXP 64`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN ARITH_TAC;
    ALL_TAC] THEN
  coll (sv(p+4)) THEN
  MC_UPDATE_TAC (mc_update_args d `port:byte list`) (p+5) THEN
  BLAKE2S_STATE_EXPAND_TAC (sv(p+5)) THEN
  WG_STEPS_TAC MC_EXEC ((p+6)--(p+8)) THEN
  BLAKE2S_STATE_COLLECT_TAC (mc_state_at d2 (sv(p+8))) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
     (mk_comb(`LENGTH:byte list->num`,d2)) `2 EXP 64`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN ARITH_TAC;
    ALL_TAC] THEN
  MC_FINAL_TAC (mc_final_args d2) (p+9) THEN
  WG_STEPS_TAC MC_EXEC ((p+10)--(p+11)) THEN WG_PLT_TAC MC_EXEC (p+11) THEN
  WG_CALL_TAC "up_read" MC_EXEC mc_call1 (p+13) THEN
  WG_STEPS_TAC MC_EXEC ((p+14)--(p+21)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC sk THEN ASM_REWRITE_TAC[];;

let MC_MAC_TAC sk =
  REWRITE_TAC[wg_mac; wg_cookie_data] THEN CONV_TAC WORD_REDUCE_CONV THEN
  ASM_REWRITE_TAC[APPEND] THEN
  W(fun (asl,w) ->
    let m = rand(rand(rand w)) in
    MP_TAC(ISPECL [sk; `16`; m] BLAKE2S_STREAM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[blake2s_input; LENGTH_APPEND; LENGTH_REPLICATE] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE; LENGTH] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[blake2s_input; APPEND_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[APPEND_ASSOC];;

let MC_ADDR_TAC n sk a k =
  let sv i = mk_var("s"^string_of_int i,`:x86state`) in
  let pka = mk_binop `APPEND:byte list->byte list->byte list` (mc_pk sk) a in
  WG_STEPS_TAC MC_EXEC ((n+1)--(n+6)) THEN
  WG_REG_REWRITE_TAC `RSI` [MC_HDR_ADDR] THEN
  ASSUME_TAC(WORD_REDUCE_CONV
    (mk_comb(`val:int64->num`,
             mk_comb(`word:num->int64`,mk_small_numeral k)))) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
     (mk_binop `(+):num->num->num` (mk_comb(`LENGTH:byte list->num`,mc_pk sk))
               (mk_small_numeral k)) `2 EXP 64`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN ARITH_TAC;
    ALL_TAC] THEN
  MC_COLLECT_PK_TAC sk (sv(n+6)) THEN
  MC_UPDATE_TAC (mc_update_args (mc_pk sk) a) (n+7) THEN
  BLAKE2S_STATE_EXPAND_TAC (sv(n+7)) THEN
  WG_STEPS_TAC MC_EXEC [n+8] THEN
  MC_PORT_TAC (BLAKE2S_STATE_COLLECT_TAC o mc_state_at pka) (n+9) sk pka THEN
  MC_MAC_TAC sk;;

(* The three protocols, from the test at step n with the secret sk.          *)

let MC_PROTO_TAC sk n =
  WG_RIP_REWRITE_TAC [MC_PROTO16; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  ASM_CASES_TAC `proto:int16 = word 8` THENL
   [WG_RIP_REWRITE_TAC [ASSUME `proto:int16 = word 8`] THEN
    MC_ADDR_TAC n sk `a4:byte list` 4;
    WG_RIP_REWRITE_TAC [ASSUME `~(proto:int16 = word 8)`] THEN
    WG_STEPS_TAC MC_EXEC ((n+1)--(n+2)) THEN
    WG_RIP_REWRITE_TAC [MC_PROTO16; VAL_EQ_0; WORD_SUB_EQ_0] THEN
    ASM_CASES_TAC `proto:int16 = word 56710` THENL
     [WG_RIP_REWRITE_TAC [ASSUME `proto:int16 = word 56710`] THEN
      MC_ADDR_TAC (n+2) sk `a6:byte list` 16;
      WG_RIP_REWRITE_TAC [ASSUME `~(proto:int16 = word 56710)`] THEN
      MC_PORT_TAC (MC_COLLECT_PK_TAC sk) (n+3) sk (mc_pk sk) THEN
      MC_MAC_TAC sk]];;

(* ------------------------------------------------------------------------- *)
(* The setup, the time, and the two secrets.                                 *)
(* ------------------------------------------------------------------------- *)

let MC_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`cookie:int64`; `skb:int64`; `checker:int64`; `proto:int16`; `th:int16`;
    `nh:int16`; `head:int64`; `sec:byte list`; `bd:int64`; `a4:byte list`;
    `a6:byte list`; `port:byte list`; `mset:int64`; `mcpy:int64`;
    `dwr:int64`; `uwr:int64`; `drd:int64`; `urd:int64`; `ktc:int64`;
    `grb:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4272 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`rwsem_contract dwr ea el ev`,"down_write";
    `rwsem_contract uwr ea el ev`,"up_write";
    `rwsem_contract drd ea el ev`,"down_read";
    `rwsem_contract urd ea el ev`,"up_read";
    `ktime_get_coarse_with_offset_contract ktc ea el ev`,"ktime";
    `get_random_bytes_contract grb ea el ev`,"get_random_bytes"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`); ("r15_init",`R15`)] THEN
  ENSURES_INIT_TAC "s0";;

let MC_TIME_TAC =
  WG_STEPS_TAC MC_EXEC (1--17) THEN MEMSET_STEP_TAC MC_EXEC 18 THEN
  MEMSET_ZERO_WORDS64_TAC mc_st 120 [32; 40] `s18:x86state` THEN
  WG_STEPS_TAC MC_EXEC (19--20) THEN WG_PLT_TAC MC_EXEC 20 THEN
  WG_CALL_TAC "ktime" MC_EXEC mc_call1 22 THEN
  ABBREV_TAC `now = read RAX s22` THEN
  WG_STEPS_TAC MC_EXEC (23--24);;

let MC_KEEP_TAC =
  WG_RIP_REWRITE_TAC [MC_JLE_FLAGS; ASSUME mc_fresh] THEN
  WG_STEPS_TAC MC_EXEC (25--26) THEN WG_PLT_TAC MC_EXEC 26 THEN
  WG_CALL_TAC "down_read" MC_EXEC mc_call1 28 THEN
  WG_BYTES32_WORDS_TAC `checker:int64` `s28:x86state` THEN
  WG_STEPS_TAC MC_EXEC (29--53) THEN
  MC_STATE_TAC `sec:byte list` `s53:x86state` THEN
  WG_STEPS_TAC MC_EXEC (54--55);;

let MC_RENEW_TAC =
  WG_RIP_REWRITE_TAC [MC_JLE_FLAGS; ASSUME (mk_neg mc_fresh)] THEN
  WG_STEPS_TAC MC_EXEC (25--26) THEN WG_PLT_TAC MC_EXEC 26 THEN
  WG_CALL_TAC "down_write" MC_EXEC mc_call1 28 THEN
  WG_STEPS_TAC MC_EXEC (29--30) THEN WG_PLT_TAC MC_EXEC 30 THEN
  WG_CALL_TAC "ktime" MC_EXEC mc_call1 32 THEN
  WG_STEPS_TAC MC_EXEC (33--36) THEN WG_PLT_TAC MC_EXEC 36 THEN
  WG_CALL_TAC "get_random_bytes" MC_EXEC mc_call2 38 THEN
  WG_NAME_BYTES_TAC `checker:int64` `32` `sk:byte list` `s38:x86state` THEN
  WG_STEPS_TAC MC_EXEC (39--40) THEN WG_PLT_TAC MC_EXEC 40 THEN
  WG_CALL_TAC "up_write" MC_EXEC mc_call1 42 THEN
  WG_STEPS_TAC MC_EXEC (43--45) THEN WG_PLT_TAC MC_EXEC 45 THEN
  WG_CALL_TAC "down_read" MC_EXEC mc_call1 47 THEN
  WG_BYTES32_WORDS_TAC `checker:int64` `s47:x86state` THEN
  WG_STEPS_TAC MC_EXEC (48--72) THEN
  MC_STATE_TAC `sk:byte list` `s72:x86state` THEN
  WG_STEPS_TAC MC_EXEC (73--74);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_MAKE_COOKIE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_MAKE_COOKIE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MC_SETUP_TAC THEN MC_TIME_TAC THEN
  ASM_CASES_TAC mc_fresh THENL
   [MC_KEEP_TAC THEN MC_PROTO_TAC `sec:byte list` 55;
    MC_RENEW_TAC THEN MC_PROTO_TAC `sk:byte list` 74]);;
