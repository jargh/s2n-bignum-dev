(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of cookie_validate_packet_spec.ml, as for AArch64:   *)
(* mac1 by the keyed blake2s (blake2s_constprop_0_2) and its comparison by   *)
(* crypto_memneq; then (if check_cookie) make_cookie, mac2 and its           *)
(* comparison, and wg_ratelimiter_allow from its contract: five paths. The   *)
(* length of the message before the MACs is named n. On x86 check_cookie is  *)
(* tested as the low byte of R12, and the result of the rate limiter is      *)
(* zero-extended from AL.                                                    *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/cookie_validate_packet_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_COOKIE_VALIDATE_PACKET_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_cookie_validate_packet";
    layout_range "plt_wg_ratelimiter_allow"];;

let VP_EXEC = WIREGUARD_COOKIE_VALIDATE_PACKET_GCC13_O2_EXEC;;

let VP_MAC_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,VP_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_CONSTPROP_0_2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let VP_MEMNEQ_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,VP_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_CRYPTO_MEMNEQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let VP_COOKIE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,VP_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_MAKE_COOKIE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let vp_mac_args kb m =
  [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`; `read R8 s`;
   kb; m; `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
   `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`;
   `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the test of check_cookie (the low byte of R12, which has the low  *)
(* 32 bits of cc) and the result of the rate limiter (AL zero-extended,      *)
(* plus 2).                                                                  *)
(* ------------------------------------------------------------------------- *)

let VP_CHECK_BYTE = prove
 (`!cc:int64 b.
     word_and cc (word 255) = (if b then word 1 else word 0)
     ==> (~(val(word(val(word_zx(word_subword cc (0,32):int32):int64) MOD 256)
                :byte) = 0) <=> b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WG_BYTE_OF_REG] THEN
  SUBGOAL_THEN `(word_zx:int64->byte) cc = word_zx(word_and cc (word 255))`
  SUBST1_TAC THENL [BITBLAST_TAC; ASM_REWRITE_TAC[]] THEN
  COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[ARITH_EQ]);;

let VP_RL_RESULT = prove
 (`!rl:int64 b.
     word_and rl (word 255) = (if b then word 1 else word 0)
     ==> word_zx(word_add (word_zx(word(val rl MOD 256):byte):int32)
                          (word 2)):int64 =
         (if b then word 3 else word 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WG_BYTE_OF_REG] THEN
  SUBGOAL_THEN `word_zx((word_zx:int64->byte) rl):int32 =
                word_zx(word_and rl (word 255))` SUBST1_TAC THENL
   [BITBLAST_TAC; ASM_REWRITE_TAC[]] THEN
  COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* The MAC computed at s (16 bytes at stackpointer + 4280, mac) compared by  *)
(* crypto_memneq at step k with the 16 bytes of the message sub: the result  *)
(* RAX in s is 0 just when they are equal.                                   *)

let VP_COMPARE_TAC mac sub k =
  let len16 t = mk_eq(mk_comb(`LENGTH:byte list->num`,t),`16`) in
  let sk = mk_var("s"^string_of_int k,`:x86state`) in
  VP_MEMNEQ_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; mk_comb(`num_of_bytelist`,mac);
    mk_comb(`num_of_bytelist`,sub); `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] k THEN
  SUBGOAL_THEN (len16 mac) ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_BLAKE2S] THEN ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) sk)) (concl th) &&
       can (find_term ((=) mac)) (concl th)
    then REWRITE_RULE[MATCH_MP WG_NUM_OF_BYTELIST_EQ
           (TRANS (ASSUME (len16 mac)) (SYM(ASSUME (len16 sub))))] th
    else th);;

(* A case assumption c used for the other assumptions only.                  *)

let VP_USE_TAC c =
  RULE_ASSUM_TAC(fun th ->
    if concl th = c then th else REWRITE_RULE[ASSUME c] th);;

(* The arithmetic of the lengths, from n + 32 = val len only (ASM_ARITH_TAC  *)
(* with all the assumptions takes too long).                                 *)

let VP_LEN_TAC = UNDISCH_TAC `n + 32 = val(len:int32)` THEN ARITH_TAC;;

let vp_mac1 = `blake2s mk 16 (SUB_LIST(0,n) msg)`;;

let vp_mac1ok = mk_eq(vp_mac1,`SUB_LIST(n,16) (msg:byte list)`);;

let vp_ck = `wg_mac sec' (wg_cookie_data proto a4 a6 port)`;;

let vp_mac2 = mk_comb(mk_comb(mk_comb(`blake2s`,vp_ck),`16`),
                      `SUB_LIST(0,n + 16) (msg:byte list)`);;

let vp_mac2ok = mk_eq(vp_mac2,`SUB_LIST(n + 16,16) (msg:byte list)`);;

(* ------------------------------------------------------------------------- *)
(* The setup and mac1, compared.                                             *)
(* ------------------------------------------------------------------------- *)

let VP_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`checker:int64`; `skb:int64`; `cc:int64`; `check:bool`; `len:int32`;
    `data:int64`; `msg:byte list`; `mk:byte list`; `proto:int16`;
    `th:int16`; `nh:int16`; `head:int64`; `sec:byte list`; `bd:int64`;
    `a4:byte list`; `a6:byte list`; `port:byte list`; `mset:int64`;
    `mcpy:int64`; `dwr:int64`; `uwr:int64`; `drd:int64`; `urd:int64`;
    `ktc:int64`; `grb:int64`; `rla:int64`; `ea:int64`; `el:num`; `ev:num`;
    `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4344 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `wg_ratelimiter_allow_contract f a b c`) (concl th)
    then LABEL_TAC "ratelimiter"
           (REWRITE_RULE[wg_ratelimiter_allow_contract] th)
    else NO_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`)] THEN
  ENSURES_INIT_TAC "s0";;

let VP_MAC1_TAC =
  WG_STEPS_TAC VP_EXEC (1--20) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP WG_LEN32_SUB
    (ASSUME `32 <= val(len:int32)`)]) THEN
  ABBREV_TAC `n = val(len:int32) - 32` THEN
  SUBGOAL_THEN `n + 32 = val(len:int32) /\ n + 64 < 2 EXP 64 /\
                n < 2 EXP 64 /\ (n + 16) + 64 < 2 EXP 64 /\
                n + 16 < 2 EXP 64 /\ val(len:int32) - 16 = n + 16`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `len:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `32 <= val(len:int32)` THEN EXPAND_TAC "n" THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (i,k) ->
    MP_TAC(SPECL [`data:int64`; `msg:byte list`; `val(len:int32)`; i; k;
                  `s20:x86state`] WG_READ_BYTES_SUBLIST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN VP_LEN_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC)
   [`0`,`n:num`; `n:num`,`16`; `0`,`n + 16`; `n + 16`,`16`] THEN
  ASSUME_TAC(MP (SPEC `n:num` WG_VAL_WORD_SMALL) (ASSUME `n < 2 EXP 64`)) THEN
  ASSUME_TAC(MP (SPEC `n + 16` WG_VAL_WORD_SMALL)
                (ASSUME `n + 16 < 2 EXP 64`)) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 16:int64)`) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,n) (msg:byte list)) = n /\
                LENGTH(SUB_LIST(n,16) (msg:byte list)) = 16 /\
                LENGTH(SUB_LIST(0,n + 16) (msg:byte list)) = n + 16 /\
                LENGTH(SUB_LIST(n + 16,16) (msg:byte list)) = 16`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN VP_LEN_TAC; ALL_TAC] THEN
  VP_MAC_TAC (vp_mac_args `mk:byte list` `SUB_LIST(0,n) (msg:byte list)`)
    21 THEN
  WG_STEPS_TAC VP_EXEC (22--25) THEN
  VP_COMPARE_TAC vp_mac1 `SUB_LIST(n,16) (msg:byte list)` 26;;

(* ------------------------------------------------------------------------- *)
(* The five paths, to the final states, with the result as in the spec.      *)
(* ------------------------------------------------------------------------- *)

(* A comparison that fails: its result (RAX at step k, named r) is not 0, so *)
(* the jne at step j is taken.                                               *)

let VP_TAKEN_TAC c k j =
  let sk = mk_var("s"^string_of_int k,`:x86state`) in
  let rv = mk_var("r"^string_of_int k,`:int64`) in
  VP_USE_TAC (mk_neg c) THEN
  ABBREV_TAC (mk_eq(rv,list_mk_comb(
    `read:(x86state,int64)component->x86state->int64`,[`RAX`; sk]))) THEN
  WG_STEPS_TAC VP_EXEC ((k+1)--j) THEN
  WG_RIP_REWRITE_TAC
   [VAL_EQ_0; ASSUME (mk_neg(mk_eq(rv,`word 0:int64`)))];;

let VP_BAD_MAC1_TAC =
  VP_TAKEN_TAC vp_mac1ok 26 30 THEN
  WG_STEPS_TAC VP_EXEC (31--36) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[wg_mac] THEN ASM_REWRITE_TAC[];;

let VP_NOCHECK_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `~check`] THEN
  WG_STEPS_TAC VP_EXEC (33--39) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[wg_mac] THEN ASM_REWRITE_TAC[];;

let VP_COOKIE_MAC2_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `check:bool`] THEN
  WG_STEPS_TAC VP_EXEC (33--36) THEN
  VP_COOKIE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `proto:int16`; `th:int16`;
    `nh:int16`; `head:int64`; `sec:byte list`; `bd:int64`; `a4:byte list`;
    `a6:byte list`; `port:byte list`; `mset:int64`; `mcpy:int64`;
    `dwr:int64`; `uwr:int64`; `drd:int64`; `urd:int64`; `ktc:int64`;
    `grb:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 37 THEN
  WG_STEPS_TAC VP_EXEC (38--44) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP WG_LEN32_SUB
    (MP (ARITH_RULE `32 <= val(len:int32) ==> 16 <= val len`)
        (ASSUME `32 <= val(len:int32)`))]) THEN
  WG_REG_REWRITE_TAC `RCX` [ASSUME `val(len:int32) - 16 = n + 16`] THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:byte list->num`,vp_ck),`16`))
  ASSUME_TAC THENL
   [REWRITE_TAC[wg_mac; LENGTH_BLAKE2S] THEN ARITH_TAC; ALL_TAC] THEN
  VP_MAC_TAC (vp_mac_args vp_ck `SUB_LIST(0,n + 16) (msg:byte list)`) 45 THEN
  WG_STEPS_TAC VP_EXEC (46--49) THEN
  WG_REG_REWRITE_TAC `RSI` [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  VP_COMPARE_TAC vp_mac2 `SUB_LIST(n + 16,16) (msg:byte list)` 50;;

let VP_BAD_MAC2_TAC =
  VP_TAKEN_TAC vp_mac2ok 50 52 THEN
  WG_STEPS_TAC VP_EXEC (53--59) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`sec':byte list`; `T`] THEN
  REWRITE_TAC[wg_mac] THEN
  ASM_REWRITE_TAC[REWRITE_RULE[wg_mac] (ASSUME (mk_neg vp_mac2ok))];;

let VP_RATELIMIT_TAC =
  VP_USE_TAC vp_mac2ok THEN
  WG_STEPS_TAC VP_EXEC (51--57) THEN WG_PLT_TAC VP_EXEC 57 THEN
  WG_CALL_TAC "ratelimiter" VP_EXEC
   [`read RDI s`; `read RSI s`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 59 THEN
  ABBREV_TAC `rl = read RAX s59` THEN
  WG_STEPS_TAC VP_EXEC (60--67) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`sec':byte list`; `b:bool`] THEN
  REWRITE_TAC[wg_mac] THEN
  ASM_REWRITE_TAC[REWRITE_RULE[wg_mac] (ASSUME vp_mac2ok)] THEN
  MATCH_MP_TAC VP_RL_RESULT THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_COOKIE_VALIDATE_PACKET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_COOKIE_VALIDATE_PACKET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  VP_SETUP_TAC THEN VP_MAC1_TAC THEN
  ASM_CASES_TAC vp_mac1ok THENL [ALL_TAC; VP_BAD_MAC1_TAC] THEN
  VP_USE_TAC vp_mac1ok THEN WG_STEPS_TAC VP_EXEC (27--32) THEN
  WG_RIP_REWRITE_TAC [MATCH_MP VP_CHECK_BYTE
    (ASSUME `word_and (cc:int64) (word 255) =
             (if check then word 1 else word 0)`)] THEN
  ASM_CASES_TAC `check:bool` THENL [ALL_TAC; VP_NOCHECK_TAC] THEN
  VP_COOKIE_MAC2_TAC THEN
  ASM_CASES_TAC vp_mac2ok THENL [VP_RATELIMIT_TAC; VP_BAD_MAC2_TAC]);;
