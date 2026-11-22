(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_handshake_consume_response_spec.ml, as for  *)
(* AArch64. The code gives up in six ways: with no static identity or no     *)
(* handshake for the index, from the tail (zeroing the stack copies, up_read *)
(* of the identity's lock and the return), and if the state is not           *)
(* HANDSHAKE_CREATED_INITIATION, either Diffie-Hellman result (mix_dh with a *)
(* NULL key) is zero or the empty text does not decrypt, from join1, which   *)
(* drops the reference to the peer first. On success the state and the      *)
(* ephemeral private key are checked again under the write lock; that check  *)
(* succeeds, since nothing else runs in this model. mix_psk and the two      *)
(* calls of mix_hash are inlined, and the empty text is decrypted with       *)
(* chacha20poly1305_decrypt to NULL. The kernel functions are called through *)
(* the PLT; the bool results of the callees are the low bytes of their RAX,  *)
(* named r1, r2 and r3.                                                      *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/noise_handshake_consume_response_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_NOISE_HANDSHAKE_CONSUME_RESPONSE_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_handshake_consume_response";
    layout_range "plt_down_read"; layout_range "plt_up_read";
    layout_range "plt_down_write"; layout_range "plt_up_write";
    layout_range "plt_wg_peer_put"];;

let CS_EXEC = WIREGUARD_NOISE_HANDSHAKE_CONSUME_RESPONSE_GCC13_O2_EXEC;;

let cs_sim th = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,CS_EXEC,0,wireguard_gcc13_O2_mc,th);;

let CS_EPH_TAC =
  cs_sim WIREGUARD_MESSAGE_EPHEMERAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CS_MIX_DH_TAC =
  cs_sim WIREGUARD_MIX_DH_NOKEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CS_KDF_TAC = cs_sim WIREGUARD_KDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let CS_MEMNEQ_TAC =
  cs_sim WIREGUARD_CRYPTO_MEMNEQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* chacha20poly1305_decrypt of the 16 bytes of the empty text to NULL, with  *)
(* the conditions and frame regions for it that become trivial removed.      *)

let CS_DEC0_TH =
  let th1 = SPECL [`word 0:int64`; `src:int64`; `word 16:int64`]
    WIREGUARD_CHACHA20POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GEN `src:int64`
   (CONV_RULE (DEPTH_CONV VAL_WORD_NUMERAL_CONV THENC
               DEPTH_CONV NUM_SUB_CONV THENC
               REWRITE_CONV[ALL] THENC
               SIMP_CONV[NONOVERLAPPING_TRIVIAL] THENC
               ONCE_DEPTH_CONV WG_MAYCHANGE_DROP_EMPTY_CONV) th1);;

let CS_DEC0_TAC = cs_sim CS_DEC0_TH;;

let cs_ret = [`read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

let cs_mixdh_args ckb privb pubb =
  [`read RDI s`; `read RDX s`; `read RCX s`; ckb; privb; pubb;
   `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
   `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`;
   `cfn:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] @ cs_ret;;

(* The bool result of a callee, the low byte of RAX in state sn (named v),   *)
(* in the condition of the branch that tests it (in the current state).      *)

let CS_RESULT_TAC v sn =
  ABBREV_TAC (mk_eq(v,mk_comb(`read RAX`,sn)));;

let CS_TEST_TAC v =
  WG_RIP_REWRITE_TAC[WG_BYTE_OF_REG; VAL_EQ_0] THEN
  FIRST_ASSUM(fun th ->
    if (try lhand(concl th) = mk_comb(`word_zx:int64->byte`,v)
        with Failure _ -> false)
    then WG_RIP_REWRITE_TAC[th] else failwith "CS_TEST_TAC");;

(* The consumption gives up if either Diffie-Hellman result is zero.         *)

let WG_CONSUME_RESPONSE_DH_ZERO = prove
 (`!ck h epriv spriv psk (msg:byte list).
     wg_dh epriv (SUB_LIST(12,32) msg) = wg_zero32 \/
     wg_dh spriv (SUB_LIST(12,32) msg) = wg_zero32
     ==> wg_consume_response (ck,h) epriv spriv psk msg = NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[wg_consume_response; wg_ephemeral; wg_kdf3] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[]);;

let WG_SOME_OF_NOT_NONE = prove
 (`!x:(byte list)option. ~(x = NONE) ==> ?p. x = SOME p`,
  MESON_TAC[cases "option"]);;

(* ------------------------------------------------------------------------- *)
(* The setup. With stackpointer 4576 below the entry stack pointer the frame *)
(* is at stackpointer + 4128: the address of the identity's lock at + 4128,  *)
(* that of the handshake's lock at + 4136, the peer from the lookup at       *)
(* + 4144, the key at + 4152, the hash at + 4184, the chaining key at        *)
(* + 4216, the ephemeral key at + 4248, the ephemeral private key at + 4280, *)
(* the preshared key at + 4344, tau at + 4376 and the BLAKE2s state at       *)
(* + 4408.                                                                   *)
(* ------------------------------------------------------------------------- *)

let cs_st = `word_add stackpointer (word 4408):int64`;;

let CS_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`src:int64`; `wg:int64`; `msg:byte list`; `spriv:byte list`; `hid:bool`;
    `itbl:int64`; `found:bool`; `peer:int64`; `st:int32`; `ckb:byte list`;
    `hb:byte list`; `epriv:byte list`; `psk:byte list`; `pob:int64`;
    `phb:int64`; `mset:int64`; `mcpy:int64`; `cfn:int64`; `drd:int64`;
    `urd:int64`; `dwr:int64`; `uwr:int64`; `wpp:int64`;
    `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4576 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  ABBREV_TAC
   `zpa = wg_zero_page_va (word(pc + data_empty_zero_page)) pob phb` THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`rwsem_contract drd ea el ev`,"down_read";
    `rwsem_contract urd ea el ev`,"up_read";
    `rwsem_contract dwr ea el ev`,"down_write";
    `rwsem_contract uwr ea el ev`,"up_write";
    `wg_peer_put_contract wpp ea el ev`,"wg_peer_put"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`); ("r15_init",`R15`)] THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 4216) = word 0:int64) /\
                ~(word_add stackpointer (word 4152) = word 0:int64) /\
                ~(word_add stackpointer (word 4376) = word 0:int64)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC WG_NONZERO_OFFSET THEN
    EXISTS_TAC `4584` THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; VAL_WORD_0] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0";;

let CS_PART1_TAC =
  WG_STEPS_TAC CS_EXEC (1--44) THEN WG_PLT_TAC CS_EXEC 44 THEN
  WG_CALL_TAC "down_read" CS_EXEC (`read RDI s`::cs_ret) 46 THEN
  WG_STEPS_TAC CS_EXEC (47--48);;

(* ------------------------------------------------------------------------- *)
(* The tails. From join3 (at step n): zeroing the stack copies, up_read of   *)
(* the identity's lock and the return. From join1 (at step n): wg_peer_put   *)
(* of the peer and then join3; the code gives up from there as               *)
(* wg_consume_response does, proved by none_tac.                             *)
(* ------------------------------------------------------------------------- *)

let CS_TAIL3_TAC n =
  WG_STEPS_TAC CS_EXEC (n--(n+29)) THEN WG_PLT_TAC CS_EXEC (n+29) THEN
  WG_CALL_TAC "up_read" CS_EXEC (`read RDI s`::cs_ret) (n+31) THEN
  WG_STEPS_TAC CS_EXEC ((n+32)--(n+40)) THEN
  ENSURES_FINAL_STATE_TAC;;

let CS_JOIN1_TAC n =
  WG_STEPS_TAC CS_EXEC [n; n+1] THEN WG_PLT_TAC CS_EXEC (n+1) THEN
  WG_CALL_TAC "wg_peer_put_2" CS_EXEC (`read RDI s`::cs_ret) (n+3) THEN
  WG_STEPS_TAC CS_EXEC [n+4] THEN CS_TAIL3_TAC (n+5);;

let CS_FAIL1_TAC none_tac n =
  CS_JOIN1_TAC n THEN
  SUBGOAL_THEN `wg_consume_response (ckb,hb) epriv spriv psk msg = NONE`
  ASSUME_TAC THENL [none_tac; ALL_TAC] THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN CONV_TAC WORD_REDUCE_CONV;;

(* No static identity: the result NULL.                                      *)

let CS_NOID_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `~hid`] THEN
  WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                  REWRITE_CONV[]) THEN
  WG_STEPS_TAC CS_EXEC [49] THEN CS_TAIL3_TAC 50 THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The lookup of the handshake for the receiver index, from the assumption   *)
(* about it; if found, the copies of its fields under its lock.              *)
(* ------------------------------------------------------------------------- *)

let CS_LOOKUP_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `hid:bool`] THEN
  WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                  REWRITE_CONV[]) THEN
  MAP_EVERY (fun k ->
    MP_TAC(ISPECL [`peer:int64`; `1648`; mk_small_numeral k]
                  WG_NONZERO_OFFSET) THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; VAL_WORD_0; WORD_ADD_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC) [0; 240] THEN
  WG_WORD_FACT_TAC WG_READ_BYTES32_BYTELIST `src:int64` 60 `msg:byte list` 8
    `s48:x86state` THEN
  WG_STEPS_TAC CS_EXEC (49--53) THEN
  FIRST_X_ASSUM(fun th ->
    if can (term_match [] `wg_index_lookup_contract a b c d e`) (concl th)
    then WG_CONTRACT_SIM_TAC CS_EXEC
           (REWRITE_RULE[wg_index_lookup_contract] th)
           (`read RCX s`::cs_ret) 54
    else failwith "CS_LOOKUP_TAC") THEN
  WG_STEPS_TAC CS_EXEC (55--57);;

(* Not found: the result NULL.                                               *)

let CS_NOTFOUND_TAC =
  WG_RIP_REWRITE_TAC [ASSUME `~found`; VAL_WORD_0] THEN
  WG_STEPS_TAC CS_EXEC [58] THEN CS_TAIL3_TAC 59 THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let CS_COPY_TAC =
  WG_IMP_ASSUM_REWRITE_TAC[ASSUME `found:bool`] THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `s57:x86state`)) (concl th) &&
       can (find_term ((=) `found:bool`)) (concl th)
    then REWRITE_RULE[ASSUME `found:bool`] th else th) THEN
  WG_RIP_REWRITE_TAC
   [VAL_EQ_0; ASSUME `~(word_add peer (word 240) = word 0:int64)`] THEN
  WG_STEPS_TAC CS_EXEC (58--61) THEN WG_PLT_TAC CS_EXEC 61 THEN
  WG_CALL_TAC "down_read" CS_EXEC (`read RDI s`::cs_ret) 63 THEN
  MAP_EVERY (fun k -> WG_BYTES32_WORDS_TAC
     (mk_comb(mk_comb(`word_add:int64->int64->int64`,`peer:int64`),
              mk_comb(`word:num->int64`,mk_small_numeral k))) `s63:x86state`)
    [296; 456; 488; 424] THEN
  WG_STEPS_TAC CS_EXEC (64--98) THEN
  MAP_EVERY (fun (k,l) ->
    let a = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
    SUBGOAL_THEN
     (subst [a,`a:int64`; l,`l:byte list`]
        `read (memory :> bytes(a:int64,32)) s98 =
         num_of_bytelist(l:byte list)`)
    ASSUME_TAC THENL [WG_BYTES32_OF_WORDS_TAC[]; ALL_TAC])
   [4280,`epriv:byte list`; 4184,`hb:byte list`; 4216,`ckb:byte list`;
    4344,`psk:byte list`] THEN
  WG_PLT_TAC CS_EXEC 98 THEN
  WG_CALL_TAC "up_read" CS_EXEC (`read RDI s`::cs_ret) 100 THEN
  WG_STEPS_TAC CS_EXEC (101--102);;

(* Not in the state 1: the result NULL, from join1.                          *)

let CS_BADST_TAC =
  WG_RIP_REWRITE_TAC [VAL_EQ_0; WORD_SUB_EQ_0; WG_ZX_ZX_32;
                      ASSUME `~(st:int32 = word 1)`] THEN
  CS_JOIN1_TAC 103 THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The fields of the message, message_ephemeral (ee, ck1, h1), and mix_dh    *)
(* (with a NULL key) with the ephemeral and then the static private key      *)
(* (ck2, ck3).                                                               *)
(* ------------------------------------------------------------------------- *)

let CS_EPH_DH_TAC =
  WG_RIP_REWRITE_TAC [VAL_EQ_0; WORD_SUB_EQ_0; WG_ZX_ZX_32;
                      ASSUME `st:int32 = word 1`] THEN
  MAP_EVERY (fun (i,k) ->
    MP_TAC(SPECL [`src:int64`; `msg:byte list`; `60`; mk_small_numeral i;
                  mk_small_numeral k; `s102:x86state`]
                 WG_READ_BYTES_SUBLIST) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN DISCH_TAC)
   [12,32; 44,16] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(12,32) (msg:byte list)) = 32 /\
                LENGTH(SUB_LIST(44,16) (msg:byte list)) = 16`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  WG_STEPS_TAC CS_EXEC (103--108) THEN
  CS_EPH_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
    `SUB_LIST(12,32) (msg:byte list)`; `ckb:byte list`; `hb:byte list`;
    `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
    `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 109 THEN
  ABBREV_TAC `ee = SUB_LIST(12,32) (msg:byte list)` THEN
  ABBREV_TAC `ck1 = FST(wg_ephemeral (ckb,hb) ee)` THEN
  ABBREV_TAC `h1 = SND(wg_ephemeral (ckb,hb) ee)` THEN
  SUBGOAL_THEN `LENGTH(ck1:byte list) = 32 /\ LENGTH(h1:byte list) = 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ck1"; "h1"] THEN REWRITE_TAC[LENGTH_WG_EPHEMERAL];
    ALL_TAC] THEN
  WG_ABBREV_NORM_TAC `ck1:byte list` [wg_ephemeral] THEN
  WG_ABBREV_NORM_TAC `h1:byte list` [wg_ephemeral] THEN
  WG_STEPS_TAC CS_EXEC (110--114) THEN
  CS_MIX_DH_TAC
    (cs_mixdh_args `ck1:byte list` `epriv:byte list` `ee:byte list`) 115 THEN
  CS_RESULT_TAC `r1:int64` `s115:x86state` THEN
  WG_STEPS_TAC CS_EXEC (116--117) THEN CS_TEST_TAC `r1:int64`;;

let cs_dh1_fail = `wg_dh epriv ee = wg_zero32`;;

let cs_dh2_fail = `wg_dh spriv ee = wg_zero32`;;

let CS_DH_NONE_TAC =
  MATCH_MP_TAC WG_CONSUME_RESPONSE_DH_ZERO THEN ASM_REWRITE_TAC[];;

let CS_DH1_FAIL_TAC =
  WG_RIP_REWRITE_TAC[ASSUME cs_dh1_fail] THEN
  CS_FAIL1_TAC CS_DH_NONE_TAC 118;;

let CS_DH1_OK_TAC =
  WG_IMP_ASSUM_REWRITE_TAC[ASSUME (mk_neg cs_dh1_fail)] THEN
  WG_RIP_REWRITE_TAC[ASSUME (mk_neg cs_dh1_fail);
                     WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
  ABBREV_TAC `ck2 = wg_kdf1 ck1 (wg_dh epriv ee)` THEN
  SUBGOAL_THEN `LENGTH(ck2:byte list) = 32` ASSUME_TAC THENL
   [EXPAND_TAC "ck2" THEN REWRITE_TAC[LENGTH_WG_KDF]; ALL_TAC] THEN
  WG_STEPS_TAC CS_EXEC (118--122) THEN
  CS_MIX_DH_TAC
    (cs_mixdh_args `ck2:byte list` `spriv:byte list` `ee:byte list`) 123 THEN
  CS_RESULT_TAC `r2:int64` `s123:x86state` THEN
  WG_STEPS_TAC CS_EXEC (124--125) THEN CS_TEST_TAC `r2:int64`;;

let CS_DH2_FAIL_TAC =
  WG_RIP_REWRITE_TAC[ASSUME cs_dh2_fail] THEN
  CS_FAIL1_TAC CS_DH_NONE_TAC 126;;

(* ------------------------------------------------------------------------- *)
(* mix_psk: KDF with the preshared key (ck4, tau, key; with the data length  *)
(* and the chaining key on the stack) and the hash of tau (h2, inlined),     *)
(* then the decryption of the empty text with the key and h2.                *)
(* ------------------------------------------------------------------------- *)

let CS_PSK_TAC =
  WG_IMP_ASSUM_REWRITE_TAC[ASSUME (mk_neg cs_dh2_fail)] THEN
  WG_RIP_REWRITE_TAC[ASSUME (mk_neg cs_dh2_fail);
                     WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
  ABBREV_TAC `ck3 = wg_kdf1 ck2 (wg_dh spriv ee)` THEN
  SUBGOAL_THEN `LENGTH(ck3:byte list) = 32` ASSUME_TAC THENL
   [EXPAND_TAC "ck3" THEN REWRITE_TAC[LENGTH_WG_KDF]; ALL_TAC] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `64 + 32 < 2 EXP 64`) THEN
  WG_STEPS_TAC CS_EXEC (126--139) THEN
  CS_KDF_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`; `read R8 s`;
    `read R9 s`; `word 32:int64`; `word_add stackpointer (word 4216):int64`;
    `psk:byte list`; `ck3:byte list`;
    `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
    `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 140 THEN
  WG_IMP_ASSUM_REWRITE_TAC
   [ASSUME `~(word_add stackpointer (word 4216) = word 0:int64)`;
    ASSUME `~(word_add stackpointer (word 4152) = word 0:int64)`;
    ASSUME `~(word_add stackpointer (word 4376) = word 0:int64)`;
    ASSUME `val(word 32:int64) = 32`] THEN
  ABBREV_TAC `ck4 = wg_kdf_t (wg_hmac ck3 psk) 1` THEN
  ABBREV_TAC `tauv = wg_kdf_t (wg_hmac ck3 psk) 2` THEN
  ABBREV_TAC `kk = wg_kdf_t (wg_hmac ck3 psk) 3` THEN
  SUBGOAL_THEN `LENGTH(ck4:byte list) = 32 /\ LENGTH(tauv:byte list) = 32 /\
                LENGTH(kk:byte list) = 32` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ck4"; "tauv"; "kk"] THEN
    REWRITE_TAC[WG_KDF_T_CLAUSES; LENGTH_WG_HMAC];
    ALL_TAC] THEN
  WG_STEPS_TAC CS_EXEC (141--148) THEN
  WG_MIXH_TAC CS_EXEC cs_st 149 159 164 168 `h1:byte list` `tauv:byte list`
    `32` THEN
  ABBREV_TAC `h2 = wg_mix_hash h1 tauv` THEN
  SUBGOAL_THEN `LENGTH(h2:byte list) = 32` ASSUME_TAC THENL
   [EXPAND_TAC "h2" THEN REWRITE_TAC[LENGTH_WG_MIX_HASH]; ALL_TAC] THEN
  ASSUME_TAC(ARITH_RULE `16 + 16 < 2 EXP 32`) THEN
  ASSUME_TAC(ARITH_RULE `32 + 16 < 2 EXP 32`) THEN
  WG_STEPS_TAC CS_EXEC (170--183) THEN
  CS_DEC0_TAC
   [`read RSI s`; `read RCX s`; `read R8 s`; `read R9 s`;
    `word_add stackpointer (word 4152):int64`;
    `kk:byte list`; `SUB_LIST(44,16) (msg:byte list)`; `h2:byte list`;
    `pob:int64`; `phb:int64`;
    `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
    `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 184 THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `wg_aead_decrypt`)) (concl th)
    then CONV_RULE(DEPTH_CONV WORD_RED_CONV) th else th) THEN
  CS_RESULT_TAC `r3:int64` `s184:x86state` THEN
  WG_STEPS_TAC CS_EXEC (185--187) THEN CS_TEST_TAC `r3:int64`;;

let cs_dec = `wg_aead_decrypt kk 0 (SUB_LIST(44,16) msg) h2`;;

let cs_dec_fail = mk_eq(cs_dec,`NONE:(byte list)option`);;

let CS_DEC_FAIL_TAC =
  WG_RIP_REWRITE_TAC[ASSUME cs_dec_fail] THEN
  CS_FAIL1_TAC
   (REWRITE_TAC[wg_consume_response; wg_ephemeral; wg_kdf3; wg_decrypt] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[]) 188;;

(* ------------------------------------------------------------------------- *)
(* The hash of the empty text (h3, inlined), and under the write lock the    *)
(* check of the state and the ephemeral private key (crypto_memneq of the    *)
(* handshake's and the copy) and the copies into the handshake, after which  *)
(* the result is the peer, from join3.                                       *)
(* ------------------------------------------------------------------------- *)

let CS_DEC_OK_TAC =
  WG_RIP_REWRITE_TAC[ASSUME (mk_neg cs_dec_fail);
                     WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
  X_CHOOSE_TAC `p:byte list`
   (MP (SPEC cs_dec WG_SOME_OF_NOT_NONE) (ASSUME (mk_neg cs_dec_fail))) THEN
  WG_STEPS_TAC CS_EXEC (188--191) THEN
  WG_MIXH_TAC CS_EXEC cs_st 192 205 210 214 `h2:byte list`
    `SUB_LIST(44,16) (msg:byte list)` `16` THEN
  ABBREV_TAC `h3 = wg_mix_hash h2 (SUB_LIST(44,16) (msg:byte list))` THEN
  SUBGOAL_THEN `LENGTH(h3:byte list) = 32` ASSUME_TAC THENL
   [EXPAND_TAC "h3" THEN REWRITE_TAC[LENGTH_WG_MIX_HASH]; ALL_TAC] THEN
  WG_STEPS_TAC CS_EXEC (216--217) THEN WG_PLT_TAC CS_EXEC 217 THEN
  WG_CALL_TAC "down_write" CS_EXEC (`read RDI s`::cs_ret) 219 THEN
  WG_STEPS_TAC CS_EXEC (220--225) THEN
  CS_MEMNEQ_TAC [`read RDI s`; `read RSI s`; `read RDX s`;
                 `num_of_bytelist epriv`; `num_of_bytelist epriv`;
                 `pc:num`; `read RSP s`;
                 `read (memory :> bytes64 (read RSP s)) s`] 226 THEN
  WG_STEPS_TAC CS_EXEC (227--228);;

let CS_FINAL_TAC =
  MAP_EVERY (fun k -> WG_BYTES32_WORDS_TAC
     (mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
              mk_comb(`word:num->int64`,mk_small_numeral k))) `s228:x86state`)
    [4184; 4216; 4248] THEN
  WG_WORD_FACT_TAC WG_READ_BYTES32_BYTELIST `src:int64` 60 `msg:byte list` 4
    `s228:x86state` THEN
  WG_STEPS_TAC CS_EXEC (229--257) THEN
  MAP_EVERY (fun (k,l) ->
    let a = mk_comb(mk_comb(`word_add:int64->int64->int64`,`peer:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
    SUBGOAL_THEN
     (subst [a,`a:int64`; l,`l:byte list`]
        `read (memory :> bytes(a:int64,32)) s257 =
         num_of_bytelist(l:byte list)`)
    ASSUME_TAC THENL [WG_BYTES32_OF_WORDS_TAC[]; ALL_TAC])
   [360,`ee:byte list`; 456,`h3:byte list`; 488,`ck4:byte list`] THEN
  WG_PLT_TAC CS_EXEC 257 THEN
  WG_CALL_TAC "up_write" CS_EXEC (`read RDI s`::cs_ret) 259 THEN
  WG_STEPS_TAC CS_EXEC (260--261) THEN CS_TAIL3_TAC 262 THEN
  SUBGOAL_THEN
   `wg_consume_response (ckb,hb) epriv spriv psk msg = SOME(ee,ck4,h3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[wg_consume_response; wg_ephemeral; wg_kdf3; wg_decrypt] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_HANDSHAKE_CONSUME_RESPONSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_NOISE_HANDSHAKE_CONSUME_RESPONSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  CS_SETUP_TAC THEN CS_PART1_TAC THEN
  ASM_CASES_TAC `hid:bool` THENL [ALL_TAC; CS_NOID_TAC] THEN
  CS_LOOKUP_TAC THEN
  ASM_CASES_TAC `found:bool` THENL [ALL_TAC; CS_NOTFOUND_TAC] THEN
  CS_COPY_TAC THEN
  ASM_CASES_TAC `st:int32 = word 1` THENL [ALL_TAC; CS_BADST_TAC] THEN
  CS_EPH_DH_TAC THEN
  ASM_CASES_TAC cs_dh1_fail THENL [CS_DH1_FAIL_TAC; ALL_TAC] THEN
  CS_DH1_OK_TAC THEN
  ASM_CASES_TAC cs_dh2_fail THENL [CS_DH2_FAIL_TAC; ALL_TAC] THEN
  CS_PSK_TAC THEN
  ASM_CASES_TAC cs_dec_fail THENL [CS_DEC_FAIL_TAC; ALL_TAC] THEN
  CS_DEC_OK_TAC THEN CS_FINAL_TAC);;
